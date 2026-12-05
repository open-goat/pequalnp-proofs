import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_24523.Base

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

end PEqualNP.Outside.L_lib_24523.Base

namespace PEqualNP.Outside.L_lib_24523
namespace SmallFloor
open PEqualNP.Outside.L_lib_24523.Base
def ops (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]

theorem op_mem {u d} (h : allowed u d) : d ∈ ops u := by
  rcases ZZ h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | (cases u <;> decide) | decide

def bits : List Bool := [false,true]

end SmallFloor
namespace RestrictedFloor
open PEqualNP.Outside.L_lib_24523.Base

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
open PEqualNP.Outside.L_lib_24523.Base SmallFloor RestrictedFloor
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
open PEqualNP.Outside.L_lib_24523.Base SmallFloor BranchFloor RestrictedFloor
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
namespace A3_74_4
open PEqualNP.Outside.L_lib_24523.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 5353172790017673802
theorem edges : ZA goal axes [(0,0,1),(1,4,6),(2,1,5)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_74_4
namespace A3_164_4
open PEqualNP.Outside.L_lib_24523.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 11863788345444574372
theorem edges : ZA goal axes [(0,2,3),(1,0,2),(2,1,5)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_164_4
namespace A2_6_3
open PEqualNP.Outside.L_lib_24523.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1]
def goal : Nat := 7378697629483820646
theorem edges : ZA goal axes [(0,0,1),(1,0,2)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 3 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A2_6_3
namespace A3_134_6
open PEqualNP.Outside.L_lib_24523.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 9693583160302274182
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,1,5)] = true := by decide +kernel
def c0 : ZI := (15,3,[0,1],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A2_6_3.edges A2_6_3.floor (by decide +kernel)
def c1 : ZI := (204,3,[0,2],true)
theorem h1 : Zd true axes goal c1 := Zl (w := 2) edges A2_6_3.edges A2_6_3.floor (by decide +kernel)
def c2 : ZI := (170,3,[1,2],true)
theorem h2 : Zd true axes goal c2 := Zl (w := 1) edges A2_6_3.edges A2_6_3.floor (by decide +kernel)
def cuts : List ZI := [c0,c1,c2]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2
def w0 : Sig := W 12297829382473034410
def w1 : Sig := W 14757395258967641292
def w2 : Sig := W 17361641481138401520
def w3 : Sig := W 17940362863843014904
def w4 : Sig := W 578721382704613384
def w5 : Sig := W 723401728380766730
def w6 : Sig := W 868082074056920076
def w7 : Sig := W 9838263505978427528
def w8 : Sig := W 14178673876263027908
def w9 : Sig := W 11719107999768421026
def p0 : Nat × List (Nat × Nat × Nat) := (0,[])
def p1 : Nat × List (Nat × Nat × Nat) := (1,[])
def p2 : Nat × List (Nat × Nat × Nat) := (2,[])
def s0 : List Sig := [w0,w1,w2,w3]
def c0r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 3 s0.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s1 : List Sig := [w4,w0,w1,w2]
def c1r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p1ok : Zw true (W goal) 3 s1.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c1r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s2 : List Sig := [w5,w6,w7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p2ok : Zw true (W goal) 2 s2.toFinset := by
  apply QuickFloor.rejects_sound
  decide +kernel
def s3 : List Sig := [w5,w7,w1,w2]
def c3r := [p0,p1]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p3ok : Zw true (W goal) 3 s3.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c3r.map (ZR true cuts)) (known := [s2])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p2ok
  · decide +kernel
def s4 : List Sig := [w6,w7,w0,w2]
def c4r := [p0,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p4ok : Zw true (W goal) 3 s4.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c4r.map (ZR true cuts)) (known := [s2])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p2ok
  · decide +kernel
def s5 : List Sig := [w7,w0,w1,w2]
def c5r := [p0,p1,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p5ok : Zw true (W goal) 4 s5.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c5r.map (ZR true cuts)) (known := [s0,s1,s3,s4])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p0ok
    · exact p1ok
    · exact p3ok
    · exact p4ok
  · decide +kernel
def s6 : List Sig := [w0,w8,w1,w2]
def c6r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p6ok : Zw true (W goal) 3 s6.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c6r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s7 : List Sig := [w5,w6,w0,w1]
def c7r := [p1,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p7ok : Zw true (W goal) 3 s7.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c7r.map (ZR true cuts)) (known := [s2])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p2ok
  · decide +kernel
def s8 : List Sig := [w5,w0,w1,w2]
def c8r := [p0,p1,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p8ok : Zw true (W goal) 4 s8.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c8r.map (ZR true cuts)) (known := [s1,s3,s6,s7])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p1ok
    · exact p3ok
    · exact p6ok
    · exact p7ok
  · decide +kernel
def s9 : List Sig := [w9,w0,w1,w2]
def c9r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p9ok : Zw true (W goal) 3 s9.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c9r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s10 : List Sig := [w6,w0,w1,w2]
def c10r := [p0,p1,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p10ok : Zw true (W goal) 4 s10.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c10r.map (ZR true cuts)) (known := [s1,s4,s7,s9])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p1ok
    · exact p4ok
    · exact p7ok
    · exact p9ok
  · decide +kernel
def s11 : List Sig := [w0,w1,w2]
def c11r := [p0,p1,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p11ok : Zw true (W goal) 5 s11.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c11r.map (ZR true cuts)) (known := [s5,s8,s10])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p5ok
    · exact p8ok
    · exact p10ok
  · decide +kernel
theorem floor : ZY true axes goal 6 := ZxX edges p11ok
end A3_134_6
namespace A3_44_4
open PEqualNP.Outside.L_lib_24523.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 3182967604875373612
theorem edges : ZA goal axes [(0,4,5),(1,0,2),(2,1,5)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_44_4
namespace A4_41546_8
open PEqualNP.Outside.L_lib_24523.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 11694337823854993994
theorem edges : ZA goal axes [(0,0,1),(1,4,6),(2,1,5),(3,3,11)] = true := by decide +kernel
def c0 : ZI := (255,4,[0,1,2],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_74_4.edges A3_74_4.floor (by decide +kernel)
def c1 : ZI := (61680,4,[0,1,3],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 4) edges A3_164_4.edges A3_164_4.floor (by decide +kernel)
def c2 : ZI := (52428,6,[0,2,3],false)
theorem h2 : Zd true axes goal c2 := Zl (w := 2) edges A3_134_6.edges A3_134_6.floor (by decide +kernel)
def c3 : ZI := (43690,4,[1,2,3],true)
theorem h3 : Zd true axes goal c3 := Zl (w := 1) edges A3_44_4.edges A3_44_4.floor (by decide +kernel)
def cuts : List ZI := [c0,c1,c2,c3]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3
def w0 : Sig := W 67555025218437360
def w1 : Sig := W 5476460711041321984
def w2 : Sig := W 5497853135693827148
def w3 : Sig := W 12297829382473034410
def w4 : Sig := W 17361641481138401520
def w5 : Sig := W 18374966859414961920
def w6 : Sig := W 18396359284067467084
def w7 : Sig := W 21392424652505164
def w8 : Sig := W 4679311413463761136
def w9 : Sig := W 12898506148373639936
def w10 : Sig := W 5832250510525092080
def w11 : Sig := W 12249977906276641280
def w12 : Sig := W 47851476196393130
def w13 : Sig := W 17294086455919964160
def w14 : Sig := W 18442521884633399280
def w15 : Sig := W 12320347724212513530
def w16 : Sig := W 12252792698994076170
def w17 : Sig := W 11529390970613309440
def w18 : Sig := W 18420003542893920160
def w19 : Sig := W 45036683478958240
def w20 : Sig := W 6845575888801652480
def w21 : Sig := W 5494475384432905280
def w22 : Sig := W 11574427654092267680
def w23 : Sig := W 768438411859724970
def w24 : Sig := W 14757395258967641292
def w25 : Sig := W 5533882482476993740
def w26 : Sig := W 6890612572280610720
def w27 : Sig := W 14721365912184474700
def w28 : Sig := W 17316604797659443280
def w29 : Sig := W 14719114078010526788
def w30 : Sig := W 922126094231669964
def w31 : Sig := W 6868094230541131600
def w32 : Sig := W 14754017507706719424
def w33 : Sig := W 17215835218375274218
def w34 : Sig := W 2461817710668554794
def w35 : Sig := W 14411738713266636800
def w36 : Sig := W 14468034567615334600
def w37 : Sig := W 18431262713763659720
def w38 : Sig := W 56295854348697800
def w39 : Sig := W 3963228146148325120
def w40 : Sig := W 18014673391583296000
def w41 : Sig := W 70369817935872250
def w42 : Sig := W 18085043209519168250
def w43 : Sig := W 18377781652132396810
def w44 : Sig := W 723401728380766730
def w45 : Sig := W 632765402879363272
def w46 : Sig := W 790956753599204090
def w47 : Sig := W 14717988160923552832
def w48 : Sig := W 18397485201154441040
def w49 : Sig := W 5787213827046133840
def w50 : Sig := W 9854026345196062912
def w51 : Sig := W 12317532931495078640
def w52 : Sig := W 12295014589755599520
def w53 : Sig := W 18422818335611355050
def w54 : Sig := W 17339123139398922400
def w55 : Sig := W 886096747448503372
def w56 : Sig := W 13853283838127554624
def w57 : Sig := W 68680942305411316
def w58 : Sig := W 18227471721021373684
def w59 : Sig := W 865830239882972164
def w60 : Sig := W 3508357643010846896
def w61 : Sig := W 17364456273855836410
def w62 : Sig := W 2814792717434890
def w63 : Sig := W 883844913274555460
def w64 : Sig := W 17319419590376878170
def w65 : Sig := W 14755143424793693380
def w66 : Sig := W 17341937932116357290
def w67 : Sig := W 12605204747216924398
def w68 : Sig := W 11683078652985254434
def w69 : Sig := W 9277556796665397440
def w70 : Sig := W 9857404096456984780
def w71 : Sig := W 17941488780929988860
def w72 : Sig := W 579847299791587340
def w73 : Sig := W 8084084684473004080
def w74 : Sig := W 17721934948970067440
def w75 : Sig := W 11596945995831746800
def w76 : Sig := W 6124988953138320640
def w77 : Sig := W 614750729487779976
def w78 : Sig := W 11592442327483850976
def w79 : Sig := W 307375364743889988
def w80 : Sig := W 54044020174749888
def w81 : Sig := W 9836011671804479616
def w82 : Sig := W 65866149587976426
def w83 : Sig := W 4918005835902239808
def w84 : Sig := W 1080880403494997760
def w85 : Sig := W 12275311040733555290
def w86 : Sig := W 1125917086973956000
def w87 : Sig := W 9856278179370010824
def w88 : Sig := W 5495601301519879236
def w89 : Sig := W 11577242446809702570
def w90 : Sig := W 11599760788549181690
def w91 : Sig := W 22518341739479120
def w92 : Sig := W 882718996187581504
def w93 : Sig := W 1103398745234476880
def w94 : Sig := W 5531630648303045828
def w95 : Sig := W 11532205763330744330
def w96 : Sig := W 765623619142290080
def w97 : Sig := W 918748342970748096
def w98 : Sig := W 1148435428713435120
def w99 : Sig := W 229687085742687024
def w100 : Sig := W 13838646915996893196
def p0 : Nat × List (Nat × Nat × Nat) := (1,[(3,0,1)])
def p1 : Nat × List (Nat × Nat × Nat) := (2,[(0,0,1),(1,0,2)])
def p2 : Nat × List (Nat × Nat × Nat) := (2,[(0,0,1),(1,1,2)])
def p3 : Nat × List (Nat × Nat × Nat) := (3,[(2,0,1)])
def p4 : Nat × List (Nat × Nat × Nat) := (2,[(0,0,1)])
def p5 : Nat × List (Nat × Nat × Nat) := (2,[(2,1,2),(3,1,2),(3,4,0)])
def p6 : Nat × List (Nat × Nat × Nat) := (2,[(0,0,1),(0,3,2)])
def p7 : Nat × List (Nat × Nat × Nat) := (2,[(3,1,2),(3,3,0)])
def p8 : Nat × List (Nat × Nat × Nat) := (2,[(0,0,1),(2,3,2)])
def p9 : Nat × List (Nat × Nat × Nat) := (2,[(1,0,2),(0,3,1)])
def p10 : Nat × List (Nat × Nat × Nat) := (2,[(2,1,2),(0,0,1)])
def p11 : Nat × List (Nat × Nat × Nat) := (2,[])
def p12 : Nat × List (Nat × Nat × Nat) := (0,[])
def p13 : Nat × List (Nat × Nat × Nat) := (2,[(2,1,2),(3,1,2)])
def p14 : Nat × List (Nat × Nat × Nat) := (2,[(0,0,1),(1,3,2)])
def p15 : Nat × List (Nat × Nat × Nat) := (2,[(1,0,2)])
def p16 : Nat × List (Nat × Nat × Nat) := (2,[(1,1,2)])
def p17 : Nat × List (Nat × Nat × Nat) := (2,[(1,1,2),(0,3,0)])
def p18 : Nat × List (Nat × Nat × Nat) := (2,[(2,0,1),(2,3,2)])
def p19 : Nat × List (Nat × Nat × Nat) := (2,[(3,0,1),(2,3,2)])
def p20 : Nat × List (Nat × Nat × Nat) := (2,[(3,0,2)])
def p21 : Nat × List (Nat × Nat × Nat) := (2,[(3,1,2)])
def p22 : Nat × List (Nat × Nat × Nat) := (2,[(2,1,2),(0,0,1),(3,4,2)])
def p23 : Nat × List (Nat × Nat × Nat) := (2,[(0,0,1),(3,3,2)])
def p24 : Nat × List (Nat × Nat × Nat) := (3,[])
def p25 : Nat × List (Nat × Nat × Nat) := (2,[(2,0,2),(3,3,1)])
def p26 : Nat × List (Nat × Nat × Nat) := (2,[(2,1,2),(3,3,0)])
def p27 : Nat × List (Nat × Nat × Nat) := (2,[(2,1,2),(2,0,1),(0,4,2)])
def p28 : Nat × List (Nat × Nat × Nat) := (2,[(3,0,2),(3,3,1),(0,0,2)])
def p29 : Nat × List (Nat × Nat × Nat) := (1,[])
def p30 : Nat × List (Nat × Nat × Nat) := (2,[(0,0,2)])
def p31 : Nat × List (Nat × Nat × Nat) := (2,[(2,0,1),(0,3,2)])
def p32 : Nat × List (Nat × Nat × Nat) := (2,[(1,0,1),(2,3,2),(0,0,1)])
def p33 : Nat × List (Nat × Nat × Nat) := (2,[(2,0,2),(3,0,2),(3,4,1)])
def p34 : Nat × List (Nat × Nat × Nat) := (2,[(2,0,2)])
def p35 : Nat × List (Nat × Nat × Nat) := (2,[(3,0,1),(0,3,2)])
def p36 : Nat × List (Nat × Nat × Nat) := (2,[(0,1,2)])
def p37 : Nat × List (Nat × Nat × Nat) := (2,[(2,0,1),(1,1,2)])
def p38 : Nat × List (Nat × Nat × Nat) := (2,[(2,1,2),(2,0,1)])
def p39 : Nat × List (Nat × Nat × Nat) := (2,[(3,0,2),(3,3,1)])
def p40 : Nat × List (Nat × Nat × Nat) := (2,[(2,1,2)])
def p41 : Nat × List (Nat × Nat × Nat) := (2,[(2,0,1)])
def p42 : Nat × List (Nat × Nat × Nat) := (2,[(3,0,1)])
def p43 : Nat × List (Nat × Nat × Nat) := (2,[(1,0,1)])
def p44 : Nat × List (Nat × Nat × Nat) := (2,[(1,0,1),(0,3,2)])
def p45 : Nat × List (Nat × Nat × Nat) := (2,[(1,0,1),(2,3,2)])
def p46 : Nat × List (Nat × Nat × Nat) := (2,[(1,0,1),(1,3,2)])
def p47 : Nat × List (Nat × Nat × Nat) := (2,[(2,0,2),(1,3,1)])
def p48 : Nat × List (Nat × Nat × Nat) := (2,[(2,1,2),(1,3,0)])
def p49 : Nat × List (Nat × Nat × Nat) := (2,[(1,0,2),(2,3,1)])
def p50 : Nat × List (Nat × Nat × Nat) := (2,[(2,0,1),(1,3,2)])
def p51 : Nat × List (Nat × Nat × Nat) := (0,[(3,0,1)])
def p52 : Nat × List (Nat × Nat × Nat) := (2,[(1,0,1),(2,3,2),(2,0,1)])
def p53 : Nat × List (Nat × Nat × Nat) := (2,[(0,1,2),(3,3,0)])
def p54 : Nat × List (Nat × Nat × Nat) := (3,[(0,0,2)])
def p55 : Nat × List (Nat × Nat × Nat) := (2,[(1,1,2),(2,3,0)])
def p56 : Nat × List (Nat × Nat × Nat) := (2,[(3,0,1),(1,3,2)])
def p57 : Nat × List (Nat × Nat × Nat) := (2,[(0,0,2),(3,3,1)])
def p58 : Nat × List (Nat × Nat × Nat) := (2,[(3,0,1),(3,3,2)])
def p59 : Nat × List (Nat × Nat × Nat) := (2,[(0,0,2),(0,1,2)])
def p60 : Nat × List (Nat × Nat × Nat) := (2,[(2,0,2),(2,1,2)])
def p61 : Nat × List (Nat × Nat × Nat) := (2,[(2,1,2),(0,0,2)])
def p62 : Nat × List (Nat × Nat × Nat) := (2,[(0,1,2),(1,3,0)])
def p63 : Nat × List (Nat × Nat × Nat) := (2,[(2,0,2),(0,1,2)])
def p64 : Nat × List (Nat × Nat × Nat) := (2,[(2,0,2),(3,0,1)])
def p65 : Nat × List (Nat × Nat × Nat) := (2,[(2,1,2),(2,0,2),(1,4,1)])
def p66 : Nat × List (Nat × Nat × Nat) := (2,[(3,0,2),(1,3,1)])
def p67 : Nat × List (Nat × Nat × Nat) := (2,[(2,0,1),(3,3,2)])
def p68 : Nat × List (Nat × Nat × Nat) := (2,[(0,1,2),(1,1,2)])
def p69 : Nat × List (Nat × Nat × Nat) := (1,[(2,1,2)])
def p70 : Nat × List (Nat × Nat × Nat) := (2,[(0,0,2),(1,3,1)])
def p71 : Nat × List (Nat × Nat × Nat) := (0,[(0,1,2)])
def s0 : List Sig := [w0,w1,w2,w3]
def c0r := [p0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p0ok : Zw true (W goal) 3 s0.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c0r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s1 : List Sig := [w1,w2,w3,w4,w5]
def c1r := [p0,p1,p2,p3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p1ok : Zw true (W goal) 4 s1.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c1r.map (ZR true cuts)) (known := [s0])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p0ok
  · decide +kernel
def s2 : List Sig := [w2,w3,w4,w5,w6]
def c2r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p2ok : Zw true (W goal) 4 s2.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c2r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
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
def s4 : List Sig := [w7,w2,w3,w4,w5]
def c4r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p4ok : Zw true (W goal) 4 s4.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c4r.map (ZR true cuts)) (known := [s3])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p3ok
  · decide +kernel
def s5 : List Sig := [w8,w2,w3,w5]
def c5r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p5ok : Zw true (W goal) 3 s5.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c5r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s6 : List Sig := [w2,w3,w9,w4,w5]
def c6r := [p4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p6ok : Zw true (W goal) 4 s6.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c6r.map (ZR true cuts)) (known := [s5])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p5ok
  · decide +kernel
def s7 : List Sig := [w2,w10,w3,w5]
def c7r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p7ok : Zw true (W goal) 3 s7.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c7r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s8 : List Sig := [w0,w2,w11,w3]
def c8r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p8ok : Zw true (W goal) 3 s8.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c8r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s9 : List Sig := [w2,w11,w3,w4,w5]
def c9r := [p0]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p9ok : Zw true (W goal) 4 s9.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c9r.map (ZR true cuts)) (known := [s7,s8])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p7ok
    · exact p8ok
  · decide +kernel
def s10 : List Sig := [w12,w0,w2,w3]
def c10r := [p5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p10ok : Zw true (W goal) 3 s10.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c10r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s11 : List Sig := [w12,w2,w3,w4,w5]
def c11r := [p6,p7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p11ok : Zw true (W goal) 4 s11.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c11r.map (ZR true cuts)) (known := [s10])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p10ok
  · decide +kernel
def s12 : List Sig := [w2,w3,w13,w4,w5]
def c12r := [p8,p9,p10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p12ok : Zw true (W goal) 4 s12.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c12r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s13 : List Sig := [w2,w3,w5,w14]
def c13r := [p0,p2,p10]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p13ok : Zw true (W goal) 4 s13.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c13r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s14 : List Sig := [w0,w2,w15,w5]
def c14r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p14ok : Zw true (W goal) 3 s14.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c14r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s15 : List Sig := [w0,w2,w16,w5]
def c15r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p15ok : Zw true (W goal) 3 s15.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c15r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s16 : List Sig := [w0,w2,w3,w5]
def c16r := [p0,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p16ok : Zw true (W goal) 4 s16.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c16r.map (ZR true cuts)) (known := [s0,s3,s8,s10,s14,s15])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p0ok
    · exact p3ok
    · exact p8ok
    · exact p10ok
    · exact p14ok
    · exact p15ok
  · decide +kernel
def s17 : List Sig := [w2,w16,w4,w5]
def c17r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p17ok : Zw true (W goal) 3 s17.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c17r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s18 : List Sig := [w0,w2,w3,w4,w5]
def c18r := [p0,p3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p18ok : Zw true (W goal) 4 s18.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c18r.map (ZR true cuts)) (known := [s17])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p17ok
  · decide +kernel
def s19 : List Sig := [w2,w3,w4,w5]
def c19r := [p0,p4,p3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p19ok : Zw true (W goal) 5 s19.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c19r.map (ZR true cuts)) (known := [s1,s2,s4,s6,s9,s11,s12,s13,s16,s18])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p1ok
    · exact p2ok
    · exact p4ok
    · exact p6ok
    · exact p9ok
    · exact p11ok
    · exact p12ok
    · exact p13ok
    · exact p16ok
    · exact p18ok
  · decide +kernel
def s20 : List Sig := [w2,w17,w3,w4,w5]
def c20r := [p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p20ok : Zw true (W goal) 4 s20.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c20r.map (ZR true cuts)) (known := [s7])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p7ok
  · decide +kernel
def s21 : List Sig := [w0,w2,w3,w18]
def c21r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p21ok : Zw true (W goal) 3 s21.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c21r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s22 : List Sig := [w2,w3,w4,w5,w18]
def c22r := [p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p22ok : Zw true (W goal) 4 s22.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c22r.map (ZR true cuts)) (known := [s21])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p21ok
  · decide +kernel
def s23 : List Sig := [w19,w2,w3,w4,w5]
def c23r := [p6]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p23ok : Zw true (W goal) 4 s23.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c23r.map (ZR true cuts)) (known := [s17])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p17ok
  · decide +kernel
def s24 : List Sig := [w0,w2,w20,w3]
def c24r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p24ok : Zw true (W goal) 3 s24.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c24r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s25 : List Sig := [w2,w20,w3,w4,w5]
def c25r := [p2,p3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p25ok : Zw true (W goal) 4 s25.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c25r.map (ZR true cuts)) (known := [s24])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p24ok
  · decide +kernel
def s26 : List Sig := [w21,w22,w3,w5]
def c26r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p26ok : Zw true (W goal) 3 s26.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c26r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s27 : List Sig := [w2,w22,w3,w5,w14]
def c27r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p27ok : Zw true (W goal) 4 s27.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c27r.map (ZR true cuts)) (known := [s26])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p26ok
  · decide +kernel
def s28 : List Sig := [w0,w2,w22,w3,w5]
def c28r := [p3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p28ok : Zw true (W goal) 4 s28.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c28r.map (ZR true cuts)) (known := [s21,s24])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p21ok
    · exact p24ok
  · decide +kernel
def s29 : List Sig := [w2,w22,w3,w4,w5]
def c29r := [p0,p11,p4,p3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p29ok : Zw true (W goal) 5 s29.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c29r.map (ZR true cuts)) (known := [s20,s22,s23,s25,s27,s28])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p20ok
    · exact p22ok
    · exact p23ok
    · exact p25ok
    · exact p27ok
    · exact p28ok
  · decide +kernel
def s30 : List Sig := [w23,w22,w24,w4,w5]
def c30r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p30ok : Zw true (W goal) 4 s30.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c30r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s31 : List Sig := [w25,w22,w3,w4,w5]
def c31r := [p11,p4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p31ok : Zw true (W goal) 4 s31.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c31r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s32 : List Sig := [w10,w22,w3,w24,w5]
def c32r := [p12,p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p32ok : Zw true (W goal) 4 s32.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c32r.map (ZR true cuts)) (known := [s7])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p7ok
  · decide +kernel
def s33 : List Sig := [w26,w3,w24,w4]
def c33r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p33ok : Zw true (W goal) 3 s33.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c33r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s34 : List Sig := [w17,w3,w24,w4,w18]
def c34r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p34ok : Zw true (W goal) 4 s34.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c34r.map (ZR true cuts)) (known := [s33])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p33ok
  · decide +kernel
def s35 : List Sig := [w17,w22,w3,w24,w4,w5]
def c35r := [p12,p4,p6,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p35ok : Zw true (W goal) 5 s35.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c35r.map (ZR true cuts)) (known := [s20,s30,s31,s32,s34])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p20ok
    · exact p30ok
    · exact p31ok
    · exact p32ok
    · exact p34ok
  · decide +kernel
def s36 : List Sig := [w11,w3,w24,w4,w18]
def c36r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p36ok : Zw true (W goal) 4 s36.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c36r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s37 : List Sig := [w12,w3,w24,w4,w18]
def c37r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p37ok : Zw true (W goal) 4 s37.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c37r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s38 : List Sig := [w3,w24,w13,w4,w18]
def c38r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p38ok : Zw true (W goal) 4 s38.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c38r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s39 : List Sig := [w16,w24,w4,w18]
def c39r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p39ok : Zw true (W goal) 3 s39.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c39r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s40 : List Sig := [w0,w3,w24,w4,w18]
def c40r := [p11,p13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p40ok : Zw true (W goal) 4 s40.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c40r.map (ZR true cuts)) (known := [s39])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p39ok
  · decide +kernel
def s41 : List Sig := [w19,w3,w24,w4,w18]
def c41r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p41ok : Zw true (W goal) 4 s41.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c41r.map (ZR true cuts)) (known := [s39])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p39ok
  · decide +kernel
def s42 : List Sig := [w3,w24,w4,w5,w18]
def c42r := [p11,p14,p8,p15,p9,p16,p17,p18,p19,p20,p21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p42ok : Zw true (W goal) 5 s42.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c42r.map (ZR true cuts)) (known := [s36,s37,s38,s40,s41])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p36ok
    · exact p37ok
    · exact p38ok
    · exact p40ok
    · exact p41ok
  · decide +kernel
def s43 : List Sig := [w0,w22,w3,w24,w18]
def c43r := [p22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p43ok : Zw true (W goal) 4 s43.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c43r.map (ZR true cuts)) (known := [s21])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p21ok
  · decide +kernel
def s44 : List Sig := [w22,w3,w24,w4,w5,w18]
def c44r := [p2,p14,p23,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p44ok : Zw true (W goal) 5 s44.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c44r.map (ZR true cuts)) (known := [s22,s34,s41,s43])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p22ok
    · exact p34ok
    · exact p41ok
    · exact p43ok
  · decide +kernel
def s45 : List Sig := [w16,w27,w4,w5]
def c45r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p45ok : Zw true (W goal) 3 s45.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c45r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s46 : List Sig := [w16,w24,w28,w5]
def c46r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p46ok : Zw true (W goal) 3 s46.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c46r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s47 : List Sig := [w19,w16,w24,w4,w5]
def c47r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p47ok : Zw true (W goal) 4 s47.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c47r.map (ZR true cuts)) (known := [s39,s45,s46])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p39ok
    · exact p45ok
    · exact p46ok
  · decide +kernel
def s48 : List Sig := [w3,w27,w4,w5]
def c48r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p48ok : Zw true (W goal) 4 s48.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c48r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s49 : List Sig := [w19,w3,w27,w4,w5]
def c49r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p49ok : Zw true (W goal) 4 s49.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c49r.map (ZR true cuts)) (known := [s45])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p45ok
  · decide +kernel
def s50 : List Sig := [w19,w3,w24,w28,w5]
def c50r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p50ok : Zw true (W goal) 4 s50.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c50r.map (ZR true cuts)) (known := [s46])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p46ok
  · decide +kernel
def s51 : List Sig := [w19,w3,w24,w4,w5]
def c51r := [p11,p14,p8,p25,p26]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p51ok : Zw true (W goal) 5 s51.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c51r.map (ZR true cuts)) (known := [s41,s47,s48,s49,s50])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p41ok
    · exact p47ok
    · exact p48ok
    · exact p49ok
    · exact p50ok
  · decide +kernel
def s52 : List Sig := [w22,w16,w24,w4,w5]
def c52r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p52ok : Zw true (W goal) 4 s52.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c52r.map (ZR true cuts)) (known := [s17,s39])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p17ok
    · exact p39ok
  · decide +kernel
def s53 : List Sig := [w22,w3,w27,w4,w5]
def c53r := [p11,p4]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p53ok : Zw true (W goal) 4 s53.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c53r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s54 : List Sig := [w22,w3,w24,w28,w5]
def c54r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p54ok : Zw true (W goal) 4 s54.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c54r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s55 : List Sig := [w19,w20,w3,w24,w4]
def c55r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p55ok : Zw true (W goal) 4 s55.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c55r.map (ZR true cuts)) (known := [s33])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p33ok
  · decide +kernel
def s56 : List Sig := [w19,w22,w3,w24,w4,w5]
def c56r := [p4,p6,p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p56ok : Zw true (W goal) 5 s56.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c56r.map (ZR true cuts)) (known := [s23,s41,s52,s53,s54,s55])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p23ok
    · exact p41ok
    · exact p52ok
    · exact p53ok
    · exact p54ok
    · exact p55ok
  · decide +kernel
def s57 : List Sig := [w0,w20,w22,w3,w24]
def c57r := [p22]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p57ok : Zw true (W goal) 4 s57.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c57r.map (ZR true cuts)) (known := [s24])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p24ok
  · decide +kernel
def s58 : List Sig := [w20,w22,w3,w24,w4,w5]
def c58r := [p12,p2,p14,p23,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p58ok : Zw true (W goal) 5 s58.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c58r.map (ZR true cuts)) (known := [s25,s55,s57])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p25ok
    · exact p55ok
    · exact p57ok
  · decide +kernel
def s59 : List Sig := [w0,w22,w11,w3,w24]
def c59r := [p27,p28]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p59ok : Zw true (W goal) 4 s59.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c59r.map (ZR true cuts)) (known := [s8])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p8ok
  · decide +kernel
def s60 : List Sig := [w22,w11,w3,w24,w4,w5]
def c60r := [p12,p29,p6,p8,p30,p17,p31]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p60ok : Zw true (W goal) 5 s60.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c60r.map (ZR true cuts)) (known := [s9,s32,s36,s59])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p9ok
    · exact p32ok
    · exact p36ok
    · exact p59ok
  · decide +kernel
def s61 : List Sig := [w0,w22,w3,w29]
def c61r := [p5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p61ok : Zw true (W goal) 3 s61.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c61r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s62 : List Sig := [w22,w3,w29,w4,w5]
def c62r := [p18,p7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p62ok : Zw true (W goal) 4 s62.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c62r.map (ZR true cuts)) (known := [s61])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p61ok
  · decide +kernel
def s63 : List Sig := [w12,w0,w22,w3,w24]
def c63r := [p32,p33,p5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p63ok : Zw true (W goal) 4 s63.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c63r.map (ZR true cuts)) (known := [s10,s61])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p10ok
    · exact p61ok
  · decide +kernel
def s64 : List Sig := [w12,w22,w3,w24,w4,w5]
def c64r := [p12,p29,p4,p6,p8,p18,p34,p7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p64ok : Zw true (W goal) 5 s64.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c64r.map (ZR true cuts)) (known := [s11,s37,s54,s62,s63])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p11ok
    · exact p37ok
    · exact p54ok
    · exact p62ok
    · exact p63ok
  · decide +kernel
def s65 : List Sig := [w30,w22,w3,w4,w5]
def c65r := [p9,p35]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p65ok : Zw true (W goal) 4 s65.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c65r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s66 : List Sig := [w22,w3,w24,w13,w4,w5]
def c66r := [p12,p4,p6,p8,p36,p9,p10,p35,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p66ok : Zw true (W goal) 5 s66.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c66r.map (ZR true cuts)) (known := [s12,s30,s38,s65])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p12ok
    · exact p30ok
    · exact p38ok
    · exact p65ok
  · decide +kernel
def s67 : List Sig := [w31,w22,w3,w24,w5]
def c67r := [p29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p67ok : Zw true (W goal) 4 s67.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c67r.map (ZR true cuts)) (known := [s26])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p26ok
  · decide +kernel
def s68 : List Sig := [w22,w32,w33,w5]
def c68r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p68ok : Zw true (W goal) 3 s68.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c68r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s69 : List Sig := [w34,w22,w32,w5]
def c69r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p69ok : Zw true (W goal) 3 s69.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c69r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s70 : List Sig := [w22,w3,w32,w5]
def c70r := [p29,p2,p37]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p70ok : Zw true (W goal) 4 s70.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c70r.map (ZR true cuts)) (known := [s26,s68,s69])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p26ok
    · exact p68ok
    · exact p69ok
  · decide +kernel
def s71 : List Sig := [w22,w3,w24,w5,w14]
def c71r := [p12,p29,p2,p37,p10,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p71ok : Zw true (W goal) 5 s71.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c71r.map (ZR true cuts)) (known := [s13,s27,s67,s70])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p13ok
    · exact p27ok
    · exact p67ok
    · exact p70ok
  · decide +kernel
def s72 : List Sig := [w0,w22,w15,w24,w5]
def c72r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p72ok : Zw true (W goal) 4 s72.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c72r.map (ZR true cuts)) (known := [s14])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p14ok
  · decide +kernel
def s73 : List Sig := [w0,w22,w16,w24,w5]
def c73r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p73ok : Zw true (W goal) 4 s73.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c73r.map (ZR true cuts)) (known := [s15])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p15ok
  · decide +kernel
def s74 : List Sig := [w0,w22,w3,w24,w5]
def c74r := [p12,p29,p2,p10,p38,p39,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p74ok : Zw true (W goal) 5 s74.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c74r.map (ZR true cuts)) (known := [s16,s28,s43,s57,s59,s63,s72,s73])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p16ok
    · exact p28ok
    · exact p43ok
    · exact p57ok
    · exact p59ok
    · exact p63ok
    · exact p72ok
    · exact p73ok
  · decide +kernel
def s75 : List Sig := [w0,w22,w3,w24,w4,w5]
def c75r := [p12,p29,p6,p8,p40,p19,p39,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p75ok : Zw true (W goal) 5 s75.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c75r.map (ZR true cuts)) (known := [s18,s40,s52])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p18ok
    · exact p40ok
    · exact p52ok
  · decide +kernel
def s76 : List Sig := [w22,w3,w24,w4,w5]
def c76r := [p12,p29,p11,p4,p41,p42,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p76ok : Zw true (W goal) 6 s76.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c76r.map (ZR true cuts)) (known := [s19,s29,s35,s42,s44,s51,s56,s58,s60,s64,s66,s71,s74,s75])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p19ok
    · exact p29ok
    · exact p35ok
    · exact p42ok
    · exact p44ok
    · exact p51ok
    · exact p56ok
    · exact p58ok
    · exact p60ok
    · exact p64ok
    · exact p66ok
    · exact p71ok
    · exact p74ok
    · exact p75ok
  · decide +kernel
def s77 : List Sig := [w3,w35,w36,w4,w5]
def c77r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p77ok : Zw true (W goal) 4 s77.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c77r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s78 : List Sig := [w3,w36,w4,w5,w37]
def c78r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p78ok : Zw true (W goal) 4 s78.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c78r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s79 : List Sig := [w38,w3,w36,w4,w5]
def c79r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p79ok : Zw true (W goal) 4 s79.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c79r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s80 : List Sig := [w39,w3,w36,w4,w5]
def c80r := [p29,p43]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p80ok : Zw true (W goal) 4 s80.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c80r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s81 : List Sig := [w3,w36,w4,w5]
def c81r := [p29,p43,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p81ok : Zw true (W goal) 5 s81.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c81r.map (ZR true cuts)) (known := [s77,s78,s79,s80])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p77ok
    · exact p78ok
    · exact p79ok
    · exact p80ok
  · decide +kernel
def s82 : List Sig := [w3,w24,w4,w40]
def c82r := [p12,p29,p44]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p82ok : Zw true (W goal) 5 s82.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c82r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s83 : List Sig := [w41,w3,w24,w4]
def c83r := [p29,p45,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p83ok : Zw true (W goal) 5 s83.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c83r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s84 : List Sig := [w41,w3,w24,w4,w5]
def c84r := [p29,p11,p30,p36,p46,p45,p18,p34,p47,p40,p48,p19,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p84ok : Zw true (W goal) 5 s84.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c84r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s85 : List Sig := [w3,w24,w4,w42,w5]
def c85r := [p12,p29,p11,p43,p41,p42,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p85ok : Zw true (W goal) 6 s85.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c85r.map (ZR true cuts)) (known := [s81,s82,s83,s84])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p81ok
    · exact p82ok
    · exact p83ok
    · exact p84ok
  · decide +kernel
def s86 : List Sig := [w11,w3,w24,w4,w43]
def c86r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p86ok : Zw true (W goal) 4 s86.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c86r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s87 : List Sig := [w3,w29,w4,w43]
def c87r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p87ok : Zw true (W goal) 3 s87.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c87r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s88 : List Sig := [w12,w3,w24,w4,w43]
def c88r := [p29,p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p88ok : Zw true (W goal) 4 s88.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c88r.map (ZR true cuts)) (known := [s87])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p87ok
  · decide +kernel
def s89 : List Sig := [w3,w24,w4,w5,w43]
def c89r := [p29,p11,p8,p36,p46,p15,p49,p50,p18,p40,p26,p20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p89ok : Zw true (W goal) 5 s89.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c89r.map (ZR true cuts)) (known := [s86,s88])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p86ok
    · exact p88ok
  · decide +kernel
def s90 : List Sig := [w44,w10,w3,w24,w5]
def c90r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p90ok : Zw true (W goal) 4 s90.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c90r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s91 : List Sig := [w0,w44,w11,w3,w24]
def c91r := [p27,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p91ok : Zw true (W goal) 4 s91.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c91r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s92 : List Sig := [w44,w11,w3,w24,w4,w5]
def c92r := [p12,p29,p6,p31,p18,p26,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p92ok : Zw true (W goal) 5 s92.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c92r.map (ZR true cuts)) (known := [s86,s90,s91])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p86ok
    · exact p90ok
    · exact p91ok
  · decide +kernel
def s93 : List Sig := [w0,w44,w3,w29]
def c93r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p93ok : Zw true (W goal) 3 s93.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c93r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s94 : List Sig := [w44,w3,w29,w4,w5]
def c94r := [p51]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p94ok : Zw true (W goal) 4 s94.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c94r.map (ZR true cuts)) (known := [s87,s93])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p87ok
    · exact p93ok
  · decide +kernel
def s95 : List Sig := [w44,w3,w24,w28,w5]
def c95r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p95ok : Zw true (W goal) 4 s95.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c95r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s96 : List Sig := [w12,w0,w44,w3,w24]
def c96r := [p52,p27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p96ok : Zw true (W goal) 4 s96.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c96r.map (ZR true cuts)) (known := [s93])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p93ok
  · decide +kernel
def s97 : List Sig := [w12,w44,w3,w24,w4,w5]
def c97r := [p12,p29,p8,p53,p41,p31,p18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p97ok : Zw true (W goal) 5 s97.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c97r.map (ZR true cuts)) (known := [s88,s94,s95,s96])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p88ok
    · exact p94ok
    · exact p95ok
    · exact p96ok
  · decide +kernel
def s98 : List Sig := [w0,w45,w3,w5]
def c98r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p98ok : Zw true (W goal) 3 s98.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c98r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s99 : List Sig := [w0,w46,w3,w24,w5]
def c99r := [p27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p99ok : Zw true (W goal) 4 s99.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c99r.map (ZR true cuts)) (known := [s98])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p98ok
  · decide +kernel
def s100 : List Sig := [w0,w44,w3,w24,w5]
def c100r := [p12,p29,p37,p10,p38,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p100ok : Zw true (W goal) 5 s100.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c100r.map (ZR true cuts)) (known := [s91,s96,s99])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p91ok
    · exact p96ok
    · exact p99ok
  · decide +kernel
def s101 : List Sig := [w44,w3,w24,w4,w5]
def c101r := [p12,p29,p11,p4,p43,p41,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p101ok : Zw true (W goal) 6 s101.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c101r.map (ZR true cuts)) (known := [s89,s92,s97,s100])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p89ok
    · exact p92ok
    · exact p97ok
    · exact p100ok
  · decide +kernel
def s102 : List Sig := [w3,w47,w13,w4]
def c102r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p102ok : Zw true (W goal) 3 s102.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c102r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s103 : List Sig := [w0,w3,w47,w4]
def c103r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p103ok : Zw true (W goal) 3 s103.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c103r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s104 : List Sig := [w3,w47,w4,w5]
def c104r := [p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p104ok : Zw true (W goal) 4 s104.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c104r.map (ZR true cuts)) (known := [s102,s103])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p102ok
    · exact p103ok
  · decide +kernel
def s105 : List Sig := [w3,w47,w4,w5,w48]
def c105r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p105ok : Zw true (W goal) 4 s105.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c105r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s106 : List Sig := [w30,w3,w4,w48]
def c106r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p106ok : Zw true (W goal) 3 s106.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c106r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s107 : List Sig := [w3,w24,w13,w4,w48]
def c107r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p107ok : Zw true (W goal) 4 s107.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c107r.map (ZR true cuts)) (known := [s102,s106])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p102ok
    · exact p106ok
  · decide +kernel
def s108 : List Sig := [w0,w3,w24,w4,w48]
def c108r := [p11,p13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p108ok : Zw true (W goal) 4 s108.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c108r.map (ZR true cuts)) (known := [s103])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p103ok
  · decide +kernel
def s109 : List Sig := [w3,w24,w4,w5,w48]
def c109r := [p11,p8,p30,p46,p16,p55,p34,p25,p56,p19,p21,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p109ok : Zw true (W goal) 5 s109.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c109r.map (ZR true cuts)) (known := [s104,s105,s107,s108])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p104ok
    · exact p105ok
    · exact p107ok
    · exact p108ok
  · decide +kernel
def s110 : List Sig := [w23,w49,w24,w4,w5]
def c110r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p110ok : Zw true (W goal) 4 s110.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c110r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s111 : List Sig := [w30,w49,w3,w4,w5]
def c111r := [p12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p111ok : Zw true (W goal) 4 s111.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c111r.map (ZR true cuts)) (known := [s106])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p106ok
  · decide +kernel
def s112 : List Sig := [w49,w3,w24,w13,w4,w5]
def c112r := [p12,p29,p6,p25,p42,p35,p19,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p112ok : Zw true (W goal) 5 s112.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c112r.map (ZR true cuts)) (known := [s107,s110,s111])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p107ok
    · exact p110ok
    · exact p111ok
  · decide +kernel
def s113 : List Sig := [w49,w16,w24,w4,w5]
def c113r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p113ok : Zw true (W goal) 4 s113.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c113r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s114 : List Sig := [w0,w49,w3,w24,w4,w5]
def c114r := [p12,p29,p8,p57,p10,p35,p19,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p114ok : Zw true (W goal) 5 s114.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c114r.map (ZR true cuts)) (known := [s108,s113])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p108ok
    · exact p113ok
  · decide +kernel
def s115 : List Sig := [w49,w3,w24,w4,w5]
def c115r := [p12,p29,p11,p4,p43,p42,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p115ok : Zw true (W goal) 6 s115.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c115r.map (ZR true cuts)) (known := [s109,s112,s114])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p109ok
    · exact p112ok
    · exact p114ok
  · decide +kernel
def s116 : List Sig := [w10,w3,w24,w4,w5]
def c116r := [p12,p11,p6,p8,p57,p43,p16,p40,p26,p42,p35,p58]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p116ok : Zw true (W goal) 5 s116.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c116r.map (ZR true cuts)) (known := [s32,s90])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p32ok
    · exact p90ok
  · decide +kernel
def s117 : List Sig := [w0,w50,w3,w4]
def c117r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p117ok : Zw true (W goal) 3 s117.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c117r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s118 : List Sig := [w0,w3,w51,w24,w4]
def c118r := [p27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p118ok : Zw true (W goal) 4 s118.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c118r.map (ZR true cuts)) (known := [s117])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p117ok
  · decide +kernel
def s119 : List Sig := [w0,w11,w3,w24,w4]
def c119r := [p12,p29,p59,p60,p61,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p119ok : Zw true (W goal) 5 s119.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c119r.map (ZR true cuts)) (known := [s59,s91,s118])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p59ok
    · exact p91ok
    · exact p118ok
  · decide +kernel
def s120 : List Sig := [w11,w3,w24,w4,w5]
def c120r := [p12,p29,p11,p30,p34,p20,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p120ok : Zw true (W goal) 6 s120.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c120r.map (ZR true cuts)) (known := [s60,s92,s116,s119])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p60ok
    · exact p92ok
    · exact p116ok
    · exact p119ok
  · decide +kernel
def s121 : List Sig := [w52,w24,w4,w5,w53]
def c121r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p121ok : Zw true (W goal) 4 s121.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c121r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s122 : List Sig := [w3,w32,w54,w5]
def c122r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p122ok : Zw true (W goal) 3 s122.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c122r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s123 : List Sig := [w3,w32,w4,w5,w53]
def c123r := [p29]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p123ok : Zw true (W goal) 4 s123.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c123r.map (ZR true cuts)) (known := [s122])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p122ok
  · decide +kernel
def s124 : List Sig := [w55,w3,w5,w14]
def c124r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p124ok : Zw true (W goal) 3 s124.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c124r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s125 : List Sig := [w3,w24,w54,w5,w14]
def c125r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p125ok : Zw true (W goal) 4 s125.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c125r.map (ZR true cuts)) (known := [s122,s124])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p122ok
    · exact p124ok
  · decide +kernel
def s126 : List Sig := [w3,w24,w4,w5,w53,w14]
def c126r := [p12,p29,p14,p46,p15,p18,p19,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p126ok : Zw true (W goal) 5 s126.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c126r.map (ZR true cuts)) (known := [s121,s123,s125])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p121ok
    · exact p123ok
    · exact p125ok
  · decide +kernel
def s127 : List Sig := [w16,w24,w4,w5,w53]
def c127r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p127ok : Zw true (W goal) 4 s127.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c127r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s128 : List Sig := [w0,w55,w3,w5]
def c128r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p128ok : Zw true (W goal) 3 s128.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c128r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s129 : List Sig := [w0,w3,w24,w54,w5]
def c129r := [p11,p13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p129ok : Zw true (W goal) 4 s129.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c129r.map (ZR true cuts)) (known := [s128])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p128ok
  · decide +kernel
def s130 : List Sig := [w0,w3,w24,w4,w5,w53]
def c130r := [p12,p29,p8,p46,p50,p60,p19,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p130ok : Zw true (W goal) 5 s130.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c130r.map (ZR true cuts)) (known := [s127,s129])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p127ok
    · exact p129ok
  · decide +kernel
def s131 : List Sig := [w55,w3,w4,w5]
def c131r := [p3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p131ok : Zw true (W goal) 4 s131.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c131r.map (ZR true cuts)) (known := [s124,s128])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p124ok
    · exact p128ok
  · decide +kernel
def s132 : List Sig := [w55,w3,w54,w4,w5]
def c132r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p132ok : Zw true (W goal) 4 s132.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c132r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s133 : List Sig := [w3,w24,w54,w4,w5]
def c133r := [p11,p4,p14,p8,p36,p62,p9,p41,p35,p19,p21,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p133ok : Zw true (W goal) 5 s133.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c133r.map (ZR true cuts)) (known := [s125,s129,s131,s132])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p125ok
    · exact p129ok
    · exact p131ok
    · exact p132ok
  · decide +kernel
def s134 : List Sig := [w3,w24,w4,w5,w53]
def c134r := [p12,p29,p11,p15,p34,p20,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p134ok : Zw true (W goal) 6 s134.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c134r.map (ZR true cuts)) (known := [s126,s130,s133])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p126ok
    · exact p130ok
    · exact p133ok
  · decide +kernel
def s135 : List Sig := [w0,w3,w56,w29]
def c135r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p135ok : Zw true (W goal) 3 s135.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c135r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s136 : List Sig := [w3,w56,w29,w4,w5]
def c136r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p136ok : Zw true (W goal) 4 s136.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c136r.map (ZR true cuts)) (known := [s135])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p135ok
  · decide +kernel
def s137 : List Sig := [w57,w3,w29,w4]
def c137r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p137ok : Zw true (W goal) 3 s137.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c137r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s138 : List Sig := [w3,w29,w4,w58,w5]
def c138r := [p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p138ok : Zw true (W goal) 4 s138.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c138r.map (ZR true cuts)) (known := [s137])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p137ok
  · decide +kernel
def s139 : List Sig := [w0,w59,w3,w29]
def c139r := [p51]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p139ok : Zw true (W goal) 3 s139.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c139r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s140 : List Sig := [w59,w3,w29,w4,w5]
def c140r := [p51,p63,p64,p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p140ok : Zw true (W goal) 4 s140.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c140r.map (ZR true cuts)) (known := [s139])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p139ok
  · decide +kernel
def s141 : List Sig := [w60,w3,w29,w4,w5]
def c141r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p141ok : Zw true (W goal) 4 s141.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c141r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s142 : List Sig := [w3,w29,w13,w4]
def c142r := [p51,p63,p60]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p142ok : Zw true (W goal) 4 s142.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c142r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s143 : List Sig := [w3,w29,w4,w5,w14]
def c143r := [p8,p60,p56]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p143ok : Zw true (W goal) 4 s143.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c143r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s144 : List Sig := [w0,w15,w29,w4]
def c144r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p144ok : Zw true (W goal) 3 s144.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c144r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s145 : List Sig := [w0,w16,w29,w4]
def c145r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p145ok : Zw true (W goal) 3 s145.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c145r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s146 : List Sig := [w0,w3,w29,w4]
def c146r := [p51,p63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p146ok : Zw true (W goal) 4 s146.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c146r.map (ZR true cuts)) (known := [s61,s93,s135,s139,s144,s145])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p61ok
    · exact p93ok
    · exact p135ok
    · exact p139ok
    · exact p144ok
    · exact p145ok
  · decide +kernel
def s147 : List Sig := [w16,w29,w4,w5]
def c147r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p147ok : Zw true (W goal) 3 s147.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c147r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s148 : List Sig := [w0,w3,w29,w4,w5]
def c148r := [p51,p54]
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
def s149 : List Sig := [w3,w29,w4,w5]
def c149r := [p51,p34,p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p149ok : Zw true (W goal) 5 s149.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c149r.map (ZR true cuts)) (known := [s62,s94,s136,s138,s140,s141,s142,s143,s146,s148])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p62ok
    · exact p94ok
    · exact p136ok
    · exact p138ok
    · exact p140ok
    · exact p141ok
    · exact p142ok
    · exact p143ok
    · exact p146ok
    · exact p148ok
  · decide +kernel
def s150 : List Sig := [w19,w3,w29,w4,w5]
def c150r := [p18]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p150ok : Zw true (W goal) 4 s150.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c150r.map (ZR true cuts)) (known := [s147])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p147ok
  · decide +kernel
def s151 : List Sig := [w0,w3,w29,w61]
def c151r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p151ok : Zw true (W goal) 3 s151.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c151r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s152 : List Sig := [w3,w29,w4,w61,w5]
def c152r := [p63,p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p152ok : Zw true (W goal) 4 s152.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c152r.map (ZR true cuts)) (known := [s151])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p151ok
  · decide +kernel
def s153 : List Sig := [w62,w3,w29,w4,w5]
def c153r := [p8]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p153ok : Zw true (W goal) 4 s153.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c153r.map (ZR true cuts)) (known := [s87])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p87ok
  · decide +kernel
def s154 : List Sig := [w0,w3,w29,w28]
def c154r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p154ok : Zw true (W goal) 3 s154.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c154r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s155 : List Sig := [w3,w29,w28,w4,w5]
def c155r := [p63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p155ok : Zw true (W goal) 4 s155.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c155r.map (ZR true cuts)) (known := [s154])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p154ok
  · decide +kernel
def s156 : List Sig := [w12,w63,w3,w4]
def c156r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p156ok : Zw true (W goal) 3 s156.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c156r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s157 : List Sig := [w12,w3,w29,w13,w4]
def c157r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p157ok : Zw true (W goal) 4 s157.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c157r.map (ZR true cuts)) (known := [s156])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p156ok
  · decide +kernel
def s158 : List Sig := [w12,w0,w3,w29,w4]
def c158r := [p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p158ok : Zw true (W goal) 4 s158.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c158r.map (ZR true cuts)) (known := [s151,s154])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p151ok
    · exact p154ok
  · decide +kernel
def s159 : List Sig := [w12,w3,w29,w4,w5]
def c159r := [p51,p11,p34,p54]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p159ok : Zw true (W goal) 5 s159.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c159r.map (ZR true cuts)) (known := [s150,s152,s153,s155,s157,s158])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p150ok
    · exact p152ok
    · exact p153ok
    · exact p155ok
    · exact p157ok
    · exact p158ok
  · decide +kernel
def s160 : List Sig := [w12,w16,w24,w4,w5]
def c160r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p160ok : Zw true (W goal) 4 s160.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c160r.map (ZR true cuts)) (known := [s46,s147])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p46ok
    · exact p147ok
  · decide +kernel
def s161 : List Sig := [w12,w3,w27,w4,w5]
def c161r := [p11,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p161ok : Zw true (W goal) 4 s161.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c161r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s162 : List Sig := [w3,w24,w64,w5]
def c162r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p162ok : Zw true (W goal) 3 s162.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c162r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s163 : List Sig := [w19,w3,w24,w61,w5]
def c163r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p163ok : Zw true (W goal) 4 s163.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c163r.map (ZR true cuts)) (known := [s162])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p162ok
  · decide +kernel
def s164 : List Sig := [w19,w12,w3,w24,w4,w5]
def c164r := [p8,p18,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p164ok : Zw true (W goal) 5 s164.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c164r.map (ZR true cuts)) (known := [s37,s50,s150,s160,s161,s163])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p37ok
    · exact p50ok
    · exact p150ok
    · exact p160ok
    · exact p161ok
    · exact p163ok
  · decide +kernel
def s165 : List Sig := [w12,w0,w3,w24,w61]
def c165r := [p65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p165ok : Zw true (W goal) 4 s165.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c165r.map (ZR true cuts)) (known := [s151])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p151ok
  · decide +kernel
def s166 : List Sig := [w12,w3,w24,w4,w61,w5]
def c166r := [p29,p63,p47,p25,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p166ok : Zw true (W goal) 5 s166.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c166r.map (ZR true cuts)) (known := [s152,s163,s165])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p152ok
    · exact p163ok
    · exact p165ok
  · decide +kernel
def s167 : List Sig := [w12,w52,w24,w4,w5]
def c167r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p167ok : Zw true (W goal) 4 s167.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c167r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s168 : List Sig := [w12,w3,w65,w4,w5]
def c168r := [p11,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p168ok : Zw true (W goal) 4 s168.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c168r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s169 : List Sig := [w62,w3,w24,w28,w5]
def c169r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p169ok : Zw true (W goal) 4 s169.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c169r.map (ZR true cuts)) (known := [s162])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p162ok
  · decide +kernel
def s170 : List Sig := [w62,w12,w3,w24,w4,w5]
def c170r := [p29,p8,p18,p34]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p170ok : Zw true (W goal) 5 s170.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c170r.map (ZR true cuts)) (known := [s88,s153,s167,s168,s169])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p88ok
    · exact p153ok
    · exact p167ok
    · exact p168ok
    · exact p169ok
  · decide +kernel
def s171 : List Sig := [w3,w24,w28,w5,w14]
def c171r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p171ok : Zw true (W goal) 4 s171.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c171r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s172 : List Sig := [w0,w3,w24,w28,w5]
def c172r := [p11,p13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p172ok : Zw true (W goal) 4 s172.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c172r.map (ZR true cuts)) (known := [s46])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p46ok
  · decide +kernel
def s173 : List Sig := [w3,w24,w28,w4,w5]
def c173r := [p11,p6,p8,p36,p53,p43,p25,p42,p56,p19,p21]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p173ok : Zw true (W goal) 5 s173.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c173r.map (ZR true cuts)) (known := [s50,s54,s95,s171,s172])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p50ok
    · exact p54ok
    · exact p95ok
    · exact p171ok
    · exact p172ok
  · decide +kernel
def s174 : List Sig := [w12,w0,w3,w24,w28]
def c174r := [p65]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p174ok : Zw true (W goal) 4 s174.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c174r.map (ZR true cuts)) (known := [s154])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p154ok
  · decide +kernel
def s175 : List Sig := [w12,w3,w24,w28,w4,w5]
def c175r := [p63,p47,p25,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p175ok : Zw true (W goal) 5 s175.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c175r.map (ZR true cuts)) (known := [s50,s155,s169,s174])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p50ok
    · exact p155ok
    · exact p169ok
    · exact p174ok
  · decide +kernel
def s176 : List Sig := [w12,w3,w24,w66,w4]
def c176r := [p12]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p176ok : Zw true (W goal) 4 s176.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c176r.map (ZR true cuts)) (known := [s156])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p156ok
  · decide +kernel
def s177 : List Sig := [w12,w30,w67,w4]
def c177r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p177ok : Zw true (W goal) 3 s177.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c177r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s178 : List Sig := [w12,w30,w68,w4]
def c178r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p178ok : Zw true (W goal) 3 s178.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c178r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s179 : List Sig := [w12,w30,w3,w4]
def c179r := [p12,p59,p63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p179ok : Zw true (W goal) 4 s179.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c179r.map (ZR true cuts)) (known := [s156,s177,s178])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p156ok
    · exact p177ok
    · exact p178ok
  · decide +kernel
def s180 : List Sig := [w12,w3,w24,w13,w4]
def c180r := [p12,p29,p59,p63,p60,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p180ok : Zw true (W goal) 5 s180.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c180r.map (ZR true cuts)) (known := [s142,s157,s176,s179])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p142ok
    · exact p157ok
    · exact p176ok
    · exact p179ok
  · decide +kernel
def s181 : List Sig := [w12,w3,w32,w4,w5]
def c181r := [p46,p56]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p181ok : Zw true (W goal) 4 s181.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c181r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s182 : List Sig := [w12,w3,w24,w4,w5,w14]
def c182r := [p29,p8,p46,p16,p18,p34,p60,p56,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p182ok : Zw true (W goal) 5 s182.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c182r.map (ZR true cuts)) (known := [s143,s167,s171,s181])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p143ok
    · exact p167ok
    · exact p171ok
    · exact p181ok
  · decide +kernel
def s183 : List Sig := [w12,w0,w15,w24,w4]
def c183r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p183ok : Zw true (W goal) 4 s183.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c183r.map (ZR true cuts)) (known := [s144])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p144ok
  · decide +kernel
def s184 : List Sig := [w12,w0,w16,w24,w4]
def c184r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p184ok : Zw true (W goal) 4 s184.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c184r.map (ZR true cuts)) (known := [s145])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p145ok
  · decide +kernel
def s185 : List Sig := [w12,w0,w3,w24,w4]
def c185r := [p12,p29,p45,p63,p60,p61,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p185ok : Zw true (W goal) 5 s185.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c185r.map (ZR true cuts)) (known := [s63,s96,s146,s158,s165,s174,s183,s184])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p63ok
    · exact p96ok
    · exact p146ok
    · exact p158ok
    · exact p165ok
    · exact p174ok
    · exact p183ok
    · exact p184ok
  · decide +kernel
def s186 : List Sig := [w12,w0,w3,w24,w4,w5]
def c186r := [p12,p29,p8,p45,p18,p40,p19,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p186ok : Zw true (W goal) 5 s186.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c186r.map (ZR true cuts)) (known := [s148,s160,s172])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p148ok
    · exact p160ok
    · exact p172ok
  · decide +kernel
def s187 : List Sig := [w12,w3,w24,w4,w5]
def c187r := [p12,p29,p11,p30,p15,p34,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p187ok : Zw true (W goal) 6 s187.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c187r.map (ZR true cuts)) (known := [s51,s64,s97,s149,s159,s164,s166,s170,s173,s175,s180,s182,s185,s186])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p51ok
    · exact p64ok
    · exact p97ok
    · exact p149ok
    · exact p159ok
    · exact p164ok
    · exact p166ok
    · exact p170ok
    · exact p173ok
    · exact p175ok
    · exact p180ok
    · exact p182ok
    · exact p185ok
    · exact p186ok
  · decide +kernel
def s188 : List Sig := [w69,w70,w3,w4,w5]
def c188r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p188ok : Zw true (W goal) 4 s188.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c188r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s189 : List Sig := [w70,w3,w4,w71,w5]
def c189r := [p12,p20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p189ok : Zw true (W goal) 4 s189.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c189r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s190 : List Sig := [w72,w70,w3,w4,w5]
def c190r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p190ok : Zw true (W goal) 4 s190.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c190r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s191 : List Sig := [w73,w70,w3,w4,w5]
def c191r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p191ok : Zw true (W goal) 4 s191.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c191r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s192 : List Sig := [w70,w3,w4,w5]
def c192r := [p12,p20,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p192ok : Zw true (W goal) 5 s192.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c192r.map (ZR true cuts)) (known := [s188,s189,s190,s191])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p188ok
    · exact p189ok
    · exact p190ok
    · exact p191ok
  · decide +kernel
def s193 : List Sig := [w3,w24,w74,w5]
def c193r := [p12,p29,p66]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p193ok : Zw true (W goal) 5 s193.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c193r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s194 : List Sig := [w75,w3,w24,w5]
def c194r := [p12,p39,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p194ok : Zw true (W goal) 5 s194.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c194r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s195 : List Sig := [w75,w3,w24,w4,w5]
def c195r := [p12,p11,p4,p6,p23,p16,p41,p40,p48,p35,p19,p39,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p195ok : Zw true (W goal) 5 s195.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c195r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s196 : List Sig := [w76,w3,w24,w4,w5]
def c196r := [p12,p29,p11,p30,p15,p20,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p196ok : Zw true (W goal) 6 s196.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c196r.map (ZR true cuts)) (known := [s192,s193,s194,s195])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p192ok
    · exact p193ok
    · exact p194ok
    · exact p195ok
  · decide +kernel
def s197 : List Sig := [w23,w3,w24,w4,w5]
def c197r := [p12,p11,p6,p8,p53,p43,p15,p41,p31,p67,p34,p25]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p197ok : Zw true (W goal) 5 s197.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c197r.map (ZR true cuts)) (known := [s30,s110])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p30ok
    · exact p110ok
  · decide +kernel
def s198 : List Sig := [w77,w30,w3,w4,w5]
def c198r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p198ok : Zw true (W goal) 4 s198.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c198r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s199 : List Sig := [w30,w78,w3,w5]
def c199r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p199ok : Zw true (W goal) 3 s199.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c199r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s200 : List Sig := [w30,w3,w67,w4,w5]
def c200r := [p12,p36]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p200ok : Zw true (W goal) 4 s200.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c200r.map (ZR true cuts)) (known := [s177,s199])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p177ok
    · exact p199ok
  · decide +kernel
def s201 : List Sig := [w79,w30,w3,w4,w5]
def c201r := [p12,p63]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p201ok : Zw true (W goal) 4 s201.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c201r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s202 : List Sig := [w30,w68,w3,w4,w5]
def c202r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p202ok : Zw true (W goal) 4 s202.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c202r.map (ZR true cuts)) (known := [s178])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p178ok
  · decide +kernel
def s203 : List Sig := [w80,w30,w3,w4,w5]
def c203r := [p68]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p203ok : Zw true (W goal) 4 s203.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c203r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s204 : List Sig := [w30,w3,w4,w5]
def c204r := [p12,p69,p36]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p204ok : Zw true (W goal) 5 s204.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c204r.map (ZR true cuts)) (known := [s65,s111,s179,s198,s200,s201,s202,s203])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p65ok
    · exact p111ok
    · exact p179ok
    · exact p198ok
    · exact p200ok
    · exact p201ok
    · exact p202ok
    · exact p203ok
  · decide +kernel
def s205 : List Sig := [w3,w24,w13,w4,w5]
def c205r := [p12,p29,p11,p36,p40,p21,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p205ok : Zw true (W goal) 6 s205.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c205r.map (ZR true cuts)) (known := [s66,s112,s180,s197,s204])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p66ok
    · exact p112ok
    · exact p180ok
    · exact p197ok
    · exact p204ok
  · decide +kernel
def s206 : List Sig := [w52,w3,w24,w4,w5]
def c206r := [p29,p11,p4,p14,p8,p30,p70,p17,p31,p18,p42,p20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p206ok : Zw true (W goal) 5 s206.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c206r.map (ZR true cuts)) (known := [s121,s167])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p121ok
    · exact p167ok
  · decide +kernel
def s207 : List Sig := [w81,w3,w32,w4,w5]
def c207r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p207ok : Zw true (W goal) 4 s207.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c207r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s208 : List Sig := [w82,w3,w32,w4]
def c208r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p208ok : Zw true (W goal) 3 s208.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c208r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s209 : List Sig := [w3,w32,w33,w4,w5]
def c209r := [p29,p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p209ok : Zw true (W goal) 4 s209.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c209r.map (ZR true cuts)) (known := [s68,s208])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p68ok
    · exact p208ok
  · decide +kernel
def s210 : List Sig := [w34,w3,w32,w4,w5]
def c210r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p210ok : Zw true (W goal) 4 s210.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c210r.map (ZR true cuts)) (known := [s69])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p69ok
  · decide +kernel
def s211 : List Sig := [w83,w3,w32,w4,w5]
def c211r := [p71,p2]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p211ok : Zw true (W goal) 4 s211.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c211r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s212 : List Sig := [w80,w3,w32,w4,w5]
def c212r := [p68]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p212ok : Zw true (W goal) 4 s212.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c212r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s213 : List Sig := [w3,w32,w4,w5]
def c213r := [p71,p29,p16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p213ok : Zw true (W goal) 5 s213.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c213r.map (ZR true cuts)) (known := [s70,s123,s181,s207,s209,s210,s211,s212])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p70ok
    · exact p123ok
    · exact p181ok
    · exact p207ok
    · exact p209ok
    · exact p210ok
    · exact p211ok
    · exact p212ok
  · decide +kernel
def s214 : List Sig := [w3,w24,w4,w5,w14]
def c214r := [p12,p29,p11,p16,p40,p21,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p214ok : Zw true (W goal) 6 s214.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c214r.map (ZR true cuts)) (known := [s71,s126,s182,s206,s213])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p71ok
    · exact p126ok
    · exact p182ok
    · exact p206ok
    · exact p213ok
  · decide +kernel
def s215 : List Sig := [w15,w27,w4,w5]
def c215r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p215ok : Zw true (W goal) 3 s215.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c215r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s216 : List Sig := [w0,w84,w3,w27]
def c216r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p216ok : Zw true (W goal) 3 s216.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c216r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s217 : List Sig := [w0,w3,w27,w4,w5]
def c217r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p217ok : Zw true (W goal) 4 s217.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c217r.map (ZR true cuts)) (known := [s45,s215,s216])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p45ok
    · exact p215ok
    · exact p216ok
  · decide +kernel
def s218 : List Sig := [w85,w24,w4,w5]
def c218r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p218ok : Zw true (W goal) 3 s218.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c218r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s219 : List Sig := [w19,w15,w24,w4,w5]
def c219r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p219ok : Zw true (W goal) 4 s219.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c219r.map (ZR true cuts)) (known := [s215,s218])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p215ok
    · exact p218ok
  · decide +kernel
def s220 : List Sig := [w0,w86,w3,w24]
def c220r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p220ok : Zw true (W goal) 3 s220.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c220r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s221 : List Sig := [w19,w0,w84,w3,w24]
def c221r := [p13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p221ok : Zw true (W goal) 4 s221.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c221r.map (ZR true cuts)) (known := [s216,s220])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p216ok
    · exact p220ok
  · decide +kernel
def s222 : List Sig := [w19,w0,w3,w24,w4,w5]
def c222r := [p40,p19]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p222ok : Zw true (W goal) 5 s222.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c222r.map (ZR true cuts)) (known := [s40,s47,s172,s217,s219,s221])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p40ok
    · exact p47ok
    · exact p172ok
    · exact p217ok
    · exact p219ok
    · exact p221ok
  · decide +kernel
def s223 : List Sig := [w0,w84,w87,w3]
def c223r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p223ok : Zw true (W goal) 3 s223.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c223r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s224 : List Sig := [w0,w87,w3,w4,w5]
def c224r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p224ok : Zw true (W goal) 4 s224.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c224r.map (ZR true cuts)) (known := [s223])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p223ok
  · decide +kernel
def s225 : List Sig := [w0,w88,w15]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p225ok : Zw true (W goal) 2 s225.toFinset := by
  apply QuickFloor.rejects_sound
  decide +kernel
def s226 : List Sig := [w0,w89,w15,w24]
def c226r := [p5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p226ok : Zw true (W goal) 3 s226.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c226r.map (ZR true cuts)) (known := [s225])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p225ok
  · decide +kernel
def s227 : List Sig := [w0,w90,w3,w24]
def c227r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p227ok : Zw true (W goal) 3 s227.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c227r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s228 : List Sig := [w0,w84,w3,w15,w24]
def c228r := [p27,p13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p228ok : Zw true (W goal) 4 s228.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c228r.map (ZR true cuts)) (known := [s223,s226,s227])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p223ok
    · exact p226ok
    · exact p227ok
  · decide +kernel
def s229 : List Sig := [w0,w3,w15,w24,w4,w5]
def c229r := [p12,p29,p40,p61,p38,p26,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p229ok : Zw true (W goal) 5 s229.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c229r.map (ZR true cuts)) (known := [s72,s183,s219,s224,s228])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p72ok
    · exact p183ok
    · exact p219ok
    · exact p224ok
    · exact p228ok
  · decide +kernel
def s230 : List Sig := [w91,w84,w16,w24]
def c230r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p230ok : Zw true (W goal) 3 s230.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c230r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s231 : List Sig := [w91,w16,w24,w4,w5]
def c231r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p231ok : Zw true (W goal) 4 s231.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c231r.map (ZR true cuts)) (known := [s218,s230])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p218ok
    · exact p230ok
  · decide +kernel
def s232 : List Sig := [w0,w92,w3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p232ok : Zw true (W goal) 2 s232.toFinset := by
  apply QuickFloor.rejects_sound
  decide +kernel
def s233 : List Sig := [w0,w93,w3,w24]
def c233r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p233ok : Zw true (W goal) 3 s233.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c233r.map (ZR true cuts)) (known := [s232])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p232ok
  · decide +kernel
def s234 : List Sig := [w91,w0,w84,w3,w24]
def c234r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p234ok : Zw true (W goal) 4 s234.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c234r.map (ZR true cuts)) (known := [s230,s233])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p230ok
    · exact p233ok
  · decide +kernel
def s235 : List Sig := [w91,w0,w3,w24,w4,w5]
def c235r := [p8,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p235ok : Zw true (W goal) 5 s235.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c235r.map (ZR true cuts)) (known := [s108,s129,s231,s234])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact p108ok
    · exact p129ok
    · exact p231ok
    · exact p234ok
  · decide +kernel
def s236 : List Sig := [w16,w3,w24,w4,w5]
def c236r := [p11,p6,p8,p30,p57,p43,p41,p50,p18,p26,p20]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p236ok : Zw true (W goal) 5 s236.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c236r.map (ZR true cuts)) (known := [s47,s52,s113,s127,s160])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p47ok
    · exact p52ok
    · exact p113ok
    · exact p127ok
    · exact p160ok
  · decide +kernel
def s237 : List Sig := [w0,w94,w3]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p237ok : Zw true (W goal) 2 s237.toFinset := by
  apply QuickFloor.rejects_sound
  decide +kernel
def s238 : List Sig := [w0,w95,w3,w24]
def c238r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p238ok : Zw true (W goal) 3 s238.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c238r.map (ZR true cuts)) (known := [s237])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p237ok
  · decide +kernel
def s239 : List Sig := [w0,w88,w16]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p239ok : Zw true (W goal) 2 s239.toFinset := by
  apply QuickFloor.rejects_sound
  decide +kernel
def s240 : List Sig := [w0,w89,w16,w24]
def c240r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p240ok : Zw true (W goal) 3 s240.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c240r.map (ZR true cuts)) (known := [s239])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p239ok
  · decide +kernel
def s241 : List Sig := [w0,w84,w16,w3,w24]
def c241r := [p27]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p241ok : Zw true (W goal) 4 s241.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c241r.map (ZR true cuts)) (known := [s230,s238,s240])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p230ok
    · exact p238ok
    · exact p240ok
  · decide +kernel
def s242 : List Sig := [w0,w16,w3,w24,w4,w5]
def c242r := [p12,p29,p61,p48,p38]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p242ok : Zw true (W goal) 5 s242.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c242r.map (ZR true cuts)) (known := [s47,s73,s184,s231,s241])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact p47ok
    · exact p73ok
    · exact p184ok
    · exact p231ok
    · exact p241ok
  · decide +kernel
def s243 : List Sig := [w0,w96,w3,w24]
def c243r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p243ok : Zw true (W goal) 3 s243.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c243r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s244 : List Sig := [w0,w97,w3]
def c244r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p244ok : Zw true (W goal) 3 s244.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c244r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s245 : List Sig := [w0,w97,w3,w24]
def c245r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p245ok : Zw true (W goal) 3 s245.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c245r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s246 : List Sig := [w0,w97,w98,w3]
def c246r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p246ok : Zw true (W goal) 3 s246.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c246r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s247 : List Sig := [w0,w99,w98,w3]
def c247r := [p71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p247ok : Zw true (W goal) 3 s247.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c247r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s248 : List Sig := [w0,w3,w100,w24]
def c248r := [p71]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p248ok : Zw true (W goal) 3 s248.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c248r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s249 : List Sig := [w0,w98,w3,w24]
def c249r := [p12,p13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p249ok : Zw true (W goal) 4 s249.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c249r.map (ZR true cuts)) (known := [s238,s243,s244,s245,s246,s247,s248])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p238ok
    · exact p243ok
    · exact p244ok
    · exact p245ok
    · exact p246ok
    · exact p247ok
    · exact p248ok
  · decide +kernel
def s250 : List Sig := [w0,w88,w3]
def c250r := [p5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p250ok : Zw true (W goal) 3 s250.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c250r.map (ZR true cuts)) (known := [s225,s239])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p225ok
    · exact p239ok
  · decide +kernel
def s251 : List Sig := [w0,w88,w89,w3]
def c251r : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p251ok : Zw true (W goal) 3 s251.toFinset := by
  apply QuickFloor.node (k := 2) (cuts := c251r.map (ZR true cuts)) (known := [])
  · exact ZB cert (by decide +kernel)
  · simp
  · decide +kernel
def s252 : List Sig := [w0,w89,w3,w24]
def c252r := [p12,p27,p5]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p252ok : Zw true (W goal) 4 s252.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c252r.map (ZR true cuts)) (known := [s226,s227,s238,s240,s250,s251])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p226ok
    · exact p227ok
    · exact p238ok
    · exact p240ok
    · exact p250ok
    · exact p251ok
  · decide +kernel
def s253 : List Sig := [w0,w84,w3,w24]
def c253r := [p12,p13]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p253ok : Zw true (W goal) 5 s253.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c253r.map (ZR true cuts)) (known := [s221,s228,s234,s241,s249,s252])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact p221ok
    · exact p228ok
    · exact p234ok
    · exact p241ok
    · exact p249ok
    · exact p252ok
  · decide +kernel
def s254 : List Sig := [w0,w3,w24,w4,w5]
def c254r := [p12,p29,p11,p36,p16,p40,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p254ok : Zw true (W goal) 6 s254.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c254r.map (ZR true cuts)) (known := [s51,s74,s75,s100,s114,s119,s130,s185,s186,s222,s229,s235,s236,s242,s253])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p51ok
    · exact p74ok
    · exact p75ok
    · exact p100ok
    · exact p114ok
    · exact p119ok
    · exact p130ok
    · exact p185ok
    · exact p186ok
    · exact p222ok
    · exact p229ok
    · exact p235ok
    · exact p236ok
    · exact p242ok
    · exact p253ok
  · decide +kernel
def s255 : List Sig := [w88,w3,w4,w5]
def c255r := [p51,p0,p7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p255ok : Zw true (W goal) 4 s255.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c255r.map (ZR true cuts)) (known := [s250])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p250ok
  · decide +kernel
def s256 : List Sig := [w88,w89,w3,w4,w5]
def c256r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p256ok : Zw true (W goal) 4 s256.toFinset := by
  apply QuickFloor.node (k := 3) (cuts := c256r.map (ZR true cuts)) (known := [s251])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl
    · exact p251ok
  · decide +kernel
def s257 : List Sig := [w89,w3,w24,w4,w5]
def c257r := [p12,p29,p11,p4,p6,p23,p15,p31,p18,p34,p47,p42,p7]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p257ok : Zw true (W goal) 5 s257.toFinset := by
  apply QuickFloor.node (k := 4) (cuts := c257r.map (ZR true cuts)) (known := [s252,s255,s256])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact p252ok
    · exact p255ok
    · exact p256ok
  · decide +kernel
def s258 : List Sig := [w84,w3,w24,w4,w5]
def c258r := [p12,p29,p11,p36,p16,p21,p24]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p258ok : Zw true (W goal) 6 s258.toFinset := by
  apply QuickFloor.node (k := 5) (cuts := c258r.map (ZR true cuts)) (known := [s253,s257])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl
    · exact p253ok
    · exact p257ok
  · decide +kernel
def s259 : List Sig := [w3,w24,w4,w5]
def c259r := [p11]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem p259ok : Zw true (W goal) 7 s259.toFinset := by
  apply QuickFloor.node (k := 6) (cuts := c259r.map (ZR true cuts)) (known := [s76,s85,s101,s115,s120,s134,s187,s196,s205,s214,s254,s258])
  · exact ZB cert (by decide +kernel)
  · intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact p76ok
    · exact p85ok
    · exact p101ok
    · exact p115ok
    · exact p120ok
    · exact p134ok
    · exact p187ok
    · exact p196ok
    · exact p205ok
    · exact p214ok
    · exact p254ok
    · exact p258ok
  · decide +kernel
theorem floor : ZY true axes goal 8 := ZxX edges p259ok
end A4_41546_8
open PEqualNP.Outside.L_lib_24523.Base RestrictedFloor
def rawTarget : Nat := 11739374504600685130
def target : Nat := 11739374504600685130
def axes : List Nat := [0,1,2,3,4,5]
theorem essential : ZA target axes [(0,0,1),(1,4,6),(2,1,5),(3,35,43),(4,1,17),(5,5,37)] = true := by decide +kernel
def sc : ZI := (280375465148160,8,[0,1,2,5],false)
theorem sc_ok : Zd true axes target sc := Zl (w := 8) essential A4_41546_8.edges A4_41546_8.floor (by decide +kernel)
def bank : ZP := ZR true [sc] (0,[])
theorem bank_ok : ZbY true axes target bank := by
  apply bank_valid (Z := [sc])
  · intro s hs; exact (List.mem_singleton.mp hs).symm ▸ sc_ok
  · decide
theorem signed : ZY true axes target 10 := by
  apply ZxX essential
  apply cut_at bank_ok (by decide +kernel)
  decide +kernel
end PEqualNP.Outside.L_lib_24523
open PEqualNP.Outside.L_lib_24523 PEqualNP.Outside.L_lib_24523.Base
theorem PEqualNP.Outside.L_lib_24523 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool =>
    (11739374504600685130 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro hyp
  apply Zdz (T := rawTarget) (Tp := target) (V := 12) (Lf := 10) (p0 := 3) (p1 := 19) (p2 := 51) (p3 := 59) (E := [(0,0,1),(1,4,6),(2,1,5),(3,35,43),(4,1,17),(5,5,37)]) (by decide +kernel) (by decide +kernel) essential signed (by decide) _ hyp (by decide)
  intro e he
  obtain rfl := List.mem_singleton.mp he
  intro n
  exact Zrb (T := rawTarget) (l := axes.map xN) bank_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) n 2
