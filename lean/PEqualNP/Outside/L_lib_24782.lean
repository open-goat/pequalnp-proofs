import PEqualNP.Defs
namespace PEqualNP.Outside.L_lib_24782.Base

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

end PEqualNP.Outside.L_lib_24782.Base

namespace PEqualNP.Outside.L_lib_24782
namespace SmallFloor
open PEqualNP.Outside.L_lib_24782.Base
def ops (u : Bool) : List Nat := if u then [0,1,2,3] else [0,1]

theorem op_mem {u d} (h : allowed u d) : d ∈ ops u := by
  rcases ZZ h with rfl | rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals first | (cases u <;> decide) | decide

def bits : List Bool := [false,true]

end SmallFloor
namespace RestrictedFloor
open PEqualNP.Outside.L_lib_24782.Base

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
open PEqualNP.Outside.L_lib_24782.Base SmallFloor RestrictedFloor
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
open PEqualNP.Outside.L_lib_24782.Base SmallFloor BranchFloor RestrictedFloor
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
open PEqualNP.Outside.L_lib_24782.Base SmallFloor RestrictedFloor BranchFloor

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
namespace A3_26_4
open PEqualNP.Outside.L_lib_24782.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 1880844493789993498
theorem edges : ZA goal axes [(0,0,1),(1,4,6),(2,0,4)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_26_4
namespace A3_74_4
open PEqualNP.Outside.L_lib_24782.Base SmallFloor RestrictedFloor BranchFloor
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
namespace A3_6_4
open PEqualNP.Outside.L_lib_24782.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 434041037028460038
theorem edges : ZA goal axes [(0,0,1),(1,0,2),(2,1,5)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_6_4
namespace A3_18_4
open PEqualNP.Outside.L_lib_24782.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2]
def goal : Nat := 1302123111085380114
theorem edges : ZA goal axes [(0,0,1),(1,1,3),(2,0,4)] = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem floor : ZY true axes goal 4 := by
  apply ZxX edges
  apply QuickFloor.rejects_sound
  decide +kernel
end A3_18_4
namespace A3_36_5
open PEqualNP.Outside.L_lib_24782.Base SmallFloor RestrictedFloor BranchFloor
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
namespace A4_1050_8
open PEqualNP.Outside.L_lib_24782.Base SmallFloor RestrictedFloor BranchFloor
def axes : List Nat := [0,1,2,3]
def goal : Nat := 295553235330663450
theorem edges : ZA goal axes [(0,0,1),(1,4,6),(2,0,4),(3,1,9)] = true := by decide +kernel
def c0 : ZI := (255,4,[0,1,2],false)
theorem h0 : Zd true axes goal c0 := Zl (w := 0) edges A3_26_4.edges A3_26_4.floor (by decide +kernel)
def c1 : ZI := (3855,4,[0,1,3],false)
theorem h1 : Zd true axes goal c1 := Zl (w := 0) edges A3_74_4.edges A3_74_4.floor (by decide +kernel)
def c2 : ZI := (13107,4,[0,2,3],false)
theorem h2 : Zd true axes goal c2 := Zl (w := 0) edges A3_6_4.edges A3_6_4.floor (by decide +kernel)
def c3 : ZI := (52428,4,[0,2,3],false)
theorem h3 : Zd true axes goal c3 := Zl (w := 2) edges A3_18_4.edges A3_18_4.floor (by decide +kernel)
def c4 : ZI := (21845,5,[1,2,3],false)
theorem h4 : Zd true axes goal c4 := Zl (w := 0) edges A3_36_5.edges A3_36_5.floor (by decide +kernel)
def cuts : List ZI := [c0,c1,c2,c3,c4]
theorem cert : ∀ c ∈ cuts, Zd true axes goal c := by
  intro c hc
  simp only [cuts,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  all_goals first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4
open CertificatePack
def dictionary : Array Sig := #[W 66992066674950382,W 17294086455919964160,W 17651002172490708212,W 17361641481138401520,W 18374966859414961920,W 1075813776603614958,W 17216961135462248174,W 1080880403494997760,W 17601461820663854148,W 4919131752989213764,W 67555025218437360,W 18442521884633399280,W 4968672104816067828,W 16208139425533583598,W 17213020425657839328,W 18085043209519168250,W 18438018216285503456,W 17149969068787297792,W 16204198715729174752,W 18378907569219370766,W 3940709804408846,W 1012762419733073422,W 16927600444109941482,W 289360691352306692,W 18370463191067066096,W 18014673391583296000,W 70369817935872250,W 1229501458975559952,W 17153909778591706638,W 355226840940283118,W 430663285767538170,W 18445336677350834170,W 17215835218375274218,W 360293467831665920,W 12297829382473034410,W 2233819500556328704,W 6126114870225294596,W 12320347724212513530,W 17365582190942810366,W 18062524867779689130,W 307375364743889988,W 868082074056920076,W 14468034567615334600,W 18226345803934399728,W 14699973487531969536,W 57421771435671756,W 14757395258967641292,W 17204013088962047680,W 18429010879589711808,W 4539697694678990592,W 13889313184910721216,W 18378344610675883788,W 17365019232399323388,W 18394107449893519172,W 18422818335611355050,W 18443647801720373236,W 12658122850304700330,W 68680942305411316,W 12731870419501494448,W 18154287110368066544,W 13474975696904305408,W 18424507211241815984,W 13522827173100698538,W 1082006320581971716,W 18441958926089912302,W 12659248767391674286,W 13524516048731159472,W 4679311413463761136,W 4918005835902239808,W 17339123139398922400,W 1083695196212432650,W 5711777382218878788,W 17646498504142812388,W 1106213537951911770,W 13527330841448594362,W 22518341739479120,W 18369900232523579118,W 18432388630850633676,W 18229723555195321596,W 18388477864458649392,W 3472328296227680304,W 3684563667122271010,W 70932776479359228,W 1084258154755919628,W 12948046500200494000,W 17577817561837401072,W 13902824189954408688,W 3674993371882992384,W 14754017507706719424,W 3688504376926679856,W 6076574518398440532,W 12587190073825341102,W 3906369333256140342,W 18302908165848628736,W 18374403900871474942,W 71495735022846206,W 3617008641903833650,W 17197820544983690922,W 18373277983784500986,W 3673304496252531450,W 18070969245931993800,W 361419384918639876,W 12316969972951591662,W 18086169126606142206,W 18028747355170470450,W 18157101903085501434,W 14482108531202509050,W 6147507294877799760,W 18360329937284300492,W 345656545701004492,W 14756269341880667336,W 3689067335470166834,W 18397485201154441040,W 14717988160923552832,W 3679497040230888208,W 15875430926332779600,W 5787213827046133840,W 12649678472152395660,W 5826620925090222300,W 8309268101867795280,W 12655308057587265440,W 18440833009002938346,W 4551519824092217130,W 18206079296368868520,W 23644258826453076,W 18423944252698329006,W 17555862178641408930,W 13455272147882261178,W 18427322003959250874,W 14954993707731570570,W 6144129543616877892,W 3703704257600828262,W 14738254668489084040,W 17362767398225375476,W 17343626807746818224,W 19140590478557252,W 886096747448503372,W 18225219886847425772,W 17721934948970067440,W 14177547959176053952,W 3544386989794013488,W 15402545749803718080,W 6124988953138320640,W 12176793295623334140,W 6704836252929907980,W 8444378152304670000,W 12317532931495078640,W 18152598234737605610,W 16861734294521965056,W 65866149587976426,W 1513232564892996864,W 6143003626529903936,W 17564306556793713600,W 588291677943892010,W 5854768852264571200,W 4553208699722678064,W 18398611118241414996,W 6057433927919883280,W 18355263310392917690,W 18172301783759649840,W 12321473641299487486,W 48977393283367086,W 52355144544288954,W 6129492621486216464,W 1011636502646099466,W 6075448601311466576,W 17723060866057041396,W 724527645467740686,W 5788339744133107796,W 12727366751153598624,W 795460421947099914,W 4634274729984802896,W 5859272520612467024,W 14767528512750406896,W 14450019894223751304,W 3612504973555937826,W 6072070850050544708,W 18216212550151634124,W 12605204747216924398,W 922126094231669964,W 3691882128187601724,W 18445899635894321148,W 3377751260921868]
def recipes : List (Nat × List (Nat × Nat × Nat)) := [(2,[(2,1,2)]),(3,[(2,0,1),(3,1,2)]),(2,[]),(3,[(2,0,1)]),(4,[]),(4,[(2,0,1)]),(3,[(3,1,2)]),(2,[(2,0,2),(2,1,2)]),(2,[(2,0,2)]),(3,[]),(4,[(1,0,2)]),(2,[(1,1,2)]),(3,[(1,1,2)]),(1,[(1,0,1)]),(1,[(3,0,1)]),(3,[(1,0,1),(1,1,2)]),(4,[(1,1,2),(0,3,0)]),(3,[(1,0,1)]),(4,[(3,0,1)]),(4,[(0,0,1)]),(0,[(0,1,2),(1,3,0)]),(4,[(1,0,1)]),(4,[(0,0,1),(1,3,2)]),(4,[(2,1,2)]),(1,[(1,0,1),(0,3,2)]),(4,[(0,1,2)]),(4,[(1,1,2)]),(4,[(3,1,2)]),(0,[(1,0,1)]),(4,[(0,0,1),(3,3,2)]),(4,[(0,1,2),(3,3,0)]),(4,[(3,0,2),(1,3,1)]),(4,[(1,0,1),(0,3,2)]),(4,[(0,0,2)]),(4,[(2,0,2)]),(4,[(3,0,2)]),(4,[(1,0,1),(2,3,2)]),(4,[(2,0,2),(1,3,1)]),(0,[(3,0,1)]),(4,[(1,1,2),(2,3,0)]),(1,[]),(1,[(0,1,2)]),(0,[(0,1,2)]),(0,[]),(4,[(0,1,2),(1,3,0)]),(0,[(3,0,1),(3,3,2)]),(1,[(3,1,2),(1,3,0)]),(2,[(1,0,2),(1,1,2)]),(2,[(1,0,2)]),(4,[(2,0,2),(3,3,1)]),(4,[(3,0,2),(3,3,1)]),(0,[(3,1,2)]),(1,[(3,1,2)]),(4,[(2,1,2),(3,1,2)])]
def bankList : Array ZP := (recipes.map (ZR true cuts)).toArray
set_option maxRecDepth 40000 in
theorem banks_sound : ∀ c ∈ bankList, ZbY true axes goal c := by
  intro c hc
  apply ZB (C := recipes) cert (by decide +kernel) c
  exact List.mem_toArray.mp hc
def b2_0 : List Job := [([0,1,2],[],[]),([5,2,4],[],[]),([0,3,8],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_0 : Sound true goal 2 (b2_0.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_1 : List Job := [([14,15,16],[],[]),([17,15,16],[],[]),([14,25,15],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_1 : Sound true goal 2 (b2_1.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_2 : List Job := [([26,14,15],[],[]),([30,6,3],[],[]),([58,59,54],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_2 : Sound true goal 2 (b2_2.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_3 : List Job := [([66,59,54],[],[]),([66,69,54],[],[]),([70,66,54],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_3 : Sound true goal 2 (b2_3.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_4 : List Job := [([73,9,4],[],[]),([120,74,4],[],[]),([146,32,3],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_4 : Sound true goal 2 (b2_4.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_5 : List Job := [([147,11],[],[]),([22,147,11],[],[]),([62,22,11],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_5 : Sound true goal 2 (b2_5.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_6 : List Job := [([34,147,11],[],[]),([62,147,11],[],[]),([152,147,11],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_6 : Sound true goal 2 (b2_6.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def b2_7 : List Job := [([153,152,11],[],[]),([154,34,11],[],[]),([130,91,11],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb2_7 : Sound true goal 2 (b2_7.map (signals dictionary)) := by
  apply seeds
  decide +kernel
def L2 : List (List Sig) := (b2_0.map (signals dictionary)) ++ ((b2_1.map (signals dictionary)) ++ ((b2_2.map (signals dictionary)) ++ ((b2_3.map (signals dictionary)) ++ ((b2_4.map (signals dictionary)) ++ ((b2_5.map (signals dictionary)) ++ ((b2_6.map (signals dictionary)) ++ (b2_7.map (signals dictionary))))))))
theorem hL2 : Sound true goal 2 L2 := join hb2_0 (join hb2_1 (join hb2_2 (join hb2_3 (join hb2_4 (join hb2_5 (join hb2_6 (hb2_7)))))))
def b3_0 : List Job := [([0,3,2,4],[],[0]),([6,1,2,4],[0],[0,1]),([7,6,2,4],[1],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_0 : Sound true goal 3 (b3_0.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_1 : List Job := [([0,9,1,3],[6],[0,2]),([0,10,9,3],[7],[]),([6,3,8,4],[],[2])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_1 : Sound true goal 3 (b3_1.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_2 : List Job := [([5,9,3,4],[],[1]),([12,6,3,4],[],[]),([9,13,3,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_2 : Sound true goal 3 (b3_2.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_3 : List Job := [([6,15,16],[13,14,15],[3]),([6,15,4,16],[15,16],[4]),([18,17,15,4],[16],[4])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_3 : Sound true goal 3 (b3_3.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_4 : List Job := [([6,15,4,19],[],[]),([20,6,15,4],[16],[]),([21,22,15,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_4 : Sound true goal 3 (b3_4.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_5 : List Job := [([0,21,15,4],[],[]),([22,6,4,11],[20],[]),([6,15,24,4],[15,16],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_5 : Sound true goal 3 (b3_5.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_6 : List Job := [([10,17,6,15],[20,15],[]),([0,10,6,15],[7],[]),([14,15,4],[15],[3,5,6])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_6 : Sound true goal 3 (b3_6.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_7 : List Job := [([14,15,4,11],[],[]),([14,6,15,4],[15,22],[]),([27,15,4,11],[16],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_7 : Sound true goal 3 (b3_7.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_8 : List Job := [([6,25,15,11],[13],[5]),([26,6,15,11],[],[6]),([14,3,15,4],[24],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_8 : Sound true goal 3 (b3_8.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_9 : List Job := [([28,6,15,4],[],[]),([29,3,15,4],[],[]),([6,3,25,31],[20],[7])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_9 : Sound true goal 3 (b3_9.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_10 : List Job := [([32,3,15,4],[20],[]),([26,33,6,3],[],[7]),([34,14,3,16],[],[3])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_10 : Sound true goal 3 (b3_10.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_11 : List Job := [([34,17,3,16],[],[4]),([36,6,3,4],[],[]),([0,10,21,34],[7],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_11 : Sound true goal 3 (b3_11.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_12 : List Job := [([21,37,6,4],[],[]),([37,17,6,3],[24],[]),([0,6,3,39],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_12 : Sound true goal 3 (b3_12.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_13 : List Job := [([0,37,6,3],[],[]),([40,5,3,4],[],[1]),([6,15,43,4],[16],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_13 : Sound true goal 3 (b3_13.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_14 : List Job := [([0,10,46,15],[7],[]),([46,14,15,4],[15,22],[]),([34,47,3,48],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_14 : Sound true goal 3 (b3_14.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_15 : List Job := [([0,10,41,34],[7],[]),([0,46,3,39],[],[]),([3,2,53,54],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_15 : Sound true goal 3 (b3_15.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_16 : List Job := [([7,34,2,53],[1],[]),([7,9,2,54],[1],[]),([9,3,54,55],[39],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_16 : Sound true goal 3 (b3_16.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_17 : List Job := [([9,2,39,4],[],[]),([9,56,2,4],[],[]),([58,60,3,54],[39],[8])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_17 : Sound true goal 3 (b3_17.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_18 : List Job := [([34,58,59,4],[],[8]),([9,3,54,61],[47,39],[]),([7,9,58,54],[45,47],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_18 : Sound true goal 3 (b3_18.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_19 : List Job := [([9,56,58,4],[45],[]),([62,3,53,54],[],[]),([63,9,3,54],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_19 : Sound true goal 3 (b3_19.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_20 : List Job := [([9,56,3,53],[],[]),([9,65,3,4],[],[]),([9,62,3,11],[46],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_20 : Sound true goal 3 (b3_20.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_21 : List Job := [([9,59,54],[28,38,47],[9]),([9,3,59,54],[47,39],[8]),([34,66,59,4],[],[9])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_21 : Sound true goal 3 (b3_21.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_22 : List Job := [([68,3,54,11],[39],[]),([66,3,54],[47],[9,10,11]),([66,3,54,11],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_22 : Sound true goal 3 (b3_22.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_23 : List Job := [([9,66,3,54],[47,31],[]),([9,69,54,11],[38],[10]),([70,9,54,11],[],[11])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_23 : Sound true goal 3 (b3_23.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_24 : List Job := [([66,3,4,54],[45],[]),([9,71,3,54],[],[]),([3,72,4,54],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_24 : Sound true goal 3 (b3_24.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_25 : List Job := [([9,69,4,31],[46],[12]),([74,3,4,54],[46],[]),([75,70,9,4],[],[12])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_25 : Sound true goal 3 (b3_25.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_26 : List Job := [([3,8,76,4],[],[2]),([7,46,2,54],[1],[]),([7,34,2,77],[1],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_26 : Sound true goal 3 (b3_26.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_27 : List Job := [([46,2,39,4],[],[]),([9,3,79,54],[39],[]),([66,46,3,54],[47,31],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_27 : Sound true goal 3 (b3_27.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_28 : List Job := [([34,84,85,4],[],[]),([88,15,54,11],[16],[]),([89,15,54,11],[39],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_28 : Sound true goal 3 (b3_28.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_29 : List Job := [([92,34,3,4],[],[]),([34,42,3,93],[20],[]),([26,102,46,3],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_29 : Sound true goal 3 (b3_29.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_30 : List Job := [([62,46,15,11],[47],[]),([34,106,46,11],[],[]),([32,15,4,11],[16],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_30 : Sound true goal 3 (b3_30.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_31 : List Job := [([34,15,108,11],[13],[]),([26,107,46,3],[],[]),([26,34,88,3],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_31 : Sound true goal 3 (b3_31.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_32 : List Job := [([34,110,3,25],[20],[]),([30,34,46,3],[],[7]),([70,107,46,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_32 : Sound true goal 3 (b3_32.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_33 : List Job := [([26,34,110,3],[],[]),([70,111,34,4],[],[]),([62,46,3,112],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_33 : Sound true goal 3 (b3_33.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_34 : List Job := [([74,3,4,112],[],[]),([116,62,46,11],[46],[]),([89,34,120,4],[],[13])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_34 : Sound true goal 3 (b3_34.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_35 : List Job := [([116,74,4,11],[],[13]),([46,22,54,11],[15],[]),([122,34,46,11],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_35 : Sound true goal 3 (b3_35.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_36 : List Job := [([70,90,46,4],[],[]),([131,34,3,4],[],[]),([81,34,134,4],[45],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_36 : Sound true goal 3 (b3_36.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_37 : List Job := [([74,3,54,11],[39],[]),([136,34,54,11],[38],[]),([70,89,34,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_37 : Sound true goal 3 (b3_37.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_38 : List Job := [([111,34,69,4],[46],[]),([73,34,46,4],[],[12]),([46,22,138,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_38 : Sound true goal 3 (b3_38.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_39 : List Job := [([32,3,138,4],[],[]),([142,46,22,11],[20],[]),([34,146,88,3],[],[14])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_39 : Sound true goal 3 (b3_39.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_40 : List Job := [([142,32,3,11],[],[14]),([3,147,4],[20,46],[15]),([22,3,147,4],[],[16])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_40 : Sound true goal 3 (b3_40.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_41 : List Job := [([22,85,4],[],[]),([87,22,11],[20,41],[15,16]),([46,22,121,11],[47,15],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_41 : Sound true goal 3 (b3_41.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_42 : List Job := [([150,46,22,11],[20],[]),([89,22,4,11],[20],[]),([62,22,3,4],[20],[17])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_42 : Sound true goal 3 (b3_42.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_43 : List Job := [([34,3,147,4],[],[18]),([34,22,85,4],[],[]),([87,34,22,11],[20],[17,18])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_43 : Sound true goal 3 (b3_43.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_44 : List Job := [([62,3,48],[],[]),([34,62,3,48],[],[]),([34,85,48],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_44 : Sound true goal 3 (b3_44.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_45 : List Job := [([62,3,147,4],[],[19]),([62,50,11],[51,46],[15,19]),([34,62,50,11],[46],[17,18])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_45 : Sound true goal 3 (b3_45.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_46 : List Job := [([3,152,147,4],[20,46],[20]),([153,3,152,4],[20],[21]),([154,34,3,4],[20],[22])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_46 : Sound true goal 3 (b3_46.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_47 : List Job := [([34,152,11],[51,0],[15,18,20,21,22]),([157,34,3,4],[],[]),([90,102,3,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_47 : Sound true goal 3 (b3_47.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_48 : List Job := [([34,3,158,4],[],[]),([130,91,3,4],[],[23]),([34,91,77,11],[],[22,23])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_48 : Sound true goal 3 (b3_48.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_49 : List Job := [([41,130,34,11],[],[22,23]),([162,34,44,3],[],[]),([127,97,3,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_49 : Sound true goal 3 (b3_49.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_50 : List Job := [([164,80,34,4],[],[]),([62,46,105,11],[47,15],[]),([171,62,46,11],[46],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_50 : Sound true goal 3 (b3_50.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_51 : List Job := [([62,88,3,11],[42],[]),([40,3,76,4],[],[]),([0,3,39,76],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_51 : Sound true goal 3 (b3_51.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_52 : List Job := [([40,2,39,4],[],[]),([107,32,3,4],[],[]),([107,74,3,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_52 : Sound true goal 3 (b3_52.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def b3_53 : List Job := [([180,34,3,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb3_53 : Sound true goal 3 (b3_53.map (signals dictionary)) := by
  exact block (prev := L2.toArray) banks_sound (by simpa using hL2) (by decide +kernel)
def L3 : List (List Sig) := (b3_0.map (signals dictionary)) ++ ((b3_1.map (signals dictionary)) ++ ((b3_2.map (signals dictionary)) ++ ((b3_3.map (signals dictionary)) ++ ((b3_4.map (signals dictionary)) ++ ((b3_5.map (signals dictionary)) ++ ((b3_6.map (signals dictionary)) ++ ((b3_7.map (signals dictionary)) ++ ((b3_8.map (signals dictionary)) ++ ((b3_9.map (signals dictionary)) ++ ((b3_10.map (signals dictionary)) ++ ((b3_11.map (signals dictionary)) ++ ((b3_12.map (signals dictionary)) ++ ((b3_13.map (signals dictionary)) ++ ((b3_14.map (signals dictionary)) ++ ((b3_15.map (signals dictionary)) ++ ((b3_16.map (signals dictionary)) ++ ((b3_17.map (signals dictionary)) ++ ((b3_18.map (signals dictionary)) ++ ((b3_19.map (signals dictionary)) ++ ((b3_20.map (signals dictionary)) ++ ((b3_21.map (signals dictionary)) ++ ((b3_22.map (signals dictionary)) ++ ((b3_23.map (signals dictionary)) ++ ((b3_24.map (signals dictionary)) ++ ((b3_25.map (signals dictionary)) ++ ((b3_26.map (signals dictionary)) ++ ((b3_27.map (signals dictionary)) ++ ((b3_28.map (signals dictionary)) ++ ((b3_29.map (signals dictionary)) ++ ((b3_30.map (signals dictionary)) ++ ((b3_31.map (signals dictionary)) ++ ((b3_32.map (signals dictionary)) ++ ((b3_33.map (signals dictionary)) ++ ((b3_34.map (signals dictionary)) ++ ((b3_35.map (signals dictionary)) ++ ((b3_36.map (signals dictionary)) ++ ((b3_37.map (signals dictionary)) ++ ((b3_38.map (signals dictionary)) ++ ((b3_39.map (signals dictionary)) ++ ((b3_40.map (signals dictionary)) ++ ((b3_41.map (signals dictionary)) ++ ((b3_42.map (signals dictionary)) ++ ((b3_43.map (signals dictionary)) ++ ((b3_44.map (signals dictionary)) ++ ((b3_45.map (signals dictionary)) ++ ((b3_46.map (signals dictionary)) ++ ((b3_47.map (signals dictionary)) ++ ((b3_48.map (signals dictionary)) ++ ((b3_49.map (signals dictionary)) ++ ((b3_50.map (signals dictionary)) ++ ((b3_51.map (signals dictionary)) ++ ((b3_52.map (signals dictionary)) ++ (b3_53.map (signals dictionary))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem hL3 : Sound true goal 3 L3 := join hb3_0 (join hb3_1 (join hb3_2 (join hb3_3 (join hb3_4 (join hb3_5 (join hb3_6 (join hb3_7 (join hb3_8 (join hb3_9 (join hb3_10 (join hb3_11 (join hb3_12 (join hb3_13 (join hb3_14 (join hb3_15 (join hb3_16 (join hb3_17 (join hb3_18 (join hb3_19 (join hb3_20 (join hb3_21 (join hb3_22 (join hb3_23 (join hb3_24 (join hb3_25 (join hb3_26 (join hb3_27 (join hb3_28 (join hb3_29 (join hb3_30 (join hb3_31 (join hb3_32 (join hb3_33 (join hb3_34 (join hb3_35 (join hb3_36 (join hb3_37 (join hb3_38 (join hb3_39 (join hb3_40 (join hb3_41 (join hb3_42 (join hb3_43 (join hb3_44 (join hb3_45 (join hb3_46 (join hb3_47 (join hb3_48 (join hb3_49 (join hb3_50 (join hb3_51 (join hb3_52 (hb3_53)))))))))))))))))))))))))))))))))))))))))))))))))))))
def b4_0 : List Job := [([6,3,2,4],[2,3,4,5],[0,1,2]),([0,9,3,4],[8,9,4,10],[0,3,4]),([9,6,1,3,4],[2,9],[1,3,5,6])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_0 : Sound true goal 4 (b4_0.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_1 : List Job := [([9,6,3,4,11],[11,12],[]),([10,9,6,3,4],[2,0],[4,7]),([7,9,6,3,4],[9,6],[2,8])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_1 : Sound true goal 4 (b4_1.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_2 : List Job := [([18,6,15,4],[13,14,17,5,18],[9,10,11]),([21,6,15,4],[13,17,4,19],[12,13,14,15]),([21,6,3,15,4],[13,4,5],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_2 : Sound true goal 4 (b4_2.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_3 : List Job := [([22,6,3,4],[20,13,14,4,5],[16]),([22,6,3,15,4],[13,14,4,19],[14]),([23,6,3,15,4],[14,21],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_3 : Sound true goal 4 (b4_3.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_4 : List Job := [([17,6,3,15,4],[20,13,17],[11,17,18]),([0,6,3,15,4],[13,8],[13,15,19]),([6,15,4,11],[13,11,15,4,23],[13,16,20,21,22,23,24,25])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_4 : Sound true goal 4 (b4_4.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_5 : List Job := [([6,3,15,4,11],[13,17],[26]),([10,6,15,4],[13,0,25,26],[18,19,27]),([7,6,3,15,4],[26],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_5 : Sound true goal 4 (b4_5.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_6 : List Job := [([6,3,25,15,4],[13,4,23],[24,28,29]),([6,3,15,4,31],[17,27],[29,30]),([26,6,3,15,4],[4,23],[25,31])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_6 : Sound true goal 4 (b4_6.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_7 : List Job := [([33,6,3,15,4],[26],[31]),([34,6,3,16],[13,12,22],[9,32]),([34,6,3,4,16],[12,16],[10,33])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_7 : Sound true goal 4 (b4_7.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_8 : List Job := [([35,34,6,3],[28,13,6,29],[]),([34,18,17,3,4],[20,24,16],[11,33]),([34,18,6,4,11],[28,9,12],[16])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_8 : Sound true goal 4 (b4_8.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_9 : List Job := [([23,21,6,3,4],[13,17,3,4],[]),([34,6,3,4,19],[4],[12,34]),([20,34,6,3,4],[16],[13])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_9 : Sound true goal 4 (b4_9.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_10 : List Job := [([0,21,34,3,4],[13,8,30],[15,35]),([21,34,6,4,11],[11,9,12,31],[]),([10,21,34,6,4],[13,0],[35,36])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_10 : Sound true goal 4 (b4_10.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_11 : List Job := [([34,6,3,24,4],[12,32,16],[17]),([10,34,17,6,3],[24,12],[18,37]),([34,6,3,38,4],[36,37],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_11 : Sound true goal 4 (b4_11.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_12 : List Job := [([0,34,6,1,3],[9,6],[3,38]),([0,10,34,6,3],[36],[4,19,35,39]),([6,3,39,4],[28,38,13,2,4],[38])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_12 : Sound true goal 4 (b4_12.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_13 : List Job := [([5,34,3,4],[28,13,30],[40]),([5,34,6,3,4],[2,4],[6]),([34,14,3,4],[24,12,16],[20,26,32])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_13 : Sound true goal 4 (b4_13.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_14 : List Job := [([34,14,3,4,11],[24,39],[21]),([34,14,6,3,4],[12,22],[22]),([27,34,3,4,11],[16],[23])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_14 : Sound true goal 4 (b4_14.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_15 : List Job := [([37,6,3,4],[13,2,4],[36,37,39]),([34,28,6,3,4],[2,4],[27]),([34,13,6,3,4],[29],[8])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_15 : Sound true goal 4 (b4_15.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_16 : List Job := [([41,6,3,15,4],[40,5],[]),([42,6,3,15,4],[],[]),([44,6,3,15,4],[20,41,13],[41])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_16 : Sound true goal 4 (b4_16.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_17 : List Job := [([45,6,3,15,4],[],[]),([0,46,3,15,4],[40,8,4],[42]),([46,6,15,4,11],[40,11,15],[43])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_17 : Sound true goal 4 (b4_17.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_18 : List Job := [([10,46,6,15,4],[40,0],[42]),([34,6,3,48],[42,13,2,22],[44]),([34,6,3,4,48],[42,16],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_18 : Sound true goal 4 (b4_18.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_19 : List Job := [([49,34,6,3],[28,13,2,29],[]),([34,50,6,4,11],[42,28],[16]),([34,6,3,4,51],[],[34])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_19 : Sound true goal 4 (b4_19.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_20 : List Job := [([0,41,34,3,4],[8,30],[45]),([41,34,6,4,11],[11,12,31],[]),([10,41,34,6,4],[0],[45])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_20 : Sound true goal 4 (b4_20.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_21 : List Job := [([34,6,3,43,4],[16],[41]),([34,6,3,52,4],[37],[]),([45,21,34,3,4],[13,30],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_21 : Sound true goal 4 (b4_21.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_22 : List Job := [([34,46,3,4,19],[],[]),([20,34,46,3,4],[4,16],[]),([21,34,46,4,11],[9,12,31],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_22 : Sound true goal 4 (b4_22.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_23 : List Job := [([10,21,34,46,4],[13],[]),([34,46,3,38,4],[36],[]),([0,34,46,1,3],[9,6],[3,46])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_23 : Sound true goal 4 (b4_23.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_24 : List Job := [([0,10,34,46,3],[36],[4,42,45]),([46,6,3,39,4],[43,2],[46]),([5,34,46,3,4],[4,30],[6])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_24 : Sound true goal 4 (b4_24.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_25 : List Job := [([34,46,14,3,4],[12,4,22,16],[43]),([37,46,6,3,4],[40,2],[]),([34,46,28,3,4],[4],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_25 : Sound true goal 4 (b4_25.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_26 : List Job := [([34,46,13,3,4],[4,29],[8]),([34,3,2,4,53],[38,3,44],[47,48]),([9,3,2,4,54],[38,3],[47,49,50])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_26 : Sound true goal 4 (b4_26.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_27 : List Job := [([9,34,1,2,4],[2,0],[1,51]),([7,9,34,2,4],[37],[2,48,49,52]),([9,34,3,4,55],[39],[50])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_27 : Sound true goal 4 (b4_27.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_28 : List Job := [([57,9,34,3,4],[36,37],[]),([34,58,60,3,4],[45,46,39],[53,54]),([9,58,3,4,54],[38,46,48],[53,55,56])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_28 : Sound true goal 4 (b4_28.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_29 : List Job := [([9,34,3,4,61],[11,39,49],[55]),([7,9,34,58,4],[45,11],[56,57]),([9,3,53,54],[38,48,4,35],[47,50,58,59])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_29 : Sound true goal 4 (b4_29.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_30 : List Job := [([9,3,4,53,54],[38,4,10],[]),([9,3,4,53,64],[38,48,8,4],[]),([9,34,3,53,11],[2,11,12,22],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_30 : Sound true goal 4 (b4_30.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_31 : List Job := [([7,9,34,3,53],[38,6],[48,60]),([63,9,34,3,4],[4],[59,61]),([9,62,3,4],[28,38,46,4,10],[62])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_31 : Sound true goal 4 (b4_31.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_32 : List Job := [([9,60,3,54],[28,38,48,33,10],[53,63,64]),([9,34,59,4],[38,11,31],[63,65]),([9,34,3,59,4],[11,39],[54,64])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_32 : Sound true goal 4 (b4_32.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_33 : List Job := [([67,9,34,4],[38,14,0,50],[]),([9,34,60,3,11],[14,2,11],[62]),([9,3,4,54,64],[28,34],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_33 : Sound true goal 4 (b4_33.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_34 : List Job := [([9,62,3,4,54],[28,38,4,35],[58]),([9,3,54,11],[38,47,12,4,27],[50,62,66,67,68,69,70,71]),([9,3,4,54,11],[38,48],[72])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_34 : Sound true goal 4 (b4_34.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_35 : List Job := [([10,9,3,4,54],[26],[]),([7,9,3,54],[38,6,25,26],[49,56,73]),([9,69,3,4,54],[38,4,27],[70,74,75])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_35 : Sound true goal 4 (b4_35.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_36 : List Job := [([9,3,4,54,31],[48,23],[75,76]),([75,9,3,4,54],[26],[77]),([70,9,3,4,54],[4,27],[71,77])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_36 : Sound true goal 4 (b4_36.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_37 : List Job := [([34,3,8,4],[38,14,44],[78]),([9,34,3,8,4],[9,4],[5]),([9,3,39,4],[28,38,14,9,4],[51])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_37 : Sound true goal 4 (b4_37.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_38 : List Job := [([68,34,3,4,11],[39],[66]),([34,66,3,4],[45,11,39],[65,67,72]),([34,66,3,4,11],[45,16],[68])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_38 : Sound true goal 4 (b4_38.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_39 : List Job := [([9,34,66,3,4],[11,31],[69]),([9,12,34,3,4],[50],[7]),([9,71,34,3,4],[9,4],[73])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_39 : Sound true goal 4 (b4_39.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_40 : List Job := [([9,56,3,4],[38,9,4],[52,57,60]),([46,3,2,4,54],[43,3,4],[79]),([34,3,2,4,77],[3,44],[80])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_40 : Sound true goal 4 (b4_40.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_41 : List Job := [([34,46,1,2,4],[2,0],[1,81]),([7,34,46,2,4],[37],[2,79,80]),([34,46,3,4,55],[4,39],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_41 : Sound true goal 4 (b4_41.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_42 : List Job := [([57,34,46,3,4],[37],[]),([34,3,78,4,53],[38,44],[]),([34,46,3,53,11],[2,11,22],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_42 : Sound true goal 4 (b4_42.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_43 : List Job := [([7,34,46,3,53],[38],[]),([63,34,46,3,4],[],[]),([9,3,78,4,54],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_43 : Sound true goal 4 (b4_43.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_44 : List Job := [([80,9,3,4,54],[38,51],[82]),([9,3,4,54,77],[43,10],[]),([81,9,3,4,54],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_44 : Sound true goal 4 (b4_44.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_45 : List Job := [([9,46,3,54,11],[43,47,12],[83]),([7,9,46,3,54],[43,6],[79]),([82,9,34,3,4],[36],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_45 : Sound true goal 4 (b4_45.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_46 : List Job := [([9,34,3,4,79],[39],[82]),([9,34,3,77,11],[11,12,22],[]),([7,9,34,3,77],[6],[80])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_46 : Sound true goal 4 (b4_46.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_47 : List Job := [([83,9,34,3,4],[],[61]),([9,34,85,4],[38,52,11,31],[84]),([9,34,3,85,4],[52,39],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_47 : Sound true goal 4 (b4_47.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_48 : List Job := [([9,34,86,4],[38,14,0,50],[]),([87,9,34,3,11],[14,52],[62]),([34,46,3,8,4],[4,44],[5])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_48 : Sound true goal 4 (b4_48.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_49 : List Job := [([9,46,3,39,4],[43,40,9],[81]),([34,66,46,3,4],[11,4,39,31],[83]),([12,34,46,3,4],[4,50],[7])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_49 : Sound true goal 4 (b4_49.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_50 : List Job := [([71,34,46,3,4],[4],[]),([9,56,46,3,4],[43,9],[]),([46,15,54,11],[43,40,47,15,4,26],[85,86])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_50 : Sound true goal 4 (b4_50.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_51 : List Job := [([46,15,4,54,11],[43,4],[]),([46,3,15,54,11],[43,40,4],[]),([10,46,15,4,54],[43,26],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_51 : Sound true goal 4 (b4_51.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_52 : List Job := [([7,46,3,15,54],[43,26],[]),([46,69,15,4,54],[4],[]),([70,46,15,4,54],[4],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_52 : Sound true goal 4 (b4_52.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_53 : List Job := [([46,3,25,15,54],[4],[]),([26,46,3,15,54],[4],[]),([90,46,3,15,4],[4],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_53 : Sound true goal 4 (b4_53.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_54 : List Job := [([91,46,3,15,4],[4],[]),([34,42,3,94,4],[13],[87,88]),([34,46,3,15,93],[9,17],[88])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_54 : Sound true goal 4 (b4_54.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_55 : List Job := [([95,34,46,3,15],[17],[]),([23,96,34,3,4],[],[87]),([46,97,3,15,4],[43,4],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_55 : Sound true goal 4 (b4_55.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_56 : List Job := [([34,46,15,43,4],[4],[41]),([34,46,3,98,4],[32,16],[]),([99,34,46,3,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_56 : Sound true goal 4 (b4_56.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_57 : List Job := [([26,34,44,46,3],[],[]),([34,46,15,77,11],[11,15],[]),([34,46,3,100,4],[40,44],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_57 : Sound true goal 4 (b4_57.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_58 : List Job := [([101,34,46,3,4],[17],[]),([102,46,3,15,4],[40,2,4],[89]),([34,46,3,103,4],[36],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_58 : Sound true goal 4 (b4_58.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_59 : List Job := [([34,46,3,104,4],[30],[]),([45,26,34,46,3],[36],[89]),([62,46,3,15,4],[43,48,9],[90])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_59 : Sound true goal 4 (b4_59.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_60 : List Job := [([34,46,85,15,4],[11,9,17,4],[]),([34,46,3,105,4],[17,39],[]),([34,106,46,3,4],[4,50],[91])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_60 : Sound true goal 4 (b4_60.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_61 : List Job := [([87,34,46,15,11],[11,15],[90,91]),([107,46,15,4,11],[40],[23]),([34,88,15,4,11],[16],[85,92])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_61 : Sound true goal 4 (b4_61.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_62 : List Job := [([89,34,15,4,11],[39],[23,86]),([34,46,25,15,11],[40],[24,93]),([26,34,46,15,11],[40],[25])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_62 : Sound true goal 4 (b4_62.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_63 : List Job := [([107,46,3,15,4],[17,4],[94]),([34,88,3,15,4],[42,16],[30,95]),([89,34,3,15,4],[17],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_63 : Sound true goal 4 (b4_63.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_64 : List Job := [([26,34,46,3,11],[4],[94,95]),([56,46,3,15,4],[4],[]),([26,7,34,46,3],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_64 : Sound true goal 4 (b4_64.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_65 : List Job := [([34,3,15,108,4],[13],[93]),([109,34,3,15,4],[13],[]),([34,46,3,25,31],[],[29,96,97])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_65 : Sound true goal 4 (b4_65.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_66 : List Job := [([107,46,3,4,31],[4],[94,98]),([34,110,3,4,31],[39],[99]),([111,34,3,4,31],[16],[100])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_66 : Sound true goal 4 (b4_66.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_67 : List Job := [([70,34,46,4,31],[4,53],[98,100]),([26,34,46,3,31],[4,53],[94,99]),([34,110,3,15,4],[],[30,96,99])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_67 : Sound true goal 4 (b4_67.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_68 : List Job := [([111,34,3,15,4],[17],[]),([26,33,34,46,3],[],[31,97]),([34,46,3,112,77],[22],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_68 : Sound true goal 4 (b4_68.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_69 : List Job := [([87,34,46,3,112],[40,2],[101]),([34,113,3,4,112],[39],[]),([114,34,3,4,112],[16],[102])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_69 : Sound true goal 4 (b4_69.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_70 : List Job := [([34,46,115,3,4],[16],[]),([116,34,46,43,4],[],[]),([34,117,46,3,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_70 : Sound true goal 4 (b4_70.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_71 : List Job := [([116,34,46,77,11],[11],[]),([118,34,46,3,4],[],[]),([119,34,46,3,4],[4,39,31],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_71 : Sound true goal 4 (b4_71.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_72 : List Job := [([116,62,46,3,4],[43,46],[101,103]),([116,34,46,85,4],[52],[]),([87,116,34,46,11],[40,52],[103])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_72 : Sound true goal 4 (b4_72.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_73 : List Job := [([34,120,46,4,11],[53],[104]),([116,34,88,4,11],[],[]),([89,116,34,4,11],[],[104,105])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_73 : Sound true goal 4 (b4_73.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_74 : List Job := [([46,22,3,4,54],[43,2,17],[106]),([34,46,3,54,48],[2,48,12,4],[]),([34,46,3,4,121],[48,16],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_74 : Sound true goal 4 (b4_74.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_75 : List Job := [([122,34,46,3,4],[4,29],[107]),([34,50,46,54,11],[47,12],[106,107]),([90,46,3,4,54],[43,9,4],[108])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_75 : Sound true goal 4 (b4_75.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_76 : List Job := [([70,34,46,78,4],[37],[108]),([34,46,3,123,4],[44],[]),([124,34,46,3,4],[37],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_76 : Sound true goal 4 (b4_76.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_77 : List Job := [([34,46,3,4,125],[48],[]),([34,46,3,126,4],[43,30],[]),([41,34,46,54,11],[47,12],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_77 : Sound true goal 4 (b4_77.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_78 : List Job := [([127,46,3,4,54],[43,40,4],[]),([34,46,3,79,54],[4],[82]),([34,46,3,4,128],[39,49],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_78 : Sound true goal 4 (b4_78.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_79 : List Job := [([34,46,129,3,4],[],[]),([70,80,34,46,4],[],[]),([130,46,3,4,54],[4],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_79 : Sound true goal 4 (b4_79.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_80 : List Job := [([102,46,3,4,54],[4],[]),([34,132,3,4,64],[],[109]),([34,46,133,4,54],[48],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_80 : Sound true goal 4 (b4_80.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_81 : List Job := [([34,46,134,4,54],[2,48],[110]),([135,81,34,3,4],[38],[109,110]),([107,46,3,54,11],[43],[66])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_81 : Sound true goal 4 (b4_81.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_82 : List Job := [([34,88,3,54,11],[16],[66,85]),([89,34,3,54,11],[39],[86,111]),([34,46,69,54,11],[43],[70,112])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_82 : Sound true goal 4 (b4_82.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_83 : List Job := [([70,34,46,54,11],[43],[71]),([107,46,3,4,54],[48,4],[98]),([34,88,3,4,54],[48],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_83 : Sound true goal 4 (b4_83.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_84 : List Job := [([89,34,3,4,54],[52,39],[76,113]),([70,34,46,4,11],[4],[98,113]),([37,46,3,4,54],[4],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_84 : Sound true goal 4 (b4_84.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_85 : List Job := [([10,70,34,46,4],[],[]),([34,3,137,4,54],[38],[]),([136,34,3,4,54],[38],[112])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_85 : Sound true goal 4 (b4_85.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_86 : List Job := [([34,46,69,4,31],[],[75,114,115]),([34,110,3,4,54],[48],[]),([111,34,3,4,54],[],[76,100,114])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_86 : Sound true goal 4 (b4_86.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_87 : List Job := [([75,70,34,46,4],[],[77,115]),([34,50,46,138,4],[43,9],[116]),([41,34,46,138,4],[31],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_87 : Sound true goal 4 (b4_87.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_88 : List Job := [([34,139,3,138,4],[39],[117]),([140,34,3,138,4],[16],[]),([34,46,141,3,4],[4,22,16],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_88 : Sound true goal 4 (b4_88.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_89 : List Job := [([142,46,22,3,4],[20,40],[116,118]),([142,34,46,3,48],[42],[]),([142,34,50,46,11],[43,42],[118])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_89 : Sound true goal 4 (b4_89.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_90 : List Job := [([143,34,46,3,4],[],[]),([144,34,46,3,4],[],[]),([41,142,34,46,11],[12],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_90 : Sound true goal 4 (b4_90.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_91 : List Job := [([145,34,46,3,4],[39],[]),([142,34,46,3,79],[],[]),([34,146,46,3,11],[53],[119])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_91 : Sound true goal 4 (b4_91.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_92 : List Job := [([142,34,88,3,11],[],[119,120]),([89,142,34,3,11],[],[]),([87,22,3,4],[20,52],[121,122,123,124])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_92 : Sound true goal 4 (b4_92.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_93 : List Job := [([46,148,22,3,4],[40,2,19],[]),([46,22,3,4,121],[2,48,17],[125]),([149,46,22,3,4],[2,8,19],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_93 : Sound true goal 4 (b4_93.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_94 : List Job := [([150,46,22,3,4],[20,40],[116,126]),([46,22,4,11],[20,40,11],[16,124,125,126,127]),([87,34,22,3,4],[20],[128,129,130,131])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_94 : Sound true goal 4 (b4_94.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_95 : List Job := [([149,34,46,3,4],[40,8,4],[]),([34,46,22,4,11],[43,11],[16,106,118,131]),([34,46,3,48,121],[2,48,12],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_95 : Sound true goal 4 (b4_95.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_96 : List Job := [([151,34,46,3,48],[42,2],[]),([87,34,3,48],[42,41,52],[132,133,134]),([151,34,46,3,4],[22,16],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_96 : Sound true goal 4 (b4_96.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_97 : List Job := [([62,50,3,4],[42,51,46],[121,132,135,136]),([34,62,50,3,4],[46],[128,129,133,137]),([34,3,152,4],[42,52],[121,129,138,139,140,141])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_97 : Sound true goal 4 (b4_97.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_98 : List Job := [([34,50,85,4],[42,51,52],[123,130,134]),([87,34,50,11],[42,51,41,52],[124,131,136,137,141]),([155,34,46,4,11],[43,51,11],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_98 : Sound true goal 4 (b4_98.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_99 : List Job := [([89,34,50,4,11],[42,51],[127]),([34,46,3,4,156],[4,39],[]),([45,90,34,3,4],[],[142,143])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_99 : Sound true goal 4 (b4_99.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_100 : List Job := [([34,102,3,78,4],[],[142,143]),([34,3,159,4],[],[142,144]),([82,34,46,3,11],[4],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_100 : Sound true goal 4 (b4_100.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_101 : List Job := [([82,7,34,46,3],[],[]),([34,160,46,3,4],[36],[]),([161,34,46,3,4],[8,4,16],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_101 : Sound true goal 4 (b4_101.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_102 : List Job := [([34,91,3,4,77],[43],[140,145,146]),([34,91,46,4,11],[11],[146]),([10,34,91,46,4],[43,0],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_102 : Sound true goal 4 (b4_102.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_103 : List Job := [([36,34,46,3,4],[],[34]),([34,46,3,51,11],[4],[]),([7,34,46,3,51],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_103 : Sound true goal 4 (b4_103.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_104 : List Job := [([41,130,34,3,4],[40],[140,145,147]),([41,34,77,11],[43,40,11,12],[141,146,147]),([41,34,4,77,11],[43,42],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_104 : Sound true goal 4 (b4_104.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_105 : List Job := [([41,34,3,77,11],[40,52],[]),([10,41,34,4,77],[42,11],[]),([41,7,34,3,77],[42,11],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_105 : Sound true goal 4 (b4_105.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_106 : List Job := [([41,89,34,4,11],[51,40],[]),([162,34,46,3,4],[4],[148]),([34,127,44,3,4],[],[144,148,149])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_106 : Sound true goal 4 (b4_106.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_107 : List Job := [([163,34,46,3,4],[39],[]),([80,34,97,3,4],[],[144,149,150]),([164,34,46,3,4],[4],[150])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_107 : Sound true goal 4 (b4_107.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_108 : List Job := [([165,34,46,3,4],[16],[]),([34,46,3,166,4],[3,4,39],[]),([130,34,46,3,11],[12],[147])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_108 : Sound true goal 4 (b4_108.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_109 : List Job := [([7,130,34,46,3],[40,6],[]),([34,88,3,77,11],[43,41],[]),([83,34,46,4,11],[4],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_109 : Sound true goal 4 (b4_109.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_110 : List Job := [([10,83,34,46,4],[],[]),([34,65,46,3,4],[],[61]),([167,34,46,3,4],[4,16],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_110 : Sound true goal 4 (b4_110.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_111 : List Job := [([168,34,46,3,4],[37],[]),([34,46,52,4,11],[4],[]),([10,34,46,52,4],[],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_111 : Sound true goal 4 (b4_111.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_112 : List Job := [([169,62,46,3,4],[43,9,35],[]),([62,46,3,105,4],[48,9,17],[151]),([170,62,46,3,4],[9,3,35],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_112 : Sound true goal 4 (b4_112.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_113 : List Job := [([171,62,46,3,4],[43,46],[101,152]),([62,46,3,11],[43,46,47,12],[62,136,151,152,153]),([170,34,46,3,4],[43,3,4],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_113 : Sound true goal 4 (b4_113.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_114 : List Job := [([34,62,46,3,11],[40,12],[62,90,103,137]),([34,46,85,105,4],[11,9,17],[]),([172,34,46,85,4],[52,9],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_114 : Sound true goal 4 (b4_114.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_115 : List Job := [([172,34,46,3,4],[39,31],[]),([34,46,173,3,11],[43,41,12],[]),([87,34,88,3,11],[42,41],[153])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_115 : Sound true goal 4 (b4_115.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_116 : List Job := [([174,46,3,39,4],[38],[]),([3,39,76,4],[28,38,13,44],[154,155]),([46,3,39,76,4],[43],[46,154])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_116 : Sound true goal 4 (b4_116.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_117 : List Job := [([40,3,39,4],[28,38,14,30],[154,156]),([40,46,3,39,4],[40],[81,154]),([175,46,3,39,4],[28],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_117 : Sound true goal 4 (b4_117.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_118 : List Job := [([34,3,39,76,4],[38,30],[]),([40,34,3,39,4],[28,44],[]),([176,34,3,4],[38,14,9,44],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_118 : Sound true goal 4 (b4_118.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_119 : List Job := [([34,178,3,4],[28,13,2,30],[]),([34,88,3,4,31],[39],[95]),([89,34,3,4,31],[16],[113])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_119 : Sound true goal 4 (b4_119.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_120 : List Job := [([34,110,3,4,11],[16,39],[]),([111,34,3,4,11],[16,39],[]),([68,107,34,3,4],[39],[157])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_120 : Sound true goal 4 (b4_120.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_121 : List Job := [([27,107,34,3,4],[16],[158]),([107,34,88,3,4],[16,39],[157]),([89,107,34,3,4],[16,39],[158])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_121 : Sound true goal 4 (b4_121.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_122 : List Job := [([34,32,3,4],[20,2,16],[30]),([34,88,3,4,11],[39],[]),([34,32,3,4,11],[16,39],[92,120,157])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_122 : Sound true goal 4 (b4_122.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_123 : List Job := [([34,88,3,48,11],[42,52],[]),([89,34,3,4,11],[16],[]),([89,34,88,3,4],[42,52],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_123 : Sound true goal 4 (b4_123.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_124 : List Job := [([34,88,3,4,181],[],[159]),([182,89,34,3,4],[],[159]),([34,74,3,4],[46,9,39],[76])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_124 : Sound true goal 4 (b4_124.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def b4_125 : List Job := [([34,74,3,4,11],[16,39],[105,111,158]),([89,34,85,4,11],[42,52],[])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb4_125 : Sound true goal 4 (b4_125.map (signals dictionary)) := by
  exact block (prev := L3.toArray) banks_sound (by simpa using hL3) (by decide +kernel)
def L4 : List (List Sig) := (b4_0.map (signals dictionary)) ++ ((b4_1.map (signals dictionary)) ++ ((b4_2.map (signals dictionary)) ++ ((b4_3.map (signals dictionary)) ++ ((b4_4.map (signals dictionary)) ++ ((b4_5.map (signals dictionary)) ++ ((b4_6.map (signals dictionary)) ++ ((b4_7.map (signals dictionary)) ++ ((b4_8.map (signals dictionary)) ++ ((b4_9.map (signals dictionary)) ++ ((b4_10.map (signals dictionary)) ++ ((b4_11.map (signals dictionary)) ++ ((b4_12.map (signals dictionary)) ++ ((b4_13.map (signals dictionary)) ++ ((b4_14.map (signals dictionary)) ++ ((b4_15.map (signals dictionary)) ++ ((b4_16.map (signals dictionary)) ++ ((b4_17.map (signals dictionary)) ++ ((b4_18.map (signals dictionary)) ++ ((b4_19.map (signals dictionary)) ++ ((b4_20.map (signals dictionary)) ++ ((b4_21.map (signals dictionary)) ++ ((b4_22.map (signals dictionary)) ++ ((b4_23.map (signals dictionary)) ++ ((b4_24.map (signals dictionary)) ++ ((b4_25.map (signals dictionary)) ++ ((b4_26.map (signals dictionary)) ++ ((b4_27.map (signals dictionary)) ++ ((b4_28.map (signals dictionary)) ++ ((b4_29.map (signals dictionary)) ++ ((b4_30.map (signals dictionary)) ++ ((b4_31.map (signals dictionary)) ++ ((b4_32.map (signals dictionary)) ++ ((b4_33.map (signals dictionary)) ++ ((b4_34.map (signals dictionary)) ++ ((b4_35.map (signals dictionary)) ++ ((b4_36.map (signals dictionary)) ++ ((b4_37.map (signals dictionary)) ++ ((b4_38.map (signals dictionary)) ++ ((b4_39.map (signals dictionary)) ++ ((b4_40.map (signals dictionary)) ++ ((b4_41.map (signals dictionary)) ++ ((b4_42.map (signals dictionary)) ++ ((b4_43.map (signals dictionary)) ++ ((b4_44.map (signals dictionary)) ++ ((b4_45.map (signals dictionary)) ++ ((b4_46.map (signals dictionary)) ++ ((b4_47.map (signals dictionary)) ++ ((b4_48.map (signals dictionary)) ++ ((b4_49.map (signals dictionary)) ++ ((b4_50.map (signals dictionary)) ++ ((b4_51.map (signals dictionary)) ++ ((b4_52.map (signals dictionary)) ++ ((b4_53.map (signals dictionary)) ++ ((b4_54.map (signals dictionary)) ++ ((b4_55.map (signals dictionary)) ++ ((b4_56.map (signals dictionary)) ++ ((b4_57.map (signals dictionary)) ++ ((b4_58.map (signals dictionary)) ++ ((b4_59.map (signals dictionary)) ++ ((b4_60.map (signals dictionary)) ++ ((b4_61.map (signals dictionary)) ++ ((b4_62.map (signals dictionary)) ++ ((b4_63.map (signals dictionary)) ++ ((b4_64.map (signals dictionary)) ++ ((b4_65.map (signals dictionary)) ++ ((b4_66.map (signals dictionary)) ++ ((b4_67.map (signals dictionary)) ++ ((b4_68.map (signals dictionary)) ++ ((b4_69.map (signals dictionary)) ++ ((b4_70.map (signals dictionary)) ++ ((b4_71.map (signals dictionary)) ++ ((b4_72.map (signals dictionary)) ++ ((b4_73.map (signals dictionary)) ++ ((b4_74.map (signals dictionary)) ++ ((b4_75.map (signals dictionary)) ++ ((b4_76.map (signals dictionary)) ++ ((b4_77.map (signals dictionary)) ++ ((b4_78.map (signals dictionary)) ++ ((b4_79.map (signals dictionary)) ++ ((b4_80.map (signals dictionary)) ++ ((b4_81.map (signals dictionary)) ++ ((b4_82.map (signals dictionary)) ++ ((b4_83.map (signals dictionary)) ++ ((b4_84.map (signals dictionary)) ++ ((b4_85.map (signals dictionary)) ++ ((b4_86.map (signals dictionary)) ++ ((b4_87.map (signals dictionary)) ++ ((b4_88.map (signals dictionary)) ++ ((b4_89.map (signals dictionary)) ++ ((b4_90.map (signals dictionary)) ++ ((b4_91.map (signals dictionary)) ++ ((b4_92.map (signals dictionary)) ++ ((b4_93.map (signals dictionary)) ++ ((b4_94.map (signals dictionary)) ++ ((b4_95.map (signals dictionary)) ++ ((b4_96.map (signals dictionary)) ++ ((b4_97.map (signals dictionary)) ++ ((b4_98.map (signals dictionary)) ++ ((b4_99.map (signals dictionary)) ++ ((b4_100.map (signals dictionary)) ++ ((b4_101.map (signals dictionary)) ++ ((b4_102.map (signals dictionary)) ++ ((b4_103.map (signals dictionary)) ++ ((b4_104.map (signals dictionary)) ++ ((b4_105.map (signals dictionary)) ++ ((b4_106.map (signals dictionary)) ++ ((b4_107.map (signals dictionary)) ++ ((b4_108.map (signals dictionary)) ++ ((b4_109.map (signals dictionary)) ++ ((b4_110.map (signals dictionary)) ++ ((b4_111.map (signals dictionary)) ++ ((b4_112.map (signals dictionary)) ++ ((b4_113.map (signals dictionary)) ++ ((b4_114.map (signals dictionary)) ++ ((b4_115.map (signals dictionary)) ++ ((b4_116.map (signals dictionary)) ++ ((b4_117.map (signals dictionary)) ++ ((b4_118.map (signals dictionary)) ++ ((b4_119.map (signals dictionary)) ++ ((b4_120.map (signals dictionary)) ++ ((b4_121.map (signals dictionary)) ++ ((b4_122.map (signals dictionary)) ++ ((b4_123.map (signals dictionary)) ++ ((b4_124.map (signals dictionary)) ++ (b4_125.map (signals dictionary))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem hL4 : Sound true goal 4 L4 := join hb4_0 (join hb4_1 (join hb4_2 (join hb4_3 (join hb4_4 (join hb4_5 (join hb4_6 (join hb4_7 (join hb4_8 (join hb4_9 (join hb4_10 (join hb4_11 (join hb4_12 (join hb4_13 (join hb4_14 (join hb4_15 (join hb4_16 (join hb4_17 (join hb4_18 (join hb4_19 (join hb4_20 (join hb4_21 (join hb4_22 (join hb4_23 (join hb4_24 (join hb4_25 (join hb4_26 (join hb4_27 (join hb4_28 (join hb4_29 (join hb4_30 (join hb4_31 (join hb4_32 (join hb4_33 (join hb4_34 (join hb4_35 (join hb4_36 (join hb4_37 (join hb4_38 (join hb4_39 (join hb4_40 (join hb4_41 (join hb4_42 (join hb4_43 (join hb4_44 (join hb4_45 (join hb4_46 (join hb4_47 (join hb4_48 (join hb4_49 (join hb4_50 (join hb4_51 (join hb4_52 (join hb4_53 (join hb4_54 (join hb4_55 (join hb4_56 (join hb4_57 (join hb4_58 (join hb4_59 (join hb4_60 (join hb4_61 (join hb4_62 (join hb4_63 (join hb4_64 (join hb4_65 (join hb4_66 (join hb4_67 (join hb4_68 (join hb4_69 (join hb4_70 (join hb4_71 (join hb4_72 (join hb4_73 (join hb4_74 (join hb4_75 (join hb4_76 (join hb4_77 (join hb4_78 (join hb4_79 (join hb4_80 (join hb4_81 (join hb4_82 (join hb4_83 (join hb4_84 (join hb4_85 (join hb4_86 (join hb4_87 (join hb4_88 (join hb4_89 (join hb4_90 (join hb4_91 (join hb4_92 (join hb4_93 (join hb4_94 (join hb4_95 (join hb4_96 (join hb4_97 (join hb4_98 (join hb4_99 (join hb4_100 (join hb4_101 (join hb4_102 (join hb4_103 (join hb4_104 (join hb4_105 (join hb4_106 (join hb4_107 (join hb4_108 (join hb4_109 (join hb4_110 (join hb4_111 (join hb4_112 (join hb4_113 (join hb4_114 (join hb4_115 (join hb4_116 (join hb4_117 (join hb4_118 (join hb4_119 (join hb4_120 (join hb4_121 (join hb4_122 (join hb4_123 (join hb4_124 (hb4_125)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
def b5_0 : List Job := [([9,6,3,4],[2,9,4],[0,1,2,3,4,5]),([6,3,15,4],[13,2,17,4],[6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]),([34,18,6,3,4],[28,13,9,4,19,5,18],[6,9,22,23,24,25,26])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_0 : Sound true goal 5 (b5_0.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_1 : List Job := [([21,34,6,3,4],[28,13,2,9,4,19,21,5],[7,8,27,28,29,30,31,32]),([34,17,6,3,4],[28,13,9,4,33,34,35],[12,25,33,34]),([0,34,6,3,4],[28,13,9,4,33,10,34],[1,13,29,30,35,36,37])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_1 : Sound true goal 5 (b5_1.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_2 : List Job := [([34,6,1,3,4],[28,13,9,4,25,23,27],[2,36,38,39,40]),([34,6,3,4,11],[28,13,9,12,4,26,23,27],[3,14,15,26,29,31,41,42,43,44]),([10,34,6,3,4],[28,13,9,4,25,26,23],[4,16,32,34,37,45,46])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_2 : Sound true goal 5 (b5_2.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_3 : List Job := [([7,34,6,3,4],[28,13,9,6,4,25,26,27],[5,17,47]),([46,6,3,15,4],[40,13,2,17,4],[11,48,49,50,51,52,53,54]),([34,50,6,3,4],[42,28,13,2,4,19,5,18],[9,55,56,57,58])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_3 : Sound true goal 5 (b5_3.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_4 : List Job := [([41,34,6,3,4],[28,40,2,9,4,19,21,5],[48,59,60,61,62]),([34,44,6,3,4],[28,41,13,2,4,33,34,35],[50,63]),([45,34,6,3,4],[43,13,2,9,4,33,10,34],[51,64,65])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_4 : Sound true goal 5 (b5_4.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_5 : List Job := [([21,34,46,3,4],[43,13,9,4,19,21,5],[65,66,67,68,69]),([0,34,46,3,4],[28,40,8,9,4,33,10,34],[1,52,60,67,70,71,72]),([34,46,6,1,3,4],[43,28,2,9,4],[2,71,73,74])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_5 : Sound true goal 5 (b5_5.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_6 : List Job := [([34,46,6,3,4,11],[43,40,2,9,12],[3,53,58,61,67,68,75]),([10,34,46,6,3,4],[43,40,13,2,9,4],[4,54,62,69,72,76,77]),([7,34,46,6,3,4],[43,28,2,9,6],[5,78])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_6 : Sound true goal 5 (b5_6.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_7 : List Job := [([9,34,3,2,4],[38,14,2,4,21,5,18],[0,79,80,81,82,83,84]),([9,34,58,3,4],[38,14,2,4,19,21,18],[85,86,87,88]),([9,34,3,4,53],[38,14,2,9,4,10,34,35],[79,83,89,90,91,92,93,94])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_7 : Sound true goal 5 (b5_7.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_8 : List Job := [([9,34,60,3,4],[38,14,2,4,33,10,35],[85,95,96,97,98,99,100]),([9,3,4,54],[38,48,9,4],[80,86,89,90,95,96,101,102,103,104,105,106,107,108,109,110]),([9,34,1,3,4],[38,14,2,4,25,23,27],[2,81,111,112,113])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_8 : Sound true goal 5 (b5_8.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_9 : List Job := [([9,34,3,4,11],[38,14,2,11,4,26,23,27],[3,83,92,100,103,104,114,115,116,117]),([10,9,34,3,4],[38,14,2,0,4,25,26,23],[4,105,118]),([7,9,34,3,4],[38,14,2,4,25,26,27],[5,82,88,93,106,119,120])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_9 : Sound true goal 5 (b5_9.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_10 : List Job := [([34,46,3,2,4],[43,14,2,4,21,5,18],[0,121,122,123,124,125,126]),([34,46,3,4,53],[38,40,2,4,10,34,35],[125,127,128,129,130]),([9,46,3,4,54],[43,38,48,9,4],[101,121,131,132,133,134,135,136])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_10 : Sound true goal 5 (b5_10.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_11 : List Job := [([9,34,3,78,4],[38,40,2,9,4,21,5,18],[127,131,137]),([80,9,34,3,4],[38,51,14,2,4,19,21,18],[132,138]),([9,34,3,4,77],[43,14,2,9,4,10,34,35],[122,133,139,140,141])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_11 : Sound true goal 5 (b5_11.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_12 : List Job := [([87,9,34,3,4],[38,14,52,2,4,33,10,35],[95,142,143,144,145]),([9,34,46,1,3,4],[43,38,40,2,9,4],[2,123,146,147]),([9,34,46,3,4,11],[43,40,2,11,9],[3,125,128,135,139,145,148])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_12 : Sound true goal 5 (b5_12.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_13 : List Job := [([10,9,34,46,3,4],[40,14,2,0,9],[4,149]),([7,9,34,46,3,4],[43,38,40,2,9,4],[5,124,129,136,140,150,151]),([46,3,15,4,54],[43,40,48,17,4],[152,153,154,155,156,157,158,159,160])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_13 : Sound true goal 5 (b5_13.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_14 : List Job := [([34,46,3,15,78,4],[2,9,17,4,21,5],[161]),([41,34,46,3,15,4],[2,9,4,21,5],[48,162]),([34,42,46,3,15,4],[40,2,4,18],[49,163])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_14 : Sound true goal 5 (b5_14.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_15 : List Job := [([34,46,3,15,94,4],[9,17,5],[161,163,164,165]),([23,34,46,3,15,4],[2,21],[11,162,166]),([96,34,46,3,15,4],[40,9,17,4,19],[166])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_15 : Sound true goal 5 (b5_15.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_16 : List Job := [([34,44,46,3,15,4],[43,40,2,9,4],[50,167,168,169,170,171]),([34,46,3,15,4,77],[2,9,17,4],[172,173,174]),([45,34,46,3,15,4],[43,2,9,4],[51,175,176,177,178])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_16 : Sound true goal 5 (b5_16.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_17 : List Job := [([87,34,46,3,15,4],[43,40,2,9,17,4],[179,180,181,182,183]),([34,46,15,4,11],[43,40,11,4,26,23],[14,53,152,153,172,183,184,185,186,187,188]),([34,46,3,15,4,11],[43,40,4,26,27],[15,154,189,190,191,192])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_17 : Sound true goal 5 (b5_17.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_18 : List Job := [([10,34,46,15,4],[43,40,0,4,25,26,23],[16,54,155]),([7,34,46,3,15,4],[43,4,26,27],[17,156,193,194]),([34,46,3,25,15,4],[43,40,4,23],[18,159,187,195,196,197])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_18 : Sound true goal 5 (b5_18.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_19 : List Job := [([34,46,3,4,31],[2,9,26,23,27],[198,199,200,201,202]),([34,46,3,15,4,31],[27],[19,189,197,202,203,204]),([26,34,46,3,4],[2,9,4,25,26,23],[171,178,192,194,202])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_19 : Sound true goal 5 (b5_19.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_20 : List Job := [([26,34,46,3,15,4],[40,4,25,23],[20,160,188,202,205]),([33,34,46,3,15,4],[43,26],[21,193,205]),([34,46,3,4,112],[40,2,9,4,26,23,27],[206,207,208,209])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_20 : Sound true goal 5 (b5_20.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_21 : List Job := [([116,34,44,46,3,4],[43,40,41],[210,211]),([116,34,46,3,4,77],[43,40,2,9],[206,212,213]),([45,116,34,46,3,4],[40,2,9],[214])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_21 : Sound true goal 5 (b5_21.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_22 : List Job := [([87,116,34,46,3,4],[43,40,52,4],[207,215,216,217,218]),([116,34,46,4,11],[43,40,11,4,26,23,27],[213,218,219,220,221]),([34,50,46,3,4,54],[43,40,2,48,9,4],[222,223,224,225,226])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_22 : Sound true goal 5 (b5_22.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_23 : List Job := [([34,46,3,78,4,54],[40,2,9,4],[131,227,228,229,230]),([41,34,46,3,4,54],[2,48,9,4],[231,232,233]),([80,34,46,3,4,54],[43,40,2,9,4],[132,234,235,236,237,238])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_23 : Sound true goal 5 (b5_23.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_24 : List Job := [([34,46,3,4,54,77],[2,9,4,10,34],[133,239]),([45,34,46,3,4,54],[2,48,9,4,10,34],[240]),([34,132,46,3,4,54],[43,2,48,4,35],[241])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_24 : Sound true goal 5 (b5_24.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_25 : List Job := [([34,46,3,4,54,64],[9,34],[101,239,241]),([135,34,46,3,4,54],[2,48,10],[240,242,243,244]),([81,34,46,3,4,54],[43,9,4,33],[134,244])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_25 : Sound true goal 5 (b5_25.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_26 : List Job := [([34,46,3,54,11],[43,40,12,4,26,27],[103,135,152,154,226,233,245,246,247,248,249]),([34,46,3,4,54,11],[43,40,4,26,23],[104,153,250,251,252,253]),([10,34,46,3,4,54],[40,4,26,23],[105,155,254,255])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_26 : Sound true goal 5 (b5_26.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_27 : List Job := [([7,34,46,3,54],[43,40,6,4,25,26,27],[106,136,156]),([34,46,69,3,4,54],[43,40,4,27],[107,157,248,256,257,258]),([34,46,3,4,54,31],[23],[108,201,250,258,259,260])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_27 : Sound true goal 5 (b5_27.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_28 : List Job := [([75,34,46,3,4,54],[40,26],[109,254,261]),([70,34,46,3,4],[2,9,4,25,26,27],[201,228,238,253,255]),([70,34,46,3,4,54],[43,4,25,27],[110,158,201,249,261])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_28 : Sound true goal 5 (b5_28.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_29 : List Job := [([34,46,3,138,4],[43,2,9,4,26,23,27],[262,263,264,265]),([142,34,50,46,3,4],[43,42,40,4],[262,266,267,268,269]),([142,34,46,3,78,4],[43,2,9],[270])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_29 : Sound true goal 5 (b5_29.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_30 : List Job := [([41,142,34,46,3,4],[43,40,2,9],[263,271,272]),([80,142,34,46,3,4],[43,51,40],[273,274]),([142,34,46,3,11],[43,40,12,4,26,23,27],[269,272,275,276,277])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_30 : Sound true goal 5 (b5_30.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_31 : List Job := [([46,22,3,4],[40,2,19],[9,278,279,280,281,282,283]),([34,46,22,3,4],[43,40,2,4,19,5,18],[9,222,224,267,284,285,286]),([34,46,3,48],[40,2,22],[55,287,288,289])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_31 : Sound true goal 5 (b5_31.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_32 : List Job := [([34,46,3,4,48],[42,40,2,4,22,10,26,35,27],[56,223,224,268,289,290]),([49,34,46,3],[43,40,2,29],[57]),([87,34,50,3,4],[42,51,52],[278,284,289,291,292,293,294,295])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_32 : Sound true goal 5 (b5_32.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_33 : List Job := [([34,50,46,4,11],[43,42,40,11,9],[58,226,269,283,286,295,296,297]),([90,34,46,3,4],[43,14,9,4,21,5,18],[161,227,230,298,299]),([45,34,3,78,4],[43,40,2,9],[299,300,301])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_33 : Sound true goal 5 (b5_33.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_34 : List Job := [([34,46,3,78,4,11],[43,2,11,9,12],[302]),([7,34,46,3,78,4],[43,2,9,6],[303]),([82,34,46,3,4],[40,2,0,9,4,33,25,36,34,23],[137,230,302,303,304])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_34 : Sound true goal 5 (b5_34.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_35 : List Job := [([34,91,46,3,4],[43,13,2,4,19,21,5],[162,231,305,306,307,308]),([34,46,3,4,51],[40,2,9,4,25,10,23,35],[59,231,309,310,311]),([41,34,3,4,77],[43,40,2,9],[293,306,312,313,314,315,316,317])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_35 : Sound true goal 5 (b5_35.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_36 : List Job := [([41,34,46,4,11],[43,40,11],[61,233,272,307,313,314,318]),([41,34,46,3,4,11],[43,40,2,9],[310,315]),([10,41,34,46,4],[43,40,11,0],[62,308,316])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_36 : Sound true goal 5 (b5_36.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_37 : List Job := [([41,7,34,46,3,4],[43,2,11,9],[311,317]),([34,127,46,3,4],[43,40,9,4,19,21,18],[234,236,319,320]),([34,46,3,4,79],[51,40,11,9,4,33,26,34,27],[138,235,236,274,321])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_37 : Sound true goal 5 (b5_37.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_38 : List Job := [([80,34,44,3,4],[42,51,41],[301,320,322]),([34,46,97,3,4],[43,40,2,4,33,34,35],[167,169,322,323]),([34,46,3,43,4],[43,41,2,4,21,26,23,18],[63,168,169,211,324])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_38 : Sound true goal 5 (b5_38.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_39 : List Job := [([130,34,46,3,4],[38,40,9,4,10,34,35],[174,239,312,325,326,327]),([34,46,3,77,11],[43,40,2,11,12],[139,172,213,313,315,326,328]),([34,46,3,4,77,11],[43,40,2,9],[314,329])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_39 : Sound true goal 5 (b5_39.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_40 : List Job := [([10,34,46,3,4,77],[40,2,9,12],[316,330]),([7,34,46,3,77],[43,40,2,12,6],[140,317,327]),([83,34,46,3,4],[43,2,9,4,19,25,5,27],[141,174,329,330,331])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_40 : Sound true goal 5 (b5_40.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_41 : List Job := [([34,102,46,3,4],[28,40,2,4,33,10,34],[175,176,240,300,332]),([34,46,3,52,4],[43,2,9,4,25,21,37,18,27],[64,176,333,334,335]),([45,34,46,3,4,11],[40,2,11,9,12],[334])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_41 : Sound true goal 5 (b5_41.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_42 : List Job := [([45,10,34,46,3,4],[40,2,0,9],[335]),([62,46,3,4],[43,48,9,35],[95,291,336,337,338,339,340]),([34,62,46,3,4],[43,40,48,9,4,33,10,35],[95,179,181,216,292,341,342])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_42 : Sound true goal 5 (b5_42.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_43 : List Job := [([34,46,85,4],[43,11,9,31],[142,294,343,344]),([34,46,3,85,4],[43,52,11,9,4,19,26,5,23,31],[143,180,181,217,294,345]),([34,86,46,4],[43,40,0,9,50],[144])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_43 : Sound true goal 5 (b5_43.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_44 : List Job := [([87,34,46,3,11],[43,40,52,2,11,12],[145,183,218,295,340,342,346,347]),([46,3,39,4],[43,40,25],[348,349,350,351,352,353]),([34,46,3,39,4],[43,40,2,9,4,25,23,27],[38,73,113,147,354,355])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_44 : Sound true goal 5 (b5_44.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_45 : List Job := [([34,3,177,4],[43,40,9,44],[356]),([179,34,3,4],[43,40,2,30],[357]),([34,46,3,4,11,31],[4,26],[192,198,253,358,359,360,361])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_45 : Sound true goal 5 (b5_45.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_46 : List Job := [([107,34,46,3,4],[2,9,4,26,23,27],[189,198,250,362,363]),([107,34,46,3,4,11],[43,40,4,26],[44,114,184,198,245,364,365]),([34,88,3,4],[42,41,2,16],[190,251,366,367])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_46 : Sound true goal 5 (b5_46.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_47 : List Job := [([34,88,3,4,11],[42,41,11,9,16],[114,185,220,246,276,347,358,364,368,369,370,371]),([34,88,46,3,4,11],[43,40,2,11,9],[328,347,371,372]),([34,46,3,4,11,181],[2,9],[302,329,370,372])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_47 : Sound true goal 5 (b5_47.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_48 : List Job := [([182,34,46,3,4,11],[2,9],[310,334,367,373]),([89,34,3,4],[51,52,9,39],[191,252,370,374]),([89,34,3,4,11],[51,52,2,12,39],[44,186,221,247,277,297,359,365,367,371,375,376])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_48 : Sound true goal 5 (b5_48.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_49 : List Job := [([89,34,46,3,4,11],[43,40,2,9,12],[297,318,371,373]),([34,37,46,3,4],[40,2,9,4,25,26,23],[45,76,254]),([34,46,3,4,11],[43,40,2,11,9,12,4,26,23,27],[367,370])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_49 : Sound true goal 5 (b5_49.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def b5_50 : List Job := [([34,56,46,3,4],[43,2,9,4,25,26,27],[120,151,193])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb5_50 : Sound true goal 5 (b5_50.map (signals dictionary)) := by
  exact block (prev := L4.toArray) banks_sound (by simpa using hL4) (by decide +kernel)
def L5 : List (List Sig) := (b5_0.map (signals dictionary)) ++ ((b5_1.map (signals dictionary)) ++ ((b5_2.map (signals dictionary)) ++ ((b5_3.map (signals dictionary)) ++ ((b5_4.map (signals dictionary)) ++ ((b5_5.map (signals dictionary)) ++ ((b5_6.map (signals dictionary)) ++ ((b5_7.map (signals dictionary)) ++ ((b5_8.map (signals dictionary)) ++ ((b5_9.map (signals dictionary)) ++ ((b5_10.map (signals dictionary)) ++ ((b5_11.map (signals dictionary)) ++ ((b5_12.map (signals dictionary)) ++ ((b5_13.map (signals dictionary)) ++ ((b5_14.map (signals dictionary)) ++ ((b5_15.map (signals dictionary)) ++ ((b5_16.map (signals dictionary)) ++ ((b5_17.map (signals dictionary)) ++ ((b5_18.map (signals dictionary)) ++ ((b5_19.map (signals dictionary)) ++ ((b5_20.map (signals dictionary)) ++ ((b5_21.map (signals dictionary)) ++ ((b5_22.map (signals dictionary)) ++ ((b5_23.map (signals dictionary)) ++ ((b5_24.map (signals dictionary)) ++ ((b5_25.map (signals dictionary)) ++ ((b5_26.map (signals dictionary)) ++ ((b5_27.map (signals dictionary)) ++ ((b5_28.map (signals dictionary)) ++ ((b5_29.map (signals dictionary)) ++ ((b5_30.map (signals dictionary)) ++ ((b5_31.map (signals dictionary)) ++ ((b5_32.map (signals dictionary)) ++ ((b5_33.map (signals dictionary)) ++ ((b5_34.map (signals dictionary)) ++ ((b5_35.map (signals dictionary)) ++ ((b5_36.map (signals dictionary)) ++ ((b5_37.map (signals dictionary)) ++ ((b5_38.map (signals dictionary)) ++ ((b5_39.map (signals dictionary)) ++ ((b5_40.map (signals dictionary)) ++ ((b5_41.map (signals dictionary)) ++ ((b5_42.map (signals dictionary)) ++ ((b5_43.map (signals dictionary)) ++ ((b5_44.map (signals dictionary)) ++ ((b5_45.map (signals dictionary)) ++ ((b5_46.map (signals dictionary)) ++ ((b5_47.map (signals dictionary)) ++ ((b5_48.map (signals dictionary)) ++ ((b5_49.map (signals dictionary)) ++ (b5_50.map (signals dictionary)))))))))))))))))))))))))))))))))))))))))))))))))))
theorem hL5 : Sound true goal 5 L5 := join hb5_0 (join hb5_1 (join hb5_2 (join hb5_3 (join hb5_4 (join hb5_5 (join hb5_6 (join hb5_7 (join hb5_8 (join hb5_9 (join hb5_10 (join hb5_11 (join hb5_12 (join hb5_13 (join hb5_14 (join hb5_15 (join hb5_16 (join hb5_17 (join hb5_18 (join hb5_19 (join hb5_20 (join hb5_21 (join hb5_22 (join hb5_23 (join hb5_24 (join hb5_25 (join hb5_26 (join hb5_27 (join hb5_28 (join hb5_29 (join hb5_30 (join hb5_31 (join hb5_32 (join hb5_33 (join hb5_34 (join hb5_35 (join hb5_36 (join hb5_37 (join hb5_38 (join hb5_39 (join hb5_40 (join hb5_41 (join hb5_42 (join hb5_43 (join hb5_44 (join hb5_45 (join hb5_46 (join hb5_47 (join hb5_48 (join hb5_49 (hb5_50))))))))))))))))))))))))))))))))))))))))))))))))))
def b6_0 : List Job := [([34,6,3,4],[9,4],[0,1,2,3,4,5,6,7,8,9]),([34,46,6,3,4],[43,40,2,9,4],[0,10,11,12,13,14,15,16,17,18,19,20]),([9,34,3,4],[2,4],[0,21,22,23,24,25,26,27,28,29])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_0 : Sound true goal 6 (b6_0.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_1 : List Job := [([9,34,46,3,4],[43,40,2,4],[0,30,31,32,33,34,35,36,37,38,39,40]),([34,46,3,15,4],[43,40,2,9,4],[1,10,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61]),([116,34,46,3,4],[43,40,2,9,4],[62,63,64,65,66,67])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_1 : Sound true goal 6 (b6_1.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_2 : List Job := [([34,46,3,4,54],[43,40,2,9,4],[25,32,41,57,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86]),([142,34,46,3,4],[43,40,2,9,4],[87,88,89,90,91,92]),([34,50,46,3,4],[43,40,2,4,19],[11,68,88,93,94,95,96,97,98,99])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_2 : Sound true goal 6 (b6_2.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_3 : List Job := [([34,46,3,78,4],[43,40,2,9,4,21],[33,42,69,89,100,101,102,103,104]),([41,34,46,3,4],[43,40,2,9,4,5],[12,43,70,90,105,106,107,108,109,110,111]),([80,34,46,3,4],[43,40,2,9,4,18],[34,71,91,112,113,114])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_3 : Sound true goal 6 (b6_3.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_4 : List Job := [([34,44,46,3,4],[43,40,2,4,33],[13,48,63,114,115,116]),([34,46,3,4,77],[43,40,2,9,4,10],[35,49,64,72,107,117,118,119,120,121,122]),([45,34,46,3,4],[43,40,2,9,4,34],[14,50,65,73,101,123,124,125,126])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_4 : Sound true goal 6 (b6_4.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_5 : List Job := [([87,34,46,3,4],[43,40,2,9,4,35],[36,51,66,98,127,128,129,130,131,132]),([34,46,1,3,4],[43,40,2,9,4,25],[6,17,26,37,133,134,135,136]),([34,46,3,4,11],[43,40,2,9,4,26],[7,18,27,38,52,53,57,67,78,79,92,99,102,108,109,118,119,125,132,137,138,139,140,141,142,143,144,145,146,147])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_5 : Sound true goal 6 (b6_5.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def b6_6 : List Job := [([10,34,46,3,4],[43,40,2,9,4,23],[8,19,28,39,54,80,110,120,126,148,149]),([7,34,46,3,4],[43,40,2,9,4,27],[9,20,29,40,55,81,103,111,121,149,150])]
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem hb6_6 : Sound true goal 6 (b6_6.map (signals dictionary)) := by
  exact block (prev := L5.toArray) banks_sound (by simpa using hL5) (by decide +kernel)
def L6 : List (List Sig) := (b6_0.map (signals dictionary)) ++ ((b6_1.map (signals dictionary)) ++ ((b6_2.map (signals dictionary)) ++ ((b6_3.map (signals dictionary)) ++ ((b6_4.map (signals dictionary)) ++ ((b6_5.map (signals dictionary)) ++ (b6_6.map (signals dictionary)))))))
theorem hL6 : Sound true goal 6 L6 := join hb6_0 (join hb6_1 (join hb6_2 (join hb6_3 (join hb6_4 (join hb6_5 (hb6_6))))))
def b7_0 : List Job := [([34,46,3,4],[4],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19])]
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
end A4_1050_8
open PEqualNP.Outside.L_lib_24782.Base RestrictedFloor
def rawTarget : Nat := 18139338584065032447
def target : Nat := 307405489644519168
def axes : List Nat := [0,1,2,3,4,5]
theorem essential : ZA target axes [(0,18,19),(1,12,14),(2,10,14),(3,0,8),(4,2,18),(5,1,33)] = true := by decide +kernel
def sc : ZI := (17361641477096079360,8,[0,1,3,4],false)
theorem sc_ok : Zd true axes target sc := Zl (w := 36) essential A4_1050_8.edges A4_1050_8.floor (by decide +kernel)
def bank : ZP := ZR true [sc] (0,[])
theorem bank_ok : ZbY true axes target bank := by
  apply bank_valid (Z := [sc])
  · intro s hs; exact (List.mem_singleton.mp hs).symm ▸ sc_ok
  · decide
theorem signed : ZY true axes target 10 := by
  apply ZxX essential
  apply cut_at bank_ok (by decide +kernel)
  decide +kernel
end PEqualNP.Outside.L_lib_24782
open PEqualNP.Outside.L_lib_24782 PEqualNP.Outside.L_lib_24782.Base
theorem PEqualNP.Outside.L_lib_24782 : ¬ (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool =>
    (18139338584065032447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11) := by
  intro hyp
  apply Zdz (T := rawTarget) (Tp := target) (V := 12) (Lf := 10) (p0 := 0) (p1 := 8) (p2 := 24) (p3 := 26) (E := [(0,18,19),(1,12,14),(2,10,14),(3,0,8),(4,2,18),(5,1,33)]) (by decide +kernel) (by decide +kernel) essential signed (by decide) _ hyp (by decide)
  intro e he
  obtain rfl := List.mem_singleton.mp he
  intro n
  exact Zrb (T := rawTarget) (l := axes.map xN) bank_ok (by decide +kernel) (by decide +kernel) (by decide +kernel) n 2
