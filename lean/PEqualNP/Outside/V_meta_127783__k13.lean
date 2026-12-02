import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127783__k13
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
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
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
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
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
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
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
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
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
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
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
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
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
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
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
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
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
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)
def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)
def rowEq (vs : List Nat) (src dst r : Nat) : Nat :=
  if tbF (rowOf vs 0 r) src then Nat.lor (rowOf vs 0 r) (Nat.pow 2 dst) else rowOf vs 0 r
theorem rowEq_lt (vs : List Nat) (src dst r : Nat) (hv : ∀ v ∈ vs, v < 6) (hd : dst < 6) :
    rowEq vs src dst r < 64 := by
  have hq : rowOf vs 0 r < 2 ^ 6 := rowOf_lt vs 0 r (by decide) hv
  unfold rowEq
  split_ifs
  · exact Nat.or_lt_two_pow hq (Nat.pow_lt_pow_right (by omega) hd)
  · exact hq
theorem rowEq_tb_mem (vs : List Nat) (src dst r i : Nat) (hi : i ≠ dst) :
    (rowEq vs src dst r).testBit i = (rowOf vs 0 r).testBit i := by
  unfold rowEq
  split_ifs
  · rw [tb_lor]
    have hp : (Nat.pow 2 dst).testBit i = false := by
      have htb := tb_bit_add dst i true
      simp only [↓reduceIte, Bool.true_and, decide_eq_false hi] at htb
      exact htb
    rw [hp, Bool.or_false]
  · rfl
theorem rowEq_tb_dst (vs : List Nat) (src dst r : Nat) (hd : dst ∉ vs) :
    (rowEq vs src dst r).testBit dst = (rowOf vs 0 r).testBit src := by
  have h0 : (rowOf vs 0 r).testBit dst = false := by
    rw [rowOf_tb_not_mem vs 0 r dst hd]; exact Nat.zero_testBit dst
  unfold rowEq
  rw [tbF_eq]
  cases hb : (rowOf vs 0 r).testBit src
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
  · simp only [↓reduceIte, tb_lor]
    change ((rowOf vs 0 r).testBit dst || (2 ^ dst).testBit dst) = true
    rw [h0, Bool.false_or, Nat.testBit_two_pow_self]
def eqSliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat)
    (src dst : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt dst 6 &&
  vs.contains src &&
  !(vs.contains dst) &&
  R.all (fun i => Nat.blt i 6 && (vs.contains i || i == dst)) &&
  vs.all (fun v => R.contains v) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowEq vs src dst r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkEqSlice {u R T E R' E' G d L vs src dst flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : eqSliceChk u R T R' G d vs src dst flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [eqSliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq, decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfu, hdst⟩, hsrc⟩, hndst⟩, hR⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => (hR v (hvs v hv')).1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowEq vs src dst r.val, rowEq_lt vs src dst r.val hv6 hdst⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hi6, hid⟩ := hR i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have hneq : vs[j] ≠ dst := fun e => hndst (e ▸ List.getElem_mem hj)
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        change (rowEq vs src dst r.val).testBit vs[j] = r.val.testBit j
        rw [rowEq_tb_mem vs src dst r.val vs[j] hneq]
        exact rowOf_tb_get vs 0 r.val j hj nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have hidst : i = dst := by
        rcases hid with hm | he
        · exact absurd hm hiv
        · exact he
      obtain ⟨js, hjs, hs_eq⟩ := List.mem_iff_getElem.mp hsrc
      obtain ⟨hjs6, hjsR'⟩ := hR' js hjs
      have e : restrictRows f (observe (W (xN i))) = observe (W (xN js)) := by
        funext r
        change bit (f r) (W (xN i)) = bit r (W (xN js))
        rw [fe, bit_W, xN_tb ⟨i, hi6⟩ (f r), xN_tb ⟨js, hjs6⟩ r]
        change (rowEq vs src dst r.val).testBit i = r.val.testBit js
        rw [hidst, rowEq_tb_dst vs src dst r.val hndst, ← hs_eq]
        exact rowOf_tb_get vs 0 r.val js hjs nd_vs (fun _ _ => Nat.zero_testBit _)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjsR'))
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => hvs v hv'⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'

def hintZipCore (palette : Array Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | c :: cs, extra => match palette[c]? with
    | some v => v :: hintZipCore palette cs extra
    | none => extra.headD 0 :: hintZipCore palette cs (extra.drop 1)
def hintZip (palette : List Nat) (count : Nat) (codes extra : List Nat) : List Nat :=
  hintZipCore palette.toArray (codes.take count) extra

def A : Nat := 0xf0f0000
def B : Nat := 0xcccccccc
def C : Nat := 0xeeeeeeee
def D : Nat := 0xfafafafa
def E : Nat := 0xfcfcfcfc
def F : Nat := 0xffccffcc
def G : Nat := 0xfff0fff0
def H : Nat := 0xffff0000
def I : Nat := 0xcccc0000cccc
def J : Nat := 0xcccccccccccc
def K : Nat := 0xeeeeeeeeeeee
def L : Nat := 0xfafafafafafa
def M : Nat := 0xfcfcfcfcfcfc
def N : Nat := 0xfff00000fff0
def O : Nat := 0xfff03330fff0
def P : Nat := 0xfff0fff0fff0
def Q : Nat := 0xa000a000a000a
def R : Nat := 0xc000ccccccccc
def S : Nat := 0xf0000000f0000
def T : Nat := 0xf0000333f0000
def U : Nat := 0xf0000ffff0000
def V : Nat := 0x22002200220022
def X : Nat := 0x88008800880088
def Y : Nat := 0xaa00aa00aa00aa
def Z : Nat := 0xcc00cc00cc00cc
def AA : Nat := 0xf000f000f000f0
def AB : Nat := 0xf0f0f000f0f0f0
def AC : Nat := 0xf200f200f200f2
def AD : Nat := 0xfc00fc00fc00fc
def AE : Nat := 0xff00ff00000000
def AF : Nat := 0x300030003000300
def AG : Nat := 0xa0a0a0a0a0a0a0a
def AH : Nat := 0xaaa0aaa0aaa0aaa
def AI : Nat := 0xc0c00000c0c0000
def AJ : Nat := 0xc0c0c0c00000000
def AK : Nat := 0xc0c0c0c0c0c0c0c
def AL : Nat := 0xccc0ccc0ccc0ccc
def AM : Nat := 0xf000f000f000f00
def AN : Nat := 0xf000f000f0f0f00
def AO : Nat := 0xf00ff000f00ff00
def AP : Nat := 0xf0c0f0c0f0c0f0c
def AQ : Nat := 0xf0f000000000000
def AR : Nat := 0xf0f00000f0f0000
def AS : Nat := 0xf0f0f0f00000000
def AT : Nat := 0xf0f0f0f0c0c0c0c
def AU : Nat := 0xf0f0f0f0f000f00
def AV : Nat := 0x1111ffff00000000
def AW : Nat := 0x2222222222222222
def AX : Nat := 0x22222222aaaaaaaa
def AY : Nat := 0x22222222eeeeeeee
def AZ : Nat := 0x2222aaaa2222aaaa
def BA : Nat := 0x22aa22aa22aa22aa
def BB : Nat := 0x22f222f222f222f2
def BC : Nat := 0x3030303030303030
def BD : Nat := 0x30f030f030f030f0
def BE : Nat := 0x3232323232323232
def BF : Nat := 0x3300330033003300
def BG : Nat := 0x3330333000000000
def BH : Nat := 0x3330333033303330
def BI : Nat := 0x33303330fff0fff0
def BJ : Nat := 0x3330fff000000000
def BK : Nat := 0x3330fff00000fff0
def BL : Nat := 0x3330fff03330fff0
def BM : Nat := 0x3330ffff00000000
def BN : Nat := 0x3333000000000000
def BO : Nat := 0x3333000033330000
def BP : Nat := 0x33330000ffff0000
def BQ : Nat := 0x3333333300000000
def BR : Nat := 0x3333333322222222
def BS : Nat := 0x3333333330303030
def BT : Nat := 0x3333333333003300
def BU : Nat := 0x3333ffff00000000
def BV : Nat := 0x3333ffffcccccccc
def BW : Nat := 0x333f000000000000
def BX : Nat := 0x333f0000000f0000
def BY : Nat := 0x333f0000333f0000
def BZ : Nat := 0x333f000f00000000
def CA : Nat := 0x333f333f00000000
def CB : Nat := 0x333f333fcccccccc
def CC : Nat := 0x4444444444444444
def CD : Nat := 0x44cc44cc44cc44cc
def CE : Nat := 0x5050505050505050
def CF : Nat := 0x5454545454545454
def CG : Nat := 0x5500550055005500
def CH : Nat := 0x5550555055505550
def CI : Nat := 0x5555000000000000
def CJ : Nat := 0x5555000055550000
def CK : Nat := 0x5555555500000000
def CL : Nat := 0x8888888888888888
def CM : Nat := 0x88888888cccccccc
def CN : Nat := 0x888a888a888a888a
def CO : Nat := 0x88aa88aa88aa88aa
def CP : Nat := 0xa0a0a0a0a0a0a0a0
def CQ : Nat := 0xa0aaa0aaa0aaa0aa
def CR : Nat := 0xa0f0a0f0a0f0a0f0
def CS : Nat := 0xa222a222a222a222
def CT : Nat := 0xa2a2a2a2a2a2a2a2
def CU : Nat := 0xa8a8a8a8a8a8a8a8
def CV : Nat := 0xaa00aa00aa00aa00
def CW : Nat := 0xaa22aa22aa22aa22
def CX : Nat := 0xaa88aa88aa88aa88
def CY : Nat := 0xaaa0aaa0aaa0aaa0
def CZ : Nat := 0xaaaa0000ffff0000
def DA : Nat := 0xaaaa8888aaaa8888
def DB : Nat := 0xaaaaaaaaaaaaaaaa
def DC : Nat := 0xaaaaaaaaeeeeeeee
def DD : Nat := 0xaaaaeeeeeeeeeeee
def DE : Nat := 0xaaeeaaeeaaeeaaee
def DF : Nat := 0xaeaeaeaeaeaeaeae
def DG : Nat := 0xb0b0b0b0b0b0b0b0
def DH : Nat := 0xbbbb0000bbbb0000
def DI : Nat := 0xbbbbbbbb00000000
def DJ : Nat := 0xc0c0c0c0c0c0c0c0
def DK : Nat := 0xc0c0c0c0cccccccc
def DL : Nat := 0xc0c0ccccc0c0cccc
def DM : Nat := 0xc0f0c0f0c0f0c0f0
def DN : Nat := 0xc4c4c4c4c4c4c4c4
def DO : Nat := 0xc8c8c8c8c8c8c8c8
def DP : Nat := 0xcc00cc00cc00cc00
def DQ : Nat := 0xcc00cc00cccccccc
def DR : Nat := 0xcc44cc44cc44cc44
def DS : Nat := 0xccc0ccc000000000
def DT : Nat := 0xccc0ccc0ccc0ccc0
def DU : Nat := 0xccc0ccc0fff0fff0
def DV : Nat := 0xccc0fff0ccc0fff0
def DW : Nat := 0xcccc000000000000
def DX : Nat := 0xcccc0000cccc0000
def DY : Nat := 0xcccc0000ffff0000
def DZ : Nat := 0xcccccccc00000000
def EA : Nat := 0xcccccccc0000cccc
def EB : Nat := 0xcccccccc88888888
def EC : Nat := 0xccccccccc0c0c0c0
def ED : Nat := 0xcccccccccc00cc00
def EE : Nat := 0xcccccccccccccccc
def EF : Nat := 0xccccccccffffcccc
def EG : Nat := 0xccccffff00000000
def EH : Nat := 0xcccf0000cccf0000
def EI : Nat := 0xcccfcccf00000000
def EJ : Nat := 0xcceecceecceeccee
def EK : Nat := 0xccffccffcccccccc
def EL : Nat := 0xcececececececece
def EM : Nat := 0xcf00cf00cf00cf00
def EN : Nat := 0xcfcccfcccfcccfcc
def EO : Nat := 0xcfcfcccccfcfcccc
def EP : Nat := 0xcfcfcfcfcccccccc
def EQ : Nat := 0xd0d0d0d0d0d0d0d0
def ER : Nat := 0xdcdcdcdcdcdcdcdc
def ES : Nat := 0xddd0ddd0ddd0ddd0
def ET : Nat := 0xddddddddcccccccc
def EU : Nat := 0xe0e0e0e0e0e0e0e0
def EV : Nat := 0xeaeaeaeaeaeaeaea
def EW : Nat := 0xee02ee02ee02ee02
def EX : Nat := 0xeeee000000000000
def EY : Nat := 0xeeee0000eeee0000
def EZ : Nat := 0xeeeeaaaaaaaaaaaa
def FA : Nat := 0xeeeeaaaaeeeeaaaa
def FB : Nat := 0xeeeeeeee00000000
def FC : Nat := 0xeeeeeeee22222222
def FD : Nat := 0xeeeeeeeeaaaaaaaa
def FE : Nat := 0xeeeeeeeeeeeeeeee
def FF : Nat := 0xf0000000f0000000
def FG : Nat := 0xf000f000f000f000
def FH : Nat := 0xf030f030f030f030
def FI : Nat := 0xf0f00000f0f00000
def FJ : Nat := 0xf0f00000ffff0000
def FK : Nat := 0xf0f0f0f0f0f0f0f0
def FL : Nat := 0xf0f0f0f0fcfcfcfc
def FM : Nat := 0xf0f0f0f0fffff0f0
def FN : Nat := 0xf0f0ffff00000000
def FO : Nat := 0xf0faf0faf0faf0fa
def FP : Nat := 0xf0fcf0fcf0fcf0fc
def FQ : Nat := 0xf0fff0fff0f0f0f0
def FR : Nat := 0xf2f2f2f2f2f2f2f2
def FS : Nat := 0xf3f0f3f0f3f0f3f0
def FT : Nat := 0xf3f30000f3f30000
def FU : Nat := 0xf3f3f0f0f3f3f0f0
def FV : Nat := 0xf3f3f3f300000000
def FW : Nat := 0xf3f3f3f3f0f0f0f0
def FX : Nat := 0xf5f0f5f0f5f0f5f0
def FY : Nat := 0xf8f8f8f8f8f8f8f8
def FZ : Nat := 0xfaf0faf0faf0faf0
def GA : Nat := 0xfafa0000fafa0000
def GB : Nat := 0xfafafafa00000000
def GC : Nat := 0xfafafafafafafafa
def GD : Nat := 0xfc00fc00fc00fc00
def GE : Nat := 0xfcccfcccfcccfccc
def GF : Nat := 0xfcfc0000fcfc0000
def GG : Nat := 0xfcfcf0f0fcfcf0f0
def GH : Nat := 0xfcfcfcfc00000000
def GI : Nat := 0xfcfcfcfcf0f0f0f0
def GJ : Nat := 0xfcfcfcfcfcfcfcfc
def GK : Nat := 0xff000000ff000000
def GM : Nat := 0xff00ff00ff00ff00
def GN : Nat := 0xff00ff00ffffff00
def GO : Nat := 0xff0aff0aff0aff0a
def GP : Nat := 0xff0cff0cff0cff0c
def GQ : Nat := 0xff22ff22ff22ff22
def GR : Nat := 0xff33ff3300000000
def GS : Nat := 0xff88ff88ff88ff88
def GT : Nat := 0xffc4ffc4ffc4ffc4
def GU : Nat := 0xffccffcc00000000
def GV : Nat := 0xffccffccffccffcc
def GW : Nat := 0xfff0000000000000
def GX : Nat := 0xfff0000033300000
def GY : Nat := 0xfff00000ccc00000
def GZ : Nat := 0xfff00000fff00000
def HA : Nat := 0xfff0fff000000000
def HB : Nat := 0xfff0fff00000fff0
def HC : Nat := 0xfff0fff033303330
def HD : Nat := 0xfff0fff0ccc0ccc0
def HE : Nat := 0xfff0fff0f0f0f0f0
def HF : Nat := 0xfff0fff0fcf0fcf0
def HG : Nat := 0xfff0fff0fff0fff0
def HH : Nat := 0xfffcfff0cccc0000
def HI : Nat := 0xfffcfffccccccccc
def HJ : Nat := 0xffff000000000000
def HK : Nat := 0xffff0000000f0000
def HL : Nat := 0xffff000003030000
def HM : Nat := 0xffff000005050000
def HN : Nat := 0xffff00000c0c0000
def HO : Nat := 0xffff000011110000
def HP : Nat := 0xffff000033330000
def HQ : Nat := 0xffff000044440000
def HR : Nat := 0xffff0000aaaa0000
def HS : Nat := 0xffff0000cccc0000
def HT : Nat := 0xffff0000f0f00000
def HU : Nat := 0xffff0000ffff0000
def HV : Nat := 0xffffaaaaaaaaaaaa
def HW : Nat := 0xffffccc0ccc0ccc0
def HX : Nat := 0xffffcccccccccccc
def HY : Nat := 0xffffccccffffcccc
def HZ : Nat := 0xfffff0f0f0f0f0f0
def IA : Nat := 0xfffff0f0fcfcf0f0
def IB : Nat := 0xfffff0f0fffff0f0
def IC : Nat := 0xfffffff0fffffff0
def ID : Nat := 0xffffffff00000000
def IE : Nat := 0xffffffff00cc00cc
def IF : Nat := 0xffffffff0c0c0c0c
def IG : Nat := 0xffffffff0f0f0000
def IH : Nat := 0xffffffff33330000
def II : Nat := 0xffffffff44444444
def IJ : Nat := 0xffffffffaaaaaaaa
def IK : Nat := 0xffffffffcccc0000
def IL : Nat := 0xffffffffcccccccc
def IM : Nat := 0xfffffffff0f0f0f0
def IN : Nat := 0xfffffffffcfcfcfc
def IO : Nat := 0xffffffffff00ff00
def n0_T : Nat := 0x8282828282828282
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,0x80]
def n0_QM : List Nat := [1,4,8,16,32,64]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 63 2 6 64 65 0xfff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[AG,CL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 1 = n0_d1.length := by decide +kernel
def n0_d2 := [[CL,DB,FK],[AG,DB,EE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 1) (nx := n0_x1) (hintWords 2 512 [0]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 2 = n0_d2.length := by decide +kernel
def n0_d3 := [[DB,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 2) (nx := n0_x2) (hintWords 4 256 [0x6c]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0x6e6e6e6e6e6e6e6e
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4,8,32,64]
def n1_QM : List Nat := [1,16,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 7 5 3 8 0x1249 0x7fff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d1 := [[CT,EE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 1 = n1_d1.length := by decide +kernel
def n1_d2 := [[CP,DB,EE],[AG,DB,EE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 1) (nx := n1_x1) (hintWords 2 512 [1]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 2 = n1_d2.length := by decide +kernel
def n1_d3 := [[DB,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3 : LevelN true n1_T 3 n1_d3 :=
  levelStep_fast (nl := 2) (nx := n1_x2) (hintWords 4 256 [0xe4]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_x3 := toC16 n1_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len3 : 1 = n1_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 :=
  lowSearch n1_B n1_l3 (by decide +kernel)
def n2_T : Nat := 0xacacacacacacacac
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [4,8,32,0x80]
def n2_QM : List Nat := [1,2,16,64]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 15 4 4 16 0x1111 0xffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := []
def n2_d2 := [[DB,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 1) rfl rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 1 = n2_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 3 :=
  lowSearch n2_B n2_l2 (by decide +kernel)
def n3_T : Nat := 0x6ee26ee26ee26ee2
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0xaaaa,4,[1,2,3],true) :=
  mkSlice (w := 1) n3_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s1 : SliceProp true n3_R n3_T (0xcccc,4,[2,3,0],false) :=
  mkSlice (w := 2) n3_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s2 : SliceProp true n3_R n3_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n3_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s3 : SliceProp true n3_R n3_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n3_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s4 : SliceProp true n3_R n3_T (0xff,3,[2,0,1],false) :=
  mkSlice (w := 0) n3_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s5 : SliceProp true n3_R n3_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n3_B n1_B n1_L (by decide +kernel)
def n3_Z : List SliceD := [(0xaaaa,4,[1,2,3],true),(0xcccc,4,[2,3,0],false),(0xf0f,3,[3,0,1],false),(0xf0f0,4,[0,1,3],false),(0xff,3,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n3_s0
  · exact n3_s1
  · exact n3_s2
  · exact n3_s3
  · exact n3_s4
  · exact n3_s5
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(4,[]),(3,[]),(5,[]),(0,[]),(1,[(0,1,2)]),(1,[(0,0,2)]),(0,[(0,0,1)]),(5,[(0,1,2)]),(3,[(2,1,2)]),(0,[(2,0,2)]),(3,[(2,0,2)]),(3,[(2,1,2),(2,0,3)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[2]],[1,5,6,7,9,10,11,13,14],[0,2,3,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n3_QM : List Nat := [1,4,8,16,0x100,0x1000,0x8000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 14 14 127 9 7 128 0x102040810204081 0x7fffffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [1,0,3,4,2,5,10,9,7,8,13,6,12,11]
def n3_d3 := [[CD,DB,DJ,GM],[CS,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3 : LevelN true n3_T 3 n3_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [13]) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 2 = n3_d3.length := by decide +kernel
def n3_d4 := [[CD,DB,EE,FK,GM],[CP,DB,DP,EE,FK],[Z,CP,DB,EE,FK],[BA,DB,EE,FK,GM],[BA,DB,DP,EE,FK],[BD,DB,DP,EE,FK],[AH,DB,EE,FK,GM],[AL,DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 2) (nx := n3_x3) (hintWords 32 102 [0x2840085e560a0113826]) n3_cfg n3_l3 n3_len3 rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 8 = n3_d4.length := by decide +kernel
def n3_d5 := [[CL,DB,EE,FK,GM],[CP,DB,EE,FK,GM],[DB,DJ,EE,FK,GM],[DB,DJ,EE,GM],[Z,DB,EE,FK],[DB,EE,FG,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5 : LevelN true n3_T 5 n3_d5 :=
  levelStep_fast (nl := 8) (nx := n3_x4) (hintWords 32 102 [0x8421081084210ec0900461425370842106900180600840300401100800002000c60064a000e0f1800000ce710080002c00806008421284211108200c6009421,0x31004000082180150801428021084215a950084212294409024]) n3_cfg n3_l4 n3_len4 rfl (by decide +kernel)
def n3_x5 := toC16 n3_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len5 : 6 = n3_d5.length := by decide +kernel
def n3_d6 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l6 : LevelN true n3_T 6 n3_d6 :=
  levelStep_fast (nl := 6) (nx := n3_x5) (hintWords 32 102 [0x190730c881bd838186302909528c6f2842e]) n3_cfg n3_l5 n3_len5 rfl (by decide +kernel)
def n3_x6 := toC16 n3_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len6 : 1 = n3_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 7 :=
  lowSearch n3_B n3_l6 (by decide +kernel)
def n4_T : Nat := 0x9898989898989898
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [8,16,0x80]
def n4_QM : List Nat := [1,2,4,32,64]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 31 3 5 32 0x421 0x7fff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := []
def n4_d1 := [[BE,DB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1 : LevelN true n4_T 1 n4_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 1 = n4_d1.length := by decide +kernel
def n4_d2 := [[DB,EE,GC],[BC,DB,EE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 1) (nx := n4_x1) (hintWords 2 512 [0]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 2 = n4_d2.length := by decide +kernel
def n4_d3 := [[DB,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3 : LevelN true n4_T 3 n4_d3 :=
  levelStep_fast (nl := 2) (nx := n4_x2) (hintWords 4 256 [0x6c]) n4_cfg n4_l2 n4_len2 rfl (by decide +kernel)
def n4_x3 := toC16 n4_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len3 : 1 = n4_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 :=
  lowSearch n4_B n4_l3 (by decide +kernel)
def n5_T : Nat := 0x8380838083808380
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n5_B n1_B n1_L (by decide +kernel)
def n5_Z : List SliceD := [(0xff00,4,[1,2,0],true)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n5_s0
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [0x80,0x100,0x200,0x8000]
def n5_QM : List Nat := [1,2,4,8,16,32,64,0x400,0x800,0x1000,0x2000,0x4000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [4,0,1,2,3]
def n5_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x924688]) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 1 = n5_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 :=
  lowSearch n5_B n5_l4 (by decide +kernel)
def n6_T : Nat := 0x6eee6eee6eee6eee
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s0 : SliceProp true n6_R n6_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n6_B n1_B n1_L (by decide +kernel)
def n6_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n6_s0
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n6_QM : List Nat := [1,16,0x100,0x1000,0x8000]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := [0,1,2,3,4]
def n6_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l4 : LevelN true n6_T 4 n6_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8c0440]) n6_cfg (LevelN_nil true n6_T 3) rfl rfl (by decide +kernel)
def n6_x4 := toC16 n6_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len4 : 1 = n6_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 5 :=
  lowSearch n6_B n6_l4 (by decide +kernel)
def n7_T : Nat := 0xeee2eee2eee2eee2
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n7_B n2_B n2_L (by decide +kernel)
def n7_Z : List SliceD := [(0xf0f,3,[3,0,1],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n7_s0
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n7_QM : List Nat := [1,4,8,16,0x100,0x1000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := [0]
def n7_d3 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)
def n8_T : Nat := 0x9890989098909890
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n8_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s1 : SliceProp true n8_R n8_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n8_B n4_B n4_L (by decide +kernel)
def n8_Z : List SliceD := [(0xff,4,[2,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n8_s0
  · exact n8_s1
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(1,0,2),(3,1,3)]),(1,[(1,0,2)]),(0,[(2,0,2)]),(1,[(3,1,2)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[],[0]],[4,7,11,12,15],[0,1,2,3,5,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [16,0x80,0x800,0x1000,0x8000]
def n8_QM : List Nat := [1,2,4,8,32,64,0x100,0x200,0x400,0x2000,0x4000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 7 7 2047 5 11 2048 0x100200400801 0x7fffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [0,1,3,2,4,5,6]
def n8_d3 := [[CL,FE,FK,GM],[DB,EE,FR,GM],[DB,DG,EE,GM],[CU,EE,FK,GM],[BE,DB,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3 : LevelN true n8_T 3 n8_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [3]) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 5 = n8_d3.length := by decide +kernel
def n8_d4 := [[CL,DB,EE,FK,GM],[DB,EE,FE,FK,GM],[AW,DB,EE,FK,GM],[CP,DB,EE,FK,GM],[DB,EE,FK,GC,GM],[AG,DB,EE,FK,GM],[BC,DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4 : LevelN true n8_T 4 n8_d4 :=
  levelStep_fast (nl := 5) (nx := n8_x3) (hintWords 16 128 [0x651001014bf21010e8017701]) n8_cfg n8_l3 n8_len3 rfl (by decide +kernel)
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 7 = n8_d4.length := by decide +kernel
def n8_d5 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l5 : LevelN true n8_T 5 n8_d5 :=
  levelStep_fast (nl := 7) (nx := n8_x4) (hintWords 32 102 [0x200000000000081b39440000020a316a82507]) n8_cfg n8_l4 n8_len4 rfl (by decide +kernel)
def n8_x5 := toC16 n8_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len5 : 1 = n8_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 6 :=
  lowSearch n8_B n8_l5 (by decide +kernel)
def n9_T : Nat := 0xaafcaafcaafcaafc
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n9_B n2_B n2_L (by decide +kernel)
def n9_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n9_s0
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n9_QM : List Nat := [1,2,0x100,0x400,0x1000,0x4000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := [0]
def n9_d3 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3 : LevelN true n9_T 3 n9_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n9_cfg (LevelN_nil true n9_T 2) rfl rfl (by decide +kernel)
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)
def n10_T : Nat := 0x1e1e1e1e1e1e1e1e
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,16]
def n10_QM : List Nat := [1,32,64,0x80]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 15 4 4 16 0x1111 0xffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := []
def n10_d1 := [[FE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l1 : LevelN true n10_T 1 n10_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n10_cfg (LevelN_nil true n10_T 0) rfl rfl (by decide +kernel)
def n10_x1 := toC16 n10_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len1 : 1 = n10_d1.length := by decide +kernel
def n10_d2 := [[DB,FE,FK],[FE,FK],[AW,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2 : LevelN true n10_T 2 n10_d2 :=
  levelStep_fast (nl := 1) (nx := n10_x1) (hintWords 2 512 [0]) n10_cfg n10_l1 n10_len1 rfl (by decide +kernel)
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 3 = n10_d2.length := by decide +kernel
def n10_d3 := [[DB,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3 : LevelN true n10_T 3 n10_d3 :=
  levelStep_fast (nl := 3) (nx := n10_x2) (hintWords 8 170 [0x5458]) n10_cfg n10_l2 n10_len2 rfl (by decide +kernel)
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 1 = n10_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 :=
  lowSearch n10_B n10_l3 (by decide +kernel)
def n11_T : Nat := 0x1efe1efe1efe1efe
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n11_B n1_B n1_L (by decide +kernel)
def n11_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n11_s0
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n11_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := [0,1,2]
def n11_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4 : LevelN true n11_T 4 n11_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n11_cfg (LevelN_nil true n11_T 3) rfl rfl (by decide +kernel)
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 1 = n11_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 5 :=
  lowSearch n11_B n11_l4 (by decide +kernel)
def n12_T : Nat := 0x2828282828282828
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [8,32]
def n12_QM : List Nat := [1,2,4,16,64,0x80]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 63 2 6 64 65 0xfff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := []
def n12_d1 := [[CL,CP],[AG,AW]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1 : LevelN true n12_T 1 n12_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 2 = n12_d1.length := by decide +kernel
def n12_d2 := [[CL,DB,FK],[AG,DB,EE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2 : LevelN true n12_T 2 n12_d2 :=
  levelStep_fast (nl := 2) (nx := n12_x1) (hintWords 2 512 [2]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 2 = n12_d2.length := by decide +kernel
def n12_d3 := [[DB,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3 : LevelN true n12_T 3 n12_d3 :=
  levelStep_fast (nl := 2) (nx := n12_x2) (hintWords 4 256 [0x6c]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)
def n13_T : Nat := 0x2a802a802a802a8
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n13_B n10_B n10_L (by decide +kernel)
def n13_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n13_s0
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[3,5,7,9],[0,1,2,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [8,32,0x80,0x200]
def n13_QM : List Nat := [1,2,4,16,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 4 4 4095 4 12 4096 0x1001001001 0xffffffffffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := [1,0,2,3]
def n13_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4 : LevelN true n13_T 4 n13_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x380555]) n13_cfg (LevelN_nil true n13_T 3) rfl rfl (by decide +kernel)
def n13_x4 := toC16 n13_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len4 : 1 = n13_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 5 :=
  lowSearch n13_B n13_l4 (by decide +kernel)
def n14_T : Nat := 0x2e2e2e2e2e2e2e2e
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,4,8,32]
def n14_QM : List Nat := [1,16,64,0x80]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 15 4 4 16 0x1111 0xffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d2 := [[DB,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 1) rfl rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 1 = n14_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 3 :=
  lowSearch n14_B n14_l2 (by decide +kernel)
def n15_T : Nat := 0x2ee02ee02ee02ee0
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n15_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n15_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n15_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s3 : SliceProp true n15_R n15_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n15_B n14_B n14_L (by decide +kernel)
def n15_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
  · exact n15_s3
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(1,[(0,0,2)]),(1,[(2,1,2),(2,0,3)]),(1,[(2,0,2)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[],[2]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x2000]
def n15_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [0,2,3,1,5,4,6]
def n15_d3 := [[DB,DM,EE,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [5]) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
def n15_d4 := [[DB,DJ,EE,FK,GM],[BC,DB,EE,FK,GM],[DB,EE,FG,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4 : LevelN true n15_T 4 n15_d4 :=
  levelStep_fast (nl := 1) (nx := n15_x3) (hintWords 16 128 [0x2683410]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 3 = n15_d4.length := by decide +kernel
def n15_d5 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5 : LevelN true n15_T 5 n15_d5 :=
  levelStep_fast (nl := 3) (nx := n15_x4) (hintWords 16 128 [0x2329b33a822703300220010000]) n15_cfg n15_l4 n15_len4 rfl (by decide +kernel)
def n15_x5 := toC16 n15_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len5 : 1 = n15_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 6 :=
  lowSearch n15_B n15_l5 (by decide +kernel)
def n16_T : Nat := 0x3aa03aa03aa03aa
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n16_B n14_B n14_L (by decide +kernel)
def n16_Z : List SliceD := [(0x3333,3,[0,3,2],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,32,0x80,0x100,0x200]
def n16_QM : List Nat := [1,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0]
def n16_d3 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3 : LevelN true n16_T 3 n16_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 4 :=
  lowSearch n16_B n16_l3 (by decide +kernel)
def n17_T : Nat := 0x3aafca803aafca8
def n17_R : List Nat := [0,1,2,3,4]
def n17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0x55555555,5,[3,1,2,4],false) :=
  mkSlice (w := 0) n17_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s1 : SliceProp true n17_R n17_T (0xaaaaaaaa,5,[1,2,4,3],false) :=
  mkSlice (w := 1) n17_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s2 : SliceProp true n17_R n17_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n17_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s3 : SliceProp true n17_R n17_T (0xc0c0c0c,3,[0,3,4],false) :=
  mkSlice (w := 2) n17_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s4 : SliceProp true n17_R n17_T (0x30303030,3,[0,3,4],false) :=
  mkSlice (w := 4) n17_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s5 : SliceProp true n17_R n17_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n17_B n16_B n16_L (by decide +kernel)
def n17_Z : List SliceD := [(0x55555555,5,[3,1,2,4],false),(0xaaaaaaaa,5,[1,2,4,3],false),(0x33333333,6,[0,3,2,4],false),(0xc0c0c0c,3,[0,3,4],false),(0x30303030,3,[0,3,4],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n17_s0
  · exact n17_s1
  · exact n17_s2
  · exact n17_s3
  · exact n17_s4
  · exact n17_s5
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(4,[]),(1,[]),(5,[]),(2,[]),(2,[(0,1,3)]),(2,[(3,1,3)])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[3,5,7,10,11,12,13,14,15,17,19,21,23,24,25],[0,1,2,4,6,8,9,16,18,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [8,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x1000000,0x2000000]
def n17_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x10000,0x40000,0x100000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 8 8 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [1,2,4,0,5,3,6,7]
def n17_d6 := [[DB,EE,FK,GM,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l6 : LevelN true n17_T 6 n17_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1e4ca428a26445154d36d2448000c029144a]) n17_cfg (LevelN_nil true n17_T 5) rfl rfl (by decide +kernel)
def n17_x6 := toC16 n17_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len6 : 1 = n17_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 7 :=
  lowSearch n17_B n17_l6 (by decide +kernel)
def n18_T : Nat := 0x8e8e8e8e8e8e8e8e
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,8,0x80]
def n18_QM : List Nat := [1,16,32,64]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 15 4 4 16 0x1111 0xffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := []
def n18_d3 := [[DB,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3 : LevelN true n18_T 3 n18_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)
def n19_T : Nat := 0x88fa88fa88fa88fa
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n19_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := []
def n19_d3 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3 : LevelN true n19_T 3 n19_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)
def n20_T : Nat := 0x28fc28fc28fc28fc
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n20_B n1_B n1_L (by decide +kernel)
def n20_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[2,3,4,5,6,7,11,13],[0,1,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,8,16,32,64,0x80,0x800,0x2000]
def n20_QM : List Nat := [1,2,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [0]
def n20_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4 : LevelN true n20_T 4 n20_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 1 = n20_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 :=
  lowSearch n20_B n20_l4 (by decide +kernel)
def n21_T : Nat := 0xa8aca8aca8aca8ac
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,32,0x80,0x800,0x2000,0x8000]
def n21_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := []
def n21_d3 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3 : LevelN true n21_T 3 n21_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)
def n22_T : Nat := 0xa8eea8eea8eea8ee
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n22_B n18_B n18_L (by decide +kernel)
def n22_Z : List SliceD := [(0xf0f,4,[0,1,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[1,2,3,5,6,7,11,13,15],[0,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,32,64,0x80,0x800,0x2000,0x8000]
def n22_QM : List Nat := [1,16,0x100,0x200,0x400,0x1000,0x4000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 127 9 7 128 0x102040810204081 0x7fffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0]
def n22_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)
def n23_T : Nat := 0x1ff01ff01ff01ff0
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,12,13),(1,12,14),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n23_B n1_B n1_L (by decide +kernel)
def n23_Z : List SliceD := [(0x5555,4,[2,3,1],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[4,5,6,7,8,9,10,11,12],[0,1,2,3,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000]
def n23_QM : List Nat := [1,2,4,8,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0,1,2,3,4]
def n23_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4 : LevelN true n23_T 4 n23_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)
def n24_T : Nat := 0x88b088b088b088b0
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n24_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s1 : SliceProp true n24_R n24_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n24_B n14_B n14_L (by decide +kernel)
def n24_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0xf0f0,3,[3,1,0],true)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n24_s0
  · exact n24_s1
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [16,32,0x80,0x800,0x8000]
def n24_QM : List Nat := [1,2,4,8,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,1]
def n24_d3 := [[CL,EE,FK,GM],[AA,DB,EE,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3 : LevelN true n24_T 3 n24_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 2 = n24_d3.length := by decide +kernel
def n24_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 2) (nx := n24_x3) (hintWords 4 256 [0xd2]) n24_cfg n24_l3 n24_len3 rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 :=
  lowSearch n24_B n24_l4 (by decide +kernel)
def n25_T : Nat := 0x1bfbfb001bfbfb00
def n25_R : List Nat := [0,1,2,3,4]
def n25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,10,14),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0x55555555,5,[2,3,4,1],false) :=
  mkSlice (w := 0) n25_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0x22222222,4,[3,4,2],false) :=
  mkSlice (w := 1) n25_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s2 : SliceProp true n25_R n25_T (0x33333333,5,[3,4,0,2],false) :=
  mkSlice (w := 0) n25_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s3 : SliceProp true n25_R n25_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n25_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s4 : SliceProp true n25_R n25_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n25_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s5 : SliceProp true n25_R n25_T (0xff00ff00,5,[4,2,1,0],true) :=
  mkSlice (w := 8) n25_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s6 : SliceProp true n25_R n25_T (0xffff0000,5,[3,2,1,0],true) :=
  mkSlice (w := 16) n25_B n24_B n24_L (by decide +kernel)
def n25_Z : List SliceD := [(0x55555555,5,[2,3,4,1],false),(0x22222222,4,[3,4,2],false),(0x33333333,5,[3,4,0,2],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,5,[4,2,1,0],true),(0xffff0000,5,[3,2,1,0],true)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n25_s0
  · exact n25_s1
  · exact n25_s2
  · exact n25_s3
  · exact n25_s4
  · exact n25_s5
  · exact n25_s6
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(4,[]),(5,[]),(1,[]),(3,[]),(1,[(0,0,2)]),(4,[(3,0,1)]),(5,[(2,2,3)]),(6,[(2,2,3)]),(6,[]),(3,[(0,1,2)]),(2,[(0,0,3)]),(5,[(0,0,1)]),(6,[(0,0,1)]),(3,[(0,2,3)]),(5,[(3,0,1)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[],[3]],[8,9,11,12,13,14,15,16,17,19,20,21,22,23,24,25,27,28],[0,1,2,3,4,5,6,7,10,18,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x10000000]
def n25_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x400,0x40000,0x4000000,0x20000000,0x40000000,0x80000000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 17 17 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [0,1,2,4,3,5,10,8,7,6,13,9,12,16,11,14,15]
def n25_d5 := [[CC,DB,FG,FK,GM,HU],[CC,DB,FK,GK,GM,HU],[DB,EE,FF,FK,GM,HU],[AO,DB,EE,FK,GM,HU],[DB,EE,FG,FI,GM,HU],[AB,DB,EE,FK,GM,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5 : LevelN true n25_T 5 n25_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [0x4025011a31350401880]) n25_cfg (LevelN_nil true n25_T 4) rfl rfl (by decide +kernel)
def n25_x5 := toC16 n25_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len5 : 6 = n25_d5.length := by decide +kernel
def n25_d6 := [[CC,DB,FK,GM,HU],[DB,EE,FG,FK,GM,HU],[DB,EE,FK,GK,GM,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6 : LevelN true n25_T 6 n25_d6 :=
  levelStep_fast (nl := 6) (nx := n25_x5) (hintWords 32 102 [0x6a18c6318d42b0a6509424010127b862a88621694a988421b1850942611004045684a24749ee741e240000001000000040000000421084210842108020]) n25_cfg n25_l5 n25_len5 rfl (by decide +kernel)
def n25_x6 := toC16 n25_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len6 : 3 = n25_d6.length := by decide +kernel
def n25_d7 := [[DB,EE,FK,GM,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l7 : LevelN true n25_T 7 n25_d7 :=
  levelStep_fast (nl := 3) (nx := n25_x6) (hintWords 32 102 [0x6a1cc4a15443148a1504a1184a11048020080200801022101480]) n25_cfg n25_l6 n25_len6 rfl (by decide +kernel)
def n25_x7 := toC16 n25_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len7 : 1 = n25_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 8 :=
  lowSearch n25_B n25_l7 (by decide +kernel)
def n26_T : Nat := 0x1a1a1a1a1a1a1a1a
def n26_R : List Nat := [0,1,2]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,8,16]
def n26_QM : List Nat := [1,4,32,64,0x80]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 31 3 5 32 0x421 0x7fff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := []
def n26_d1 := [[DB,DG],[EV,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l1 : LevelN true n26_T 1 n26_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n26_cfg (LevelN_nil true n26_T 0) rfl rfl (by decide +kernel)
def n26_x1 := toC16 n26_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len1 : 2 = n26_d1.length := by decide +kernel
def n26_d2 := [[DB,FE,FK],[CC,DB,FK],[DB,DJ,FK],[BC,DB,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l2 : LevelN true n26_T 2 n26_d2 :=
  levelStep_fast (nl := 2) (nx := n26_x1) (hintWords 2 512 [2]) n26_cfg n26_l1 n26_len1 rfl (by decide +kernel)
def n26_x2 := toC16 n26_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len2 : 4 = n26_d2.length := by decide +kernel
def n26_d3 := [[DB,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3 : LevelN true n26_T 3 n26_d3 :=
  levelStep_fast (nl := 4) (nx := n26_x2) (hintWords 4 256 [0xe4]) n26_cfg n26_l2 n26_len2 rfl (by decide +kernel)
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 :=
  lowSearch n26_B n26_l3 (by decide +kernel)
def n27_T : Nat := 0x1afa1afa1afa1afa
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n27_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n27_B n14_B n14_L (by decide +kernel)
def n27_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n27_s0
  · exact n27_s1
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x800,0x1000]
def n27_QM : List Nat := [1,4,0x100,0x400,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0,1,2,3]
def n27_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4 : LevelN true n27_T 4 n27_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe114]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)
def n28_T : Nat := 0x88b288b288b288b2
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xaaaa,4,[3,2,1],true) :=
  mkSlice (w := 1) n28_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n28_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s2 : SliceProp true n28_R n28_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n28_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s3 : SliceProp true n28_R n28_T (0xff,4,[0,2,1],false) :=
  mkSlice (w := 0) n28_B n18_B n18_L (by decide +kernel)
def n28_Z : List SliceD := [(0xaaaa,4,[3,2,1],true),(0xf0f,4,[0,1,3],false),(0xf0f0,3,[3,1,0],true),(0xff,4,[0,2,1],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n28_s0
  · exact n28_s1
  · exact n28_s2
  · exact n28_s3
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(1,[(2,0,1)]),(1,[(2,0,2)]),(0,[(3,0,1)]),(0,[(1,0,1)]),(1,[(0,0,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[1,4,5,7,11,15],[0,2,3,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,16,32,0x80,0x800,0x8000]
def n28_QM : List Nat := [1,4,8,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 12 12 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,1,3,2,9,10,4,6,8,11,7,5]
def n28_d2 := [[DB,ES,GV],[CN,GV,HG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l2 : LevelN true n28_T 2 n28_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n28_cfg (LevelN_nil true n28_T 1) rfl rfl (by decide +kernel)
def n28_x2 := toC16 n28_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len2 : 2 = n28_d2.length := by decide +kernel
def n28_d3 := [[CL,EE,FR,GM],[DB,EE,GS,HG],[Y,CL,FK,GV],[Y,AA,CL,EE],[CL,DB,GV,HG],[AC,DB,EE,GM],[AW,DB,GV,HG],[DB,EE,ES,GM],[BB,DB,EE,GM],[DB,EE,FK,GT],[DB,DT,FK,GV],[DB,DT,GV,HG],[BH,DB,GV,HG],[CN,EE,FK,GM],[CN,EE,GM,HG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3 : LevelN true n28_T 3 n28_d3 :=
  levelStep_fast (nl := 2) (nx := n28_x2) (hintWords 16 128 [0xddcc]) n28_cfg n28_l2 n28_len2 rfl (by decide +kernel)
def n28_x3 := toC16 n28_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len3 : 15 = n28_d3.length := by decide +kernel
def n28_d4 := [[AW,CL,EE,FK,GM],[DB,EE,FK,GM,GS],[X,DB,EE,FK,GM],[AG,CL,EE,FK,GM],[Y,CL,EE,FK,GM],[CL,DB,FK,GM,GV],[Z,CL,DB,FK,GM],[CL,DB,EE,GM,HG],[AA,CL,DB,EE,GM],[AW,DB,EE,FR,GM],[DB,EE,FR,GM],[AW,DB,EE,EQ,GM],[DB,EE,FK,GM,GQ],[V,DB,EE,FK,GM],[AW,DB,FK,GM,GV],[Z,AW,DB,FK,GM],[AW,DB,EE,GM,HG],[AA,AW,DB,EE,GM],[DB,EE,EL,FK,GM],[DB,DN,EE,FK,GM],[DB,EE,FK,GM,GO],[DB,EE,EJ,FK,GM],[DB,DR,EE,FK,GM],[Y,DB,EE,FK,GV],[Y,AA,DB,EE],[CU,DB,EE,FK,GM],[AD,DB,EE,FK,GM],[CT,DB,EE,FK,GM],[DB,EE,FK,GM,GP],[CX,DB,EE,FK,GM],[Z,DB,EE,FK,GV],[DB,EE,FK,GV,HG],[DB,EE,GV,HG],[CW,DB,EE,FK,GM],[CY,DB,EE,FK,GM],[DB,DT,EE,FK,GM],[BH,DB,EE,FK,GM],[CY,DB,EE,GM,HG],[DB,DT,EE,GM,HG],[BH,DB,EE,GM,HG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4 : LevelN true n28_T 4 n28_d4 :=
  levelStep_fast (nl := 15) (nx := n28_x3) (hintWords 32 102 [0xc0c3a55c2358000c8ac302c0018063c5c2194063b0020000297a1210812e1086008401a8063a4a609082300c0088000330ac7c02d0860e7b8241b580]) n28_cfg n28_l3 n28_len3 rfl (by decide +kernel)
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 40 = n28_d4.length := by decide +kernel
def n28_d5 := [[CL,DB,EE,FK,GM],[AW,DB,EE,FK,GM],[AG,DB,EE,FK,GM],[Y,DB,EE,FK,GM],[DB,EE,FK,GJ,GM],[AK,DB,EE,FK,GM],[DB,EE,FK,GM,GV],[Z,DB,EE,FK,GM],[DB,EE,FK,GM,HG],[DB,EE,GM,HG],[AA,DB,EE,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5 : LevelN true n28_T 5 n28_d5 :=
  levelStep_fast (nl := 40) (nx := n28_x4) (hintWords 64 85 [0x20c000389984e0410c00c000200008f0408000007c078008075c6da1c708208c0596010c35c058054308208c5134911044023c208c08204e3410c000308208c,0x106d0823aa0400c00c106c06b04106a0410990a98c16910c0003000180040a000000c09c00800260010c00000030000030800250039012010418c1042042401,0x104125d2540430430c30c32490c3041cc003204106c04128003104104129c293001000003040040c0002f06b0c000308002e280003041041a816d206a0c0003,0x1041041901]) n28_cfg n28_l4 n28_len4 rfl (by decide +kernel)
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 11 = n28_d5.length := by decide +kernel
def n28_d6 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l6 : LevelN true n28_T 6 n28_d6 :=
  levelStep_fast (nl := 11) (nx := n28_x5) (hintWords 32 102 [0x361d6810ce411c6030bc41138431344c]) n28_cfg n28_l5 n28_len5 rfl (by decide +kernel)
def n28_x6 := toC16 n28_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len6 : 1 = n28_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 7 :=
  lowSearch n28_B n28_l6 (by decide +kernel)
def n29_T : Nat := 0xaadcaadcaadcaadc
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n29_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s1 : SliceProp true n29_R n29_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n29_B n2_B n2_L (by decide +kernel)
def n29_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n29_s0
  · exact n29_s1
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(0,[]),(0,[(1,1,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[2,3,4,6,7,9,11,13,15],[0,1,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [4,8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def n29_QM : List Nat := [1,2,32,0x100,0x400,0x1000,0x4000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [1,2,0,3]
def n29_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x7a64]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)
def n30_T : Nat := 0x8888b3b08888b3b0
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n30_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xf0f0f0f,5,[0,1,4,3],false) :=
  mkSlice (w := 0) n30_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0xf000f0,3,[4,1,0],true) :=
  mkSlice (w := 4) n30_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s3 : SliceProp true n30_R n30_T (0xff00ff,5,[0,1,2,4],false) :=
  mkSlice (w := 0) n30_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s4 : SliceProp true n30_R n30_T (0xff00ff00,5,[4,2,1,0],true) :=
  mkSlice (w := 8) n30_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s5 : SliceProp true n30_R n30_T (0xffff,4,[2,0,3,1],false) :=
  mkSlice (w := 0) n30_B n19_B n19_L (by decide +kernel)
def n30_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f,5,[0,1,4,3],false),(0xf000f0,3,[4,1,0],true),(0xff00ff,5,[0,1,2,4],false),(0xff00ff00,5,[4,2,1,0],true),(0xffff,4,[2,0,3,1],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
  · exact n30_s3
  · exact n30_s4
  · exact n30_s5
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(5,[]),(4,[(0,2,3)]),(3,[(0,0,1)]),(1,[(0,0,1)]),(1,[]),(4,[]),(3,[]),(0,[(1,1,3)]),(4,[(1,0,1)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[4,5,7,8,9,12,13,15,19,23,27,31],[0,1,2,3,6,10,11,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [16,32,0x80,0x100,0x200,0x1000,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def n30_QM : List Nat := [1,2,4,8,64,0x400,0x800,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 11 11 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [1,0,2,7,6,3,4,5,8,9,10]
def n30_d3 := [[CL,GM,HY,IB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3 : LevelN true n30_T 3 n30_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
def n30_d4 := [[CL,FK,GM,HU,HY],[I,CL,FK,GM,HU],[CL,EE,GM,HU,IB],[DA,EE,FK,GM,HU],[DB,EE,GM,HY,IB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4 : LevelN true n30_T 4 n30_d4 :=
  levelStep_fast (nl := 1) (nx := n30_x3) (hintWords 16 128 [0xbbb]) n30_cfg n30_l3 n30_len3 rfl (by decide +kernel)
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 5 = n30_d4.length := by decide +kernel
def n30_d5 := [[CL,EE,FK,GM,HU],[DB,EE,FK,GM,HU,HY],[I,DB,EE,FK,GM,HU],[DB,EE,GM,HU,IB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5 : LevelN true n30_T 5 n30_d5 :=
  levelStep_fast (nl := 5) (nx := n30_x4) (hintWords 16 128 [0x1211222f1a119dc1717f0eb435d55cb434300]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_x5 := toC16 n30_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len5 : 4 = n30_d5.length := by decide +kernel
def n30_d6 := [[DB,EE,FK,GM,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l6 : LevelN true n30_T 6 n30_d6 :=
  levelStep_fast (nl := 4) (nx := n30_x5) (hintWords 16 128 [0x281772266e126116112dc281777161162002100101100000b0]) n30_cfg n30_l5 n30_len5 rfl (by decide +kernel)
def n30_x6 := toC16 n30_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len6 : 1 = n30_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 7 :=
  lowSearch n30_B n30_l6 (by decide +kernel)
def n31_T : Nat := 0xeee0eee2eee0eee2
def n31_R : List Nat := [0,1,2,3,4]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xffff,4,[0,1,2,3],false) :=
  mkSlice (w := 0) n31_B n7_B n7_L (by decide +kernel)
def n31_Z : List SliceD := [(0xffff,4,[0,1,2,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n31_s0
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,2,3)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,5,6,7,9,10,11,13,14,15,21,22,23,25,26,27,29,30,31],[0,2,3,4,8,12,16,17,18,19,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n31_QM : List Nat := [1,4,8,16,0x100,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x1000000,0x10000000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 1 1 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0]
def n31_d4 := [[DB,EE,FK,GM,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4 : LevelN true n31_T 4 n31_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)
def n32_T : Nat := 0x357fcfc0357fcfc
def n32_R : List Nat := [0,1,2,3,4]
def n32_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,18,26),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x55555555,5,[1,2,4,3],false) :=
  mkSlice (w := 0) n32_B n11_B n11_L (by decide +kernel)
def n32_Z : List SliceD := [(0x55555555,5,[1,2,4,3],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n32_s0
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[2,3,4,5,6,7,10,11,12,13,14,15,16,17,18,20,22,24,25],[0,1,8,9,19,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000]
def n32_QM : List Nat := [1,2,0x100,0x200,0x80000,0x200000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 6 6 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [0,1,2,3,4,5]
def n32_d5 := [[DB,EE,FK,GM,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5 : LevelN true n32_T 5 n32_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x2c689200000]) n32_cfg (LevelN_nil true n32_T 4) rfl rfl (by decide +kernel)
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 1 = n32_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 6 :=
  lowSearch n32_B n32_l5 (by decide +kernel)
def n33_T : Nat := 0x3e3e3e3e3e3e3e3e
def n33_R : List Nat := [0,1,2]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := []
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by simp [n33_Z]
def n33_C : List (Nat × List (Nat × Nat × Nat)) := []
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,4,8,16,32]
def n33_QM : List Nat := [1,64,0x80]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 0 0 7 5 3 8 0x1249 0x7fff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := []
def n33_d1 := [[EE,FR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l1 : LevelN true n33_T 1 n33_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n33_cfg (LevelN_nil true n33_T 0) rfl rfl (by decide +kernel)
def n33_x1 := toC16 n33_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len1 : 1 = n33_d1.length := by decide +kernel
def n33_d2 := [[EE,FE,FK],[AG,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l2 : LevelN true n33_T 2 n33_d2 :=
  levelStep_fast (nl := 1) (nx := n33_x1) (hintWords 2 512 [1]) n33_cfg n33_l1 n33_len1 rfl (by decide +kernel)
def n33_x2 := toC16 n33_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len2 : 2 = n33_d2.length := by decide +kernel
def n33_d3 := [[DB,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3 : LevelN true n33_T 3 n33_d3 :=
  levelStep_fast (nl := 2) (nx := n33_x2) (hintWords 4 256 [0x6c]) n33_cfg n33_l2 n33_len2 rfl (by decide +kernel)
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 1 = n33_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 4 :=
  lowSearch n33_B n33_l3 (by decide +kernel)
def n34_T : Nat := 0x2c2c2c2c2c2c2c2c
def n34_R : List Nat := [0,1,2]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,32]
def n34_QM : List Nat := [1,2,16,64,0x80]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 31 3 5 32 0x421 0x7fff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := []
def n34_d1 := [[EE,EU],[ER,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l1 : LevelN true n34_T 1 n34_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n34_cfg (LevelN_nil true n34_T 0) rfl rfl (by decide +kernel)
def n34_x1 := toC16 n34_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len1 : 2 = n34_d1.length := by decide +kernel
def n34_d2 := [[EE,FE,FK],[AW,EE,FK],[CP,EE,FK],[CE,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l2 : LevelN true n34_T 2 n34_d2 :=
  levelStep_fast (nl := 2) (nx := n34_x1) (hintWords 2 512 [2]) n34_cfg n34_l1 n34_len1 rfl (by decide +kernel)
def n34_x2 := toC16 n34_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len2 : 4 = n34_d2.length := by decide +kernel
def n34_d3 := [[DB,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3 : LevelN true n34_T 3 n34_d3 :=
  levelStep_fast (nl := 4) (nx := n34_x2) (hintWords 4 256 [0xe4]) n34_cfg n34_l2 n34_len2 rfl (by decide +kernel)
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)
def n35_T : Nat := 0x2ef02ef02ef02ef0
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n35_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n35_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n35_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s3 : SliceProp true n35_R n35_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n35_B n14_B n14_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],false),(0x3333,3,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
  · exact n35_s3
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(1,0,1)]),(1,[(2,0,2)]),(0,[(3,0,2),(1,1,3)]),(1,[(2,1,2),(2,0,3)]),(1,[(2,1,2)]),(0,[(3,0,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800,0x2000]
def n35_QM : List Nat := [1,2,4,8,0x100,0x1000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0,2,1,3,6,7,8,9,4,5]
def n35_d3 := [[DB,EE,FS,GM],[DB,DM,EE,GM],[BF,DB,FS,GM],[BF,DB,DM,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xfbe]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 4 = n35_d3.length := by decide +kernel
def n35_d4 := [[DB,EE,FK,GJ,GM],[BC,DB,EE,FK,GM],[DB,DP,FK,GM],[BF,DB,EE,FK,GM],[BF,DB,FK,GM],[DB,EE,FG,FK,GM],[AM,DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4 : LevelN true n35_T 4 n35_d4 :=
  levelStep_fast (nl := 4) (nx := n35_x3) (hintWords 16 128 [0x1100dc89098ba2310110054]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 7 = n35_d4.length := by decide +kernel
def n35_d5 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5 : LevelN true n35_T 5 n35_d5 :=
  levelStep_fast (nl := 7) (nx := n35_x4) (hintWords 32 102 [0x2010bdcd005805814010821188421080310840]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)
def n36_T : Nat := 0x7ac07ac07ac07ac
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n36_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n36_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xcccc,3,[3,2,0],true) :=
  mkSlice (w := 2) n36_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xf0f,4,[1,3,0],false) :=
  mkSlice (w := 0) n36_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s4 : SliceProp true n36_R n36_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n36_B n2_B n2_L (by decide +kernel)
def n36_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,3,[3,2,0],true),(0xf0f,4,[1,3,0],false),(0xff,3,[0,1,2],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
  · exact n36_s4
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(4,[]),(1,[]),(3,[(0,1,2)]),(1,[(2,0,1)]),(0,[(1,0,1)]),(3,[(0,0,2)]),(1,[(0,0,2)]),(3,[(2,0,2)]),(0,[(2,0,1)]),(3,[(2,1,2)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[2,3,5,7,8,9,10],[0,1,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [4,8,32,0x80,0x100,0x200,0x400]
def n36_QM : List Nat := [1,2,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 13 13 511 7 9 512 0x40201008040201 0x7fffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [0,1,3,2,4,7,5,8,11,6,9,10,12]
def n36_d3 := [[DB,FZ,GJ,GM],[DB,FO,GJ,GM],[CU,FY,GJ,GM],[AD,CU,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3 : LevelN true n36_T 3 n36_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [7]) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 4 = n36_d3.length := by decide +kernel
def n36_d4 := [[DB,EE,FK,FR,GM],[DB,EE,FK,GM,GQ],[DB,EE,FK,GM,GO],[Q,DB,EE,FK,GM],[Y,AG,EE,FK,GM],[DB,EE,FK,FZ,GM],[CV,DB,FK,GJ,GM],[AK,CV,DB,FK,GM],[CV,DB,EE,FK,GV],[CV,DB,EE,FK,HG],[DB,EE,FK,FO,GM],[Y,DB,FK,GJ,GM],[Y,AK,DB,FK,GM],[Y,DB,EE,FK,GV],[Y,BF,DB,EE,FK],[Y,DB,EE,FK,HG],[Y,AM,DB,EE,FK],[CU,DB,EE,FK,GM],[CU,EE,FK,GM],[AD,DB,EE,FK,GM],[CU,DB,FK,GJ,GM],[CU,FK,GJ,GM],[CF,FK,GJ,GM],[DB,FK,GD,GJ,GM],[AD,DB,FK,GJ,GM],[CX,DB,EE,FK,GM],[AP,DB,EE,FK,GM],[CO,DB,EE,FK,GM],[CO,EE,FK,GM],[DB,EE,FK,FS,GM],[CY,DB,EE,FK,GM],[CY,EE,FK,GM,HG],[CY,EE,FK,GM],[CH,EE,FK,GM,HG],[CQ,DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4 : LevelN true n36_T 4 n36_d4 :=
  levelStep_fast (nl := 4) (nx := n36_x3) (hintWords 32 102 [0xa52b020180c000600028e701cea8000801d0f3a0e138120401093810738022308e1738450b5a519420]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 35 = n36_d4.length := by decide +kernel
def n36_d5 := [[AW,DB,EE,FK,GM],[AG,DB,EE,FK,GM],[CV,DB,EE,FK,GM],[Y,DB,EE,FK,GM],[DB,EE,FK,GJ,GM],[DB,FK,GJ,GM],[AK,DB,FK,GM],[DB,EE,FK,GM,GV],[BF,DB,EE,FK,GM],[DB,EE,FK,GM,HG],[AM,DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5 : LevelN true n36_T 5 n36_d5 :=
  levelStep_fast (nl := 35) (nx := n36_x4) (hintZip n36_h 262 (hintWords 16 128 [0x1115110d020104040004101030300d0d155004dddddd2332d339331dd14004222d2ddd2223662212d240023211d311312dd2134004114040030020d010d00030,0xd222124002d232112221210404113d3d3ddddd200040d22010d000dd00330004d00100002040300ddd0411118d8d1111444414148840d0d11114115d5dd500dd,0x212211]) (hintWords 64 85 [0x76fb90b6cadc59baa9a2799a5595259184e38a181f79d71b69961141759551349140f38d])) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 11 = n36_d5.length := by decide +kernel
def n36_d6 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6 : LevelN true n36_T 6 n36_d6 :=
  levelStep_fast (nl := 11) (nx := n36_x5) (hintWords 32 102 [0x2e1b06a4a103324a211404f0b84113444]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_x6 := toC16 n36_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len6 : 1 = n36_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 7 :=
  lowSearch n36_B n36_l6 (by decide +kernel)
def n37_T : Nat := 0x3affcac03affcac
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x55555555,7,[3,1,2,4],false) :=
  mkSlice (w := 0) n37_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xaaaaaaaa,5,[1,2,4,3],false) :=
  mkSlice (w := 1) n37_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0x33333333,6,[0,3,4,2],false) :=
  mkSlice (w := 0) n37_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0x5050505,4,[1,4,3],false) :=
  mkSlice (w := 0) n37_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s4 : SliceProp true n37_R n37_T (0x55005500,4,[1,2,4],false) :=
  mkSlice (w := 8) n37_B n10_B n10_L (by decide +kernel)
def n37_Z : List SliceD := [(0x55555555,7,[3,1,2,4],false),(0xaaaaaaaa,5,[1,2,4,3],false),(0x33333333,6,[0,3,4,2],false),(0x5050505,4,[1,4,3],false),(0x55005500,4,[1,2,4],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
  · exact n37_s4
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(3,[]),(0,[]),(2,[]),(0,[(1,1,2)]),(4,[]),(0,[(2,0,2)]),(0,[(1,2,3)]),(0,[(3,2,3)]),(0,[(0,0,3)]),(0,[(2,0,3)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[2,3,5,7,10,11,12,13,14,15,16,17,18,19,21,23,24,25],[0,1,4,6,8,9,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [4,8,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000,0x1000000,0x2000000]
def n37_QM : List Nat := [1,2,16,64,0x100,0x200,0x100000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 11 11 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [1,3,0,2,5,4,6,7,8,9,10]
def n37_d7 := [[DB,EE,FK,GM,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7 : LevelN true n37_T 7 n37_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x5a59817161513333333313343101010212012010210101]) n37_cfg (LevelN_nil true n37_T 6) rfl rfl (by decide +kernel)
def n37_x7 := toC16 n37_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len7 : 1 = n37_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 8 :=
  lowSearch n37_B n37_l7 (by decide +kernel)
def n38_T : Nat := 0x6a6a6a6a6a6a6a6a
def n38_R : List Nat := [0,1,2]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,32,64]
def n38_QM : List Nat := [1,4,16,0x80]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 15 4 4 16 0x1111 0xffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := []
def n38_d1 := [[DB,DJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l1 : LevelN true n38_T 1 n38_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n38_cfg (LevelN_nil true n38_T 0) rfl rfl (by decide +kernel)
def n38_x1 := toC16 n38_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len1 : 1 = n38_d1.length := by decide +kernel
def n38_d2 := [[DB,DJ,EE],[DB,DJ],[AK,DB,EE]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l2 : LevelN true n38_T 2 n38_d2 :=
  levelStep_fast (nl := 1) (nx := n38_x1) (hintWords 2 512 [0]) n38_cfg n38_l1 n38_len1 rfl (by decide +kernel)
def n38_x2 := toC16 n38_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len2 : 3 = n38_d2.length := by decide +kernel
def n38_d3 := [[DB,EE,FK]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3 : LevelN true n38_T 3 n38_d3 :=
  levelStep_fast (nl := 3) (nx := n38_x2) (hintWords 8 170 [0x5458]) n38_cfg n38_l2 n38_len2 rfl (by decide +kernel)
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 4 :=
  lowSearch n38_B n38_l3 (by decide +kernel)
def n39_T : Nat := 0x3cdc3cdc3cdc3cdc
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n39_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n39_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0xf0f0,4,[1,3,0],true) :=
  mkSlice (w := 4) n39_B n4_B n4_L (by decide +kernel)
def n39_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[1,3,0],true)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)]),(0,[(2,0,2),(2,1,3)]),(0,[(2,0,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[]],[2,3,4,6,7,10,11,12,13],[0,1,5,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [4,8,16,64,0x80,0x400,0x800,0x1000,0x2000]
def n39_QM : List Nat := [1,2,32,0x100,0x200,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,2,1,4,3,5]
def n39_d3 := [[DB,EE,FH,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3 : LevelN true n39_T 3 n39_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
def n39_d4 := [[DB,DP,EE,FK,GM],[DB,EE,FK,GM,GV],[Z,DB,EE,FK,GM],[BF,DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4 : LevelN true n39_T 4 n39_d4 :=
  levelStep_fast (nl := 1) (nx := n39_x3) (hintWords 8 170 [0x6e4082c1]) n39_cfg n39_l3 n39_len3 rfl (by decide +kernel)
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 4 = n39_d4.length := by decide +kernel
def n39_d5 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5 : LevelN true n39_T 5 n39_d5 :=
  levelStep_fast (nl := 4) (nx := n39_x4) (hintWords 16 128 [0x22222298762222000100200000000100]) n39_cfg n39_l4 n39_len4 rfl (by decide +kernel)
def n39_x5 := toC16 n39_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len5 : 1 = n39_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 6 :=
  lowSearch n39_B n39_l5 (by decide +kernel)
def n40_T : Nat := 0x3efe3efe3efe3efe
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n40_B n1_B n1_L (by decide +kernel)
def n40_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n40_QM : List Nat := [1,0x100,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 5 5 15 12 4 16 0x111111111111 0xffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,1,2,3,4]
def n40_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4 : LevelN true n40_T 4 n40_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)
def n41_T : Nat := 0x1ef21ef21ef21ef2
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n41_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n41_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n41_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s3 : SliceProp true n41_R n41_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n41_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s4 : SliceProp true n41_R n41_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n41_B n10_B n10_L (by decide +kernel)
def n41_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,4,[0,2,3],false),(0xf0f,3,[3,0,1],false),(0xff00,4,[0,1,2],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
  · exact n41_s3
  · exact n41_s4
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(4,[]),(1,[(1,0,2)]),(2,[(2,1,2)]),(4,[(1,0,1)]),(2,[(0,1,2)]),(0,[]),(4,[(2,0,1)]),(0,[(3,1,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[1,4,5,6,7,9,10,11,12],[0,2,3,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n41_QM : List Nat := [1,4,8,0x100,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 11 11 127 9 7 128 0x102040810204081 0x7fffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [0,1,2,8,3,7,4,6,9,5,10]
def n41_d2 := [[EW,FK,GJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2 : LevelN true n41_T 2 n41_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n41_cfg (LevelN_nil true n41_T 1) rfl rfl (by decide +kernel)
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 1 = n41_d2.length := by decide +kernel
def n41_d3 := [[FE,FK,GD,GJ],[AD,FE,FK,GJ],[FE,FK,GE,GM],[EN,FE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3 : LevelN true n41_T 3 n41_d3 :=
  levelStep_fast (nl := 1) (nx := n41_x2) (hintWords 16 128 [0xb5]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 4 = n41_d3.length := by decide +kernel
def n41_d4 := [[FE,FK,GJ,GM],[EE,FE,FG,FK,GM],[AM,EE,FE,FK,GM],[AW,BF,FK,GM],[AW,EE,FG,FK,GM],[AM,AW,EE,FK,GM],[BF,DB,FK,GJ,GM],[DB,EE,FK,GD,GJ],[DB,EE,FK,GD,GM],[DB,EE,FK,GD],[AD,DB,EE,FK,GJ],[AF,DB,EE,FK,GM],[DB,EE,EM,FK,GM],[DB,EE,FK,FS,GM],[DB,EE,FK,GE,GM],[DB,EE,EN,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4 : LevelN true n41_T 4 n41_d4 :=
  levelStep_fast (nl := 4) (nx := n41_x3) (hintWords 16 128 [0xe7d7c7775b1700a9220e70d66c6b00444444]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 16 = n41_d4.length := by decide +kernel
def n41_d5 := [[EE,FE,FK,GM],[AW,EE,FK,GM],[DB,EE,FK,GJ,GM],[BC,DB,EE,FK,GM],[BF,DB,EE,FK,GM],[DB,EE,FG,FK,GM],[AM,DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5 : LevelN true n41_T 5 n41_d5 :=
  levelStep_fast (nl := 16) (nx := n41_x4) (hintWords 32 102 [0x42404010801708c21080280883618ea3a4e400440108401009024000b012094bdc0000000000042528421080080d31982108421084210000300000016000800,0x611860d0846305b4040848084611842139c20c8428105ec00060045c050000006d808068]) n41_cfg n41_l4 n41_len4 rfl (by decide +kernel)
def n41_x5 := toC16 n41_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len5 : 7 = n41_d5.length := by decide +kernel
def n41_d6 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6 : LevelN true n41_T 6 n41_d6 :=
  levelStep_fast (nl := 7) (nx := n41_x5) (hintWords 32 102 [0x2231c1e0181c068043120481200c42c40]) n41_cfg n41_l5 n41_len5 rfl (by decide +kernel)
def n41_x6 := toC16 n41_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len6 : 1 = n41_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 7 :=
  lowSearch n41_B n41_l6 (by decide +kernel)
def n42_T : Nat := 0x1ef01ef01ef01ef0
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n42_B n10_B n10_L (by decide +kernel)
def n42_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[4,5,6,7,9,10,11,12],[0,1,2,3,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n42_QM : List Nat := [1,2,4,8,0x100,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [3,0,1,2]
def n42_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4 : LevelN true n42_T 4 n42_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x3fe40]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 1 = n42_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 5 :=
  lowSearch n42_B n42_l4 (by decide +kernel)
def n43_T : Nat := 0x9998999899989998
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n43_B n4_B n4_L (by decide +kernel)
def n43_Z : List SliceD := [(0xf0f,4,[0,1,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[3,4,7,8,11,12,15],[0,1,2,5,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [8,16,0x80,0x100,0x800,0x1000,0x8000]
def n43_QM : List Nat := [1,2,4,32,64,0x200,0x400,0x2000,0x4000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [0,1,2,3,4]
def n43_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8c0440]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 5 :=
  lowSearch n43_B n43_l4 (by decide +kernel)
def n44_T : Nat := 0x3fcff0403fcff04
def n44_R : List Nat := [0,1,2,3,4]
def n44_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,2,6),(3,0,8),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x55555555,7,[1,2,3,4],false) :=
  mkSlice (w := 0) n44_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n44_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0x11111111,4,[3,2,4],false) :=
  mkSlice (w := 0) n44_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s3 : SliceProp true n44_R n44_T (0xcccccccc,5,[3,4,0,2],true) :=
  mkSlice (w := 2) n44_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s4 : SliceProp true n44_R n44_T (0xf0f0f0f,6,[0,3,1,4],false) :=
  mkSlice (w := 0) n44_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s5 : SliceProp true n44_R n44_T (0x55550000,4,[1,2,3],false) :=
  mkSlice (w := 16) n44_B n10_B n10_L (by decide +kernel)
def n44_Z : List SliceD := [(0x55555555,7,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x11111111,4,[3,2,4],false),(0xcccccccc,5,[3,4,0,2],true),(0xf0f0f0f,6,[0,3,1,4],false),(0x55550000,4,[1,2,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
  · exact n44_s3
  · exact n44_s4
  · exact n44_s5
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(5,[]),(2,[]),(4,[]),(0,[]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[2,8,9,10,11,12,13,14,15,18,19,20,21,22,23,24,25],[0,1,3,4,5,6,7,16,17,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [4,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n44_QM : List Nat := [1,2,8,16,32,64,0x80,0x10000,0x20000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 8 8 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [2,4,0,1,5,3,6,7]
def n44_d7 := [[DB,EE,FK,GM,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l7 : LevelN true n44_T 7 n44_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x3a5a25249020c30c470335528d54a3142a902a]) n44_cfg (LevelN_nil true n44_T 6) rfl rfl (by decide +kernel)
def n44_x7 := toC16 n44_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len7 : 1 = n44_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 8 :=
  lowSearch n44_B n44_l7 (by decide +kernel)
def n45_T : Nat := 0x1bb01bb01bb01bb0
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n45_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n45_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n45_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n45_B n2_B n2_L (by decide +kernel)
def n45_Z : List SliceD := [(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true),(0xff00,3,[2,1,0],true)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
  · exact n45_s3
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(3,[]),(0,[(2,1,2),(2,0,3)]),(0,[(2,0,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[],[2]],[4,5,7,8,9,11,12],[0,1,2,3,6,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [16,32,0x80,0x100,0x200,0x800,0x1000]
def n45_QM : List Nat := [1,2,4,8,64,0x400,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [0,3,4,1,5,2,6]
def n45_d3 := [[CR,DB,EE,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3 : LevelN true n45_T 3 n45_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [5]) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 1 = n45_d3.length := by decide +kernel
def n45_d4 := [[CP,DB,EE,FK,GM],[CE,DB,EE,FK,GM],[DB,EE,FG,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 1) (nx := n45_x3) (hintWords 16 128 [0x3684201]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 3 = n45_d4.length := by decide +kernel
def n45_d5 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5 : LevelN true n45_T 5 n45_d5 :=
  levelStep_fast (nl := 3) (nx := n45_x4) (hintWords 16 128 [0x343904400330b44a8337000100]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 1 = n45_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 6 :=
  lowSearch n45_B n45_l5 (by decide +kernel)
def n46_T : Nat := 0x1baab0001baab0
def n46_R : List Nat := [0,1,2,3,4]
def n46_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x22222222,4,[2,3,4],false) :=
  mkSlice (w := 1) n46_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0x33333333,7,[0,2,3,4],false) :=
  mkSlice (w := 0) n46_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n46_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n46_B n45_B n45_L (by decide +kernel)
def n46_Z : List SliceD := [(0x22222222,4,[2,3,4],false),(0x33333333,7,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xff00ff,6,[0,1,2,4],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
  · exact n46_s3
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(3,[]),(1,[]),(1,[(0,0,1)]),(1,[(2,0,1)]),(1,[(0,0,3)]),(1,[(2,0,3)]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(3,1,3)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[4,5,7,9,11,13,15,16,17,19,20],[0,1,2,3,6,8,10,12,14,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [16,32,0x80,0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x80000,0x100000]
def n46_QM : List Nat := [1,2,4,8,64,0x100,0x400,0x1000,0x4000,0x40000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 12 12 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [1,2,0,3,4,5,6,7,8,9,10,11]
def n46_d7 := [[DB,EE,FK,GM,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l7 : LevelN true n46_T 7 n46_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x2222ba9822222201010212010101171612121514310301]) n46_cfg (LevelN_nil true n46_T 6) rfl rfl (by decide +kernel)
def n46_x7 := toC16 n46_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len7 : 1 = n46_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 8 :=
  lowSearch n46_B n46_l7 (by decide +kernel)
def n47_T : Nat := 0x1bf01bf01bf01bf0
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x5555,3,[2,3,1],false) :=
  mkSlice (w := 0) n47_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n47_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n47_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n47_B n2_B n2_L (by decide +kernel)
def n47_Z : List SliceD := [(0x5555,3,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xff00,3,[2,1,0],true)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(2,[(1,0,1)]),(1,[(2,0,2)]),(2,[(3,0,2),(1,1,3)]),(1,[(2,1,2),(2,0,3)]),(2,[(3,0,2)]),(1,[(2,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[]],[4,5,6,7,8,9,11,12],[0,1,2,3,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x1000]
def n47_QM : List Nat := [1,2,4,8,0x400,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [0,2,1,3,6,7,8,9,4,5]
def n47_d3 := [[DB,EE,FX,GM],[CR,DB,EE,GM],[CG,EE,FX,GM],[CG,CR,EE,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3 : LevelN true n47_T 3 n47_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xfbe]) n47_cfg (LevelN_nil true n47_T 2) rfl rfl (by decide +kernel)
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 4 = n47_d3.length := by decide +kernel
def n47_d4 := [[DB,EE,FK,GC,GM],[CE,DB,EE,FK,GM],[CV,EE,FK,GM],[CG,DB,EE,FK,GM],[CG,EE,FK,GM],[DB,EE,FG,FK,GM],[AM,DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4 : LevelN true n47_T 4 n47_d4 :=
  levelStep_fast (nl := 4) (nx := n47_x3) (hintWords 16 128 [0x1100dc89098ba3211100054]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 7 = n47_d4.length := by decide +kernel
def n47_d5 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5 : LevelN true n47_T 5 n47_d5 :=
  levelStep_fast (nl := 7) (nx := n47_x4) (hintWords 32 102 [0x2010bc62084421084273401601605004200c40]) n47_cfg n47_l4 n47_len4 rfl (by decide +kernel)
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 1 = n47_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 6 :=
  lowSearch n47_B n47_l5 (by decide +kernel)
def n48_T : Nat := 0xafe0afe0afe0afe
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
def n48_Z : List SliceD := []
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by simp [n48_Z]
def n48_C : List (Nat × List (Nat × Nat × Nat)) := []
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x800]
def n48_QM : List Nat := [1,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := []
def n48_d3 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l3 : LevelN true n48_T 3 n48_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n48_cfg (LevelN_nil true n48_T 2) rfl rfl (by decide +kernel)
def n48_x3 := toC16 n48_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len3 : 1 = n48_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 4 :=
  lowSearch n48_B n48_l3 (by decide +kernel)
def n49_T : Nat := 0xaf80af80af80af8
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n49_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n49_B n14_B n14_L (by decide +kernel)
def n49_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n49_s0
  · exact n49_s1
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,1)]),(0,[(2,0,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [8,16,32,64,0x80,0x200,0x800]
def n49_QM : List Nat := [1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [0,1,2,3]
def n49_d4 := [[DB,EE,FK,GM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4 : LevelN true n49_T 4 n49_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xd904]) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 1 = n49_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 5 :=
  lowSearch n49_B n49_l4 (by decide +kernel)
def n50_T : Nat := 0x3cfff8a03cfff8a
def n50_R : List Nat := [0,1,2,3,4]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n50_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0xaaaaaaaa,5,[4,3,2,1],true) :=
  mkSlice (w := 1) n50_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s2 : SliceProp true n50_R n50_T (0x33333333,4,[3,0,4,2],false) :=
  mkSlice (w := 0) n50_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s3 : SliceProp true n50_R n50_T (0xc0c0c0c,4,[0,3,4],false) :=
  mkSlice (w := 2) n50_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s4 : SliceProp true n50_R n50_T (0xf0f0f0f,5,[0,3,4,1],false) :=
  mkSlice (w := 0) n50_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s5 : SliceProp true n50_R n50_T (0xf0f0f0f0,5,[1,0,3,4],false) :=
  mkSlice (w := 4) n50_B n49_B n49_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s6 : SliceProp true n50_R n50_T (0x55550000,3,[3,2,1],true) :=
  mkSlice (w := 16) n50_B n2_B n2_L (by decide +kernel)
def n50_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[4,3,2,1],true),(0x33333333,4,[3,0,4,2],false),(0xc0c0c0c,4,[0,3,4],false),(0xf0f0f0f,5,[0,3,4,1],false),(0xf0f0f0f0,5,[1,0,3,4],false),(0x55550000,3,[3,2,1],true)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n50_s0
  · exact n50_s1
  · exact n50_s2
  · exact n50_s3
  · exact n50_s4
  · exact n50_s5
  · exact n50_s6
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(4,[]),(1,[]),(2,[]),(0,[]),(5,[]),(3,[]),(0,[(0,2,3)]),(0,[(3,2,3)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[1,3,7,8,9,10,11,12,13,14,15,16,17,18,19,22,23,24,25],[0,2,4,5,6,20,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,8,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def n50_QM : List Nat := [1,4,16,32,64,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n50_C16 := toC16 n50_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 9 9 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n50_PM n50_QM n50_C16 [] := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_h : List Nat := [0,1,2,3,6,4,5,7,8]
def n50_d6 := [[DB,EE,FK,GM,HU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l6 : LevelN true n50_T 6 n50_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x8007100111116003636311151104020024022010103020]) n50_cfg (LevelN_nil true n50_T 5) rfl rfl (by decide +kernel)
def n50_x6 := toC16 n50_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len6 : 1 = n50_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 7 :=
  lowSearch n50_B n50_l6 (by decide +kernel)
def n51_T : Nat := 0x111ffff0cdcdcdc0
def n51_R : List Nat := [0,1,2,3,4,5]
def n51_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,0,16),(5,4,36)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,5,4],false) :=
  mkSlice (w := 1) n51_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s1 : SliceProp true n51_R n51_T (0x4444444444444444,5,[2,3,4,5],false) :=
  mkSlice (w := 2) n51_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s2 : SliceProp true n51_R n51_T (0xf0f0f0f0f0f0f0f,8,[1,0,5,3,4],false) :=
  mkSlice (w := 0) n51_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s3 : SliceProp true n51_R n51_T (0xf000f000f000f0,5,[1,0,5,4],false) :=
  mkSlice (w := 4) n51_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s4 : SliceProp true n51_R n51_T (0xff00ff00ff00ff00,7,[4,5,0,2,1],true) :=
  mkSlice (w := 8) n51_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s5 : SliceProp true n51_R n51_T (0xffff0000ffff,5,[3,2,1,5,0],false) :=
  mkSlice (w := 0) n51_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s6 : SliceProp true n51_R n51_T (0xffffffff00000000,6,[0,2,3,1,4],false) :=
  mkSlice (w := 32) n51_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s7 : SliceProp true n51_R n51_T (0x1111111111111111,4,[5,3,4,2],false) :=
  mkSlice (w := 0) n51_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s8 : SliceProp true n51_R n51_T (0x2222222222222222,5,[5,2,3,4],false) :=
  mkSlice (w := 1) n51_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s9 : SliceProp true n51_R n51_T (0x8888888888888888,5,[2,3,4,5],false) :=
  mkSlice (w := 3) n51_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s10 : SliceProp true n51_R n51_T (0x505050505050505,5,[3,4,1,5],false) :=
  mkSlice (w := 0) n51_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s11 : SliceProp true n51_R n51_T (0xa0a0a0a0a0a0a0a,6,[1,5,3,4],false) :=
  mkSlice (w := 1) n51_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s12 : SliceProp true n51_R n51_T (0x50005000500050,4,[1,5,4],false) :=
  mkSlice (w := 4) n51_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s13 : SliceProp true n51_R n51_T (0xa000a000a000a0,3,[1,5,4],false) :=
  mkSlice (w := 5) n51_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s14 : SliceProp true n51_R n51_T (0x55005500550055,7,[4,2,1,5],false) :=
  mkSlice (w := 0) n51_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s15 : SliceProp true n51_R n51_T (0xaa00aa00aa00aa,6,[1,5,2,4],false) :=
  mkSlice (w := 1) n51_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s16 : SliceProp true n51_R n51_T (0x5500550055005500,5,[4,1,5,2],true) :=
  mkSlice (w := 8) n51_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s17 : SliceProp true n51_R n51_T (0xa000a000a000a00,3,[1,5,4],false) :=
  mkSlice (w := 9) n51_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s18 : SliceProp true n51_R n51_T (0x555500005555,4,[3,2,1,5],false) :=
  mkSlice (w := 0) n51_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s19 : SliceProp true n51_R n51_T (0x5555000055550000,6,[1,5,2,3],true) :=
  mkSlice (w := 16) n51_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s20 : SliceProp true n51_R n51_T (0xaaaa0000aaaa0000,4,[1,2,3,5],false) :=
  mkSlice (w := 17) n51_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s21 : SliceProp true n51_R n51_T (0xaaaaaaaa55555555,8,[1,3,2,0,4],false) :=
  mkEqSlice (src := 0) (dst := 5) n51_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s22 : SliceProp true n51_R n51_T (0x55555555,4,[1,3,4,2],false) :=
  mkSlice (w := 0) n51_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s23 : SliceProp true n51_R n51_T (0x5555555500000000,5,[2,3,4,1],false) :=
  mkSlice (w := 32) n51_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s24 : SliceProp true n51_R n51_T (0x2222222200000000,4,[2,3,4],false) :=
  mkSlice (w := 33) n51_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s25 : SliceProp true n51_R n51_T (0x303030303030303,5,[5,3,4,0],false) :=
  mkSlice (w := 0) n51_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s26 : SliceProp true n51_R n51_T (0x404040404040404,4,[3,4,5],false) :=
  mkSlice (w := 2) n51_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s27 : SliceProp true n51_R n51_T (0x44004400440044,4,[2,4,5],false) :=
  mkSlice (w := 2) n51_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s28 : SliceProp true n51_R n51_T (0x3300330033003300,4,[0,4,2,5],true) :=
  mkSlice (w := 8) n51_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s29 : SliceProp true n51_R n51_T (0xcccc3333cccc3333,8,[0,3,2,1,5],false) :=
  mkEqSlice (src := 1) (dst := 4) n51_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s30 : SliceProp true n51_R n51_T (0x333300003333,4,[5,3,2,0],false) :=
  mkSlice (w := 0) n51_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s31 : SliceProp true n51_R n51_T (0x3333000033330000,5,[0,2,3,5],true) :=
  mkSlice (w := 16) n51_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s32 : SliceProp true n51_R n51_T (0xcccccccc33333333,8,[1,0,3,2,4],false) :=
  mkEqSlice (src := 1) (dst := 5) n51_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s33 : SliceProp true n51_R n51_T (0x3333333300000000,5,[2,3,4,0],false) :=
  mkSlice (w := 32) n51_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s34 : SliceProp true n51_R n51_T (0x4444444400000000,4,[2,3,4],false) :=
  mkSlice (w := 34) n51_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s35 : SliceProp true n51_R n51_T (0xf000f000f000f00,5,[4,5,0,1],true) :=
  mkSlice (w := 8) n51_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s36 : SliceProp true n51_R n51_T (0xf000f000f000f000,5,[1,0,5,4],false) :=
  mkSlice (w := 12) n51_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s37 : SliceProp true n51_R n51_T (0xf0f00000f0f0000,5,[3,5,0,1],true) :=
  mkSlice (w := 16) n51_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s38 : SliceProp true n51_R n51_T (0xf0000000f00000,4,[1,0,5],false) :=
  mkSlice (w := 20) n51_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s39 : SliceProp true n51_R n51_T (0xf0f0f0f00f0f0f0f,7,[3,1,0,2,4],false) :=
  mkEqSlice (src := 2) (dst := 5) n51_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s40 : SliceProp true n51_R n51_T (0xf0f0f0f00000000,5,[0,1,3,4],false) :=
  mkSlice (w := 32) n51_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s41 : SliceProp true n51_R n51_T (0xff000000ff0000,7,[2,5,0,1],true) :=
  mkSlice (w := 16) n51_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s42 : SliceProp true n51_R n51_T (0xff000000ff000000,5,[5,0,2,1],true) :=
  mkSlice (w := 24) n51_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s43 : SliceProp true n51_R n51_T (0xff00ff,4,[1,4,2,0],false) :=
  mkSlice (w := 0) n51_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s44 : SliceProp true n51_R n51_T (0xff00ff00000000,5,[0,1,2,4],false) :=
  mkSlice (w := 32) n51_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s45 : SliceProp true n51_R n51_T (0xffff,4,[1,3,2,0],false) :=
  mkSlice (w := 0) n51_B n21_B n21_L (by decide +kernel)
def n51_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,7,[1,2,3,5,4],false),(0x4444444444444444,5,[2,3,4,5],false),(0xf0f0f0f0f0f0f0f,8,[1,0,5,3,4],false),(0xf000f000f000f0,5,[1,0,5,4],false),(0xff00ff00ff00ff00,7,[4,5,0,2,1],true),(0xffff0000ffff,5,[3,2,1,5,0],false),(0xffffffff00000000,6,[0,2,3,1,4],false),(0x1111111111111111,4,[5,3,4,2],false),(0x2222222222222222,5,[5,2,3,4],false),(0x8888888888888888,5,[2,3,4,5],false),(0x505050505050505,5,[3,4,1,5],false),(0xa0a0a0a0a0a0a0a,6,[1,5,3,4],false),(0x50005000500050,4,[1,5,4],false),(0xa000a000a000a0,3,[1,5,4],false),(0x55005500550055,7,[4,2,1,5],false),(0xaa00aa00aa00aa,6,[1,5,2,4],false),(0x5500550055005500,5,[4,1,5,2],true),(0xa000a000a000a00,3,[1,5,4],false),(0x555500005555,4,[3,2,1,5],false),(0x5555000055550000,6,[1,5,2,3],true),(0xaaaa0000aaaa0000,4,[1,2,3,5],false),(0xaaaaaaaa55555555,8,[1,3,2,0,4],false),(0x55555555,4,[1,3,4,2],false),(0x5555555500000000,5,[2,3,4,1],false),(0x2222222200000000,4,[2,3,4],false),(0x303030303030303,5,[5,3,4,0],false),(0x404040404040404,4,[3,4,5],false),(0x44004400440044,4,[2,4,5],false),(0x3300330033003300,4,[0,4,2,5],true),(0xcccc3333cccc3333,8,[0,3,2,1,5],false),(0x333300003333,4,[5,3,2,0],false),(0x3333000033330000,5,[0,2,3,5],true),(0xcccccccc33333333,8,[1,0,3,2,4],false),(0x3333333300000000,5,[2,3,4,0],false),(0x4444444400000000,4,[2,3,4],false),(0xf000f000f000f00,5,[4,5,0,1],true),(0xf000f000f000f000,5,[1,0,5,4],false),(0xf0f00000f0f0000,5,[3,5,0,1],true),(0xf0000000f00000,4,[1,0,5],false),(0xf0f0f0f00f0f0f0f,7,[3,1,0,2,4],false),(0xf0f0f0f00000000,5,[0,1,3,4],false),(0xff000000ff0000,7,[2,5,0,1],true),(0xff000000ff000000,5,[5,0,2,1],true),(0xff00ff,4,[1,4,2,0],false),(0xff00ff00000000,5,[0,1,2,4],false),(0xffff,4,[1,3,2,0],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n51_s0
  · exact n51_s1
  · exact n51_s2
  · exact n51_s3
  · exact n51_s4
  · exact n51_s5
  · exact n51_s6
  · exact n51_s7
  · exact n51_s8
  · exact n51_s9
  · exact n51_s10
  · exact n51_s11
  · exact n51_s12
  · exact n51_s13
  · exact n51_s14
  · exact n51_s15
  · exact n51_s16
  · exact n51_s17
  · exact n51_s18
  · exact n51_s19
  · exact n51_s20
  · exact n51_s21
  · exact n51_s22
  · exact n51_s23
  · exact n51_s24
  · exact n51_s25
  · exact n51_s26
  · exact n51_s27
  · exact n51_s28
  · exact n51_s29
  · exact n51_s30
  · exact n51_s31
  · exact n51_s32
  · exact n51_s33
  · exact n51_s34
  · exact n51_s35
  · exact n51_s36
  · exact n51_s37
  · exact n51_s38
  · exact n51_s39
  · exact n51_s40
  · exact n51_s41
  · exact n51_s42
  · exact n51_s43
  · exact n51_s44
  · exact n51_s45
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(28,[]),(13,[]),(1,[]),(20,[]),(5,[]),(18,[]),(17,[]),(6,[]),(22,[]),(3,[]),(0,[]),(19,[]),(8,[]),(11,[]),(10,[]),(16,[]),(42,[]),(6,[(1,0,3)]),(25,[]),(40,[(1,0,1)]),(44,[(1,0,1)]),(41,[(1,2,3),(1,1,3)]),(32,[(1,0,1)]),(33,[]),(27,[]),(31,[]),(15,[]),(41,[(1,2,3)]),(14,[]),(2,[]),(4,[]),(41,[]),(30,[]),(43,[]),(40,[]),(44,[]),(41,[(1,1,3)]),(32,[]),(9,[]),(6,[(1,0,3),(0,4,5)]),(5,[(1,2,3)]),(32,[(0,0,4)]),(26,[]),(45,[]),(23,[]),(1,[(0,2,3)]),(9,[(0,2,3)]),(26,[(0,1,2)]),(27,[(0,1,2)]),(11,[(2,0,1)]),(15,[(2,0,1)]),(0,[(0,3,4)]),(11,[(0,1,3)]),(11,[(2,1,3)]),(24,[]),(15,[(0,1,3)]),(34,[]),(1,[(1,0,1)]),(38,[(1,0,1)]),(31,[(1,1,2)]),(34,[(1,0,1)]),(33,[(1,0,1)]),(36,[(1,0,1)]),(2,[(3,0,1)]),(42,[(1,1,3)]),(41,[(2,2,3)]),(4,[(1,2,4)]),(6,[(2,0,3)]),(44,[(2,0,1)]),(1,[(2,2,3)]),(44,[(1,0,1),(0,3,4)]),(6,[(1,0,3),(2,4,5)]),(40,[(1,0,1),(0,3,4)]),(41,[(1,1,3),(1,2,3)]),(6,[(1,0,3),(1,1,2)]),(4,[(1,2,4),(1,1,4)]),(6,[(1,1,2),(1,0,3)]),(1,[(1,0,1),(0,3,4)]),(26,[(0,0,2)]),(10,[(0,0,3)]),(1,[(1,0,1),(0,2,3)]),(1,[(3,0,1)]),(6,[(1,0,3),(3,1,2)]),(6,[(3,1,2),(1,0,3)]),(12,[]),(21,[]),(8,[(1,1,2)]),(8,[(3,1,2)]),(31,[(3,1,2)]),(41,[(3,1,3),(1,2,3)]),(33,[(0,2,3)]),(15,[(2,1,3)]),(0,[(1,1,2)]),(3,[(3,0,1)]),(11,[(0,1,2)]),(15,[(0,1,2)]),(41,[(1,2,3),(0,0,1)]),(23,[(1,0,1)]),(11,[(0,2,3)]),(0,[(1,1,2),(0,4,5)]),(4,[(1,2,4),(0,0,1)]),(0,[(1,1,2),(0,3,5)]),(26,[(2,1,2)]),(11,[(3,1,2)]),(16,[(0,0,2)]),(11,[(3,1,2),(2,3,4)]),(33,[(3,0,1)]),(41,[(1,2,3),(2,0,1)]),(0,[(1,1,2),(3,3,5)]),(26,[(2,0,2)]),(19,[(1,2,3)]),(0,[(1,1,2),(0,3,4)]),(20,[(1,1,2)]),(11,[(3,1,3)]),(11,[(3,1,3),(2,2,4)]),(0,[(3,3,4),(1,1,2)]),(0,[(3,1,2)]),(37,[(1,2,3)]),(15,[(0,1,3),(2,0,4)]),(0,[(3,3,4)]),(15,[(3,1,3)]),(36,[(3,0,1)]),(18,[(1,2,3)]),(42,[(2,1,3)]),(10,[(0,0,2)]),(10,[(2,0,2)]),(16,[(1,2,3)]),(6,[(1,1,2),(2,0,3)]),(6,[(2,0,3),(1,1,2)]),(2,[(3,0,1),(0,3,4)]),(19,[(1,2,3),(0,1,4)]),(23,[(3,0,1)]),(12,[(0,1,2)]),(40,[(2,0,1)]),(10,[(2,0,3)]),(24,[(1,0,1)]),(19,[(3,2,3)]),(2,[(3,0,1),(0,2,4)]),(12,[(2,1,2)]),(10,[(0,2,3)]),(10,[(3,2,3)]),(6,[(3,0,3)]),(44,[(3,0,1)]),(6,[(1,1,2)]),(38,[]),(36,[]),(9,[(1,0,1)]),(41,[(0,0,1)]),(10,[(0,1,3)]),(0,[(0,3,4),(1,1,2)]),(3,[(0,2,3)]),(9,[(1,0,1),(0,3,4)]),(9,[(1,0,1),(0,2,3)]),(36,[(0,2,3)]),(10,[(2,1,3)]),(8,[(0,0,3)]),(42,[(1,2,3)]),(29,[]),(41,[(0,1,3)]),(41,[(3,1,3)]),(41,[(2,1,3)]),(6,[(0,3,4),(1,0,5)]),(11,[(1,0,1)]),(44,[(0,1,3),(1,0,4)]),(6,[(0,3,4)]),(44,[(0,1,3)]),(6,[(0,3,4),(1,1,2)]),(11,[(0,1,2),(1,0,1)]),(40,[(3,1,2)]),(40,[(3,1,3)]),(6,[(3,3,4)]),(44,[(3,1,3)]),(6,[(3,3,4),(1,1,2)]),(35,[]),(37,[]),(4,[(1,1,4)]),(41,[(1,1,3),(0,0,4)]),(44,[(0,1,2)]),(6,[(1,1,2),(0,3,5)]),(11,[(0,1,3),(1,0,1)]),(4,[(0,0,1),(1,1,4)]),(4,[(1,1,4),(0,0,5)]),(41,[(0,0,1),(1,1,3)]),(4,[(1,1,4),(0,0,1)]),(9,[(3,0,1)]),(6,[(3,1,2)]),(3,[(2,2,3)]),(9,[(2,2,3)]),(41,[(3,1,3),(2,0,4)]),(6,[(1,1,2),(3,3,5)]),(4,[(2,1,4)]),(4,[(2,1,4),(0,0,1)]),(41,[(2,1,3),(0,0,1)]),(26,[(2,0,2),(2,1,3)]),(41,[(2,1,3),(2,0,1)]),(9,[(1,0,1),(3,3,4)]),(1,[(1,0,1),(3,3,4)]),(42,[(1,0,2)]),(26,[(2,1,2),(2,0,3)]),(9,[(2,2,3),(1,0,1)]),(1,[(2,2,3),(1,0,1)]),(14,[(0,1,2)]),(41,[(2,0,3)]),(14,[(2,1,2)]),(14,[(0,1,3)]),(2,[(0,2,3)]),(41,[(2,0,1)]),(2,[(0,3,4)]),(2,[(0,2,3),(0,4,5)]),(4,[(0,0,1)]),(32,[(1,2,3),(2,0,5)]),(2,[(0,2,3),(2,4,5)]),(2,[(0,2,3),(0,2,4)]),(2,[(0,2,4),(0,2,3)]),(2,[(0,2,4)]),(32,[(1,2,3),(2,0,4)]),(32,[(2,0,4),(1,2,3)]),(2,[(0,2,4),(2,3,5)]),(39,[]),(32,[(2,0,4)]),(22,[(1,1,2)])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[[]],[6,7,8,10,11,14,15,16,18,19,22,23,24,26,27,30,31,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,56,60],[0,1,2,3,4,5,9,12,13,17,20,21,25,28,29,32,33,34,35,53,54,55,57,58,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [64,0x80,0x100,0x400,0x800,0x4000,0x8000,0x10000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x4000000,0x8000000,0x40000000,0x80000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x10000000000000,0x100000000000000,0x1000000000000000]
def n51_QM : List Nat := [1,2,4,8,16,32,0x200,0x1000,0x2000,0x20000,0x100000,0x200000,0x2000000,0x10000000,0x20000000,0x100000000,0x200000000,0x400000000,0x800000000,0x20000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n51_C16 := toC16 n51_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 222 222 268435455 36 28 268435456 0x100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001000000100000010000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n51_PM n51_QM n51_C16 [] := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_h : List Nat := [3,2,13,10,0,1,19,8,9,24,5,58,35,6,0x90,17,16,18,43,45,62,15,33,7,14,4,26,11,39,12,20]
def n51_d4 := [[FE,FK,GW,IC,IL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l4 : LevelN true n51_T 4 n51_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n51_cfg (LevelN_nil true n51_T 3) rfl rfl (by decide +kernel)
def n51_x4 := toC16 n51_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len4 : 1 = n51_d4.length := by decide +kernel
def n51_d5 := [[FE,FK,GW,HG,HU,IL],[FE,HA,HE,HG,HU,IL],[U,FE,FK,HG,HU,IL],[N,FE,FK,HA,HU,IL],[FE,HG,HJ,HU,HZ,IL],[P,FE,FK,HG,HU,IL],[S,FE,FK,HG,HJ,IL],[FE,HG,HU,HX,HZ,ID],[J,FE,HG,HU,HZ,ID],[BL,DB,FK,HA,HU,IL],[BY,DB,FK,HG,HJ,IL],[CB,DB,FK,HA,HG,HU],[BV,DB,FK,HG,HJ,HU],[J,BQ,DB,HG,HU,HZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l5 : LevelN true n51_T 5 n51_d5 :=
  levelStep_fast (nl := 1) (nx := n51_x4) (hintWords 256 64 [0x4b164b4b4b4bde]) n51_cfg n51_l4 n51_len4 rfl (by decide +kernel)
def n51_x5 := toC16 n51_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len5 : 14 = n51_d5.length := by decide +kernel
def n51_d6_0 := [[EX,FE,FK,GM,HU,IL],[C,EY,FK,GM,HU,IL],[FE,FK,GM,HO,HU,IL],[FE,FK,GM,HA,HU,IL],[FE,FK,GZ,HG,HU,ID,IL],[FE,FK,HA,HG,HU,IL],[FE,FK,HG,HJ,HU,IL],[AR,FE,FK,GM,HJ,IL],[K,FE,FK,GM,HJ,HU,IL],[K,FE,FK,GM,HU,IL],[FE,FK,GM,HJ,HU,HZ,IL],[B,FE,FK,GZ,HG,HU,ID],[FE,FK,GM,HA,HI,HU,ID],[R,FE,FK,GM,HA,HU,ID],[EE,FE,HA,HG,HU,IM],[EE,FE,FK,GW,HG,HU,ID],[FE,FK,HA,HG,HI,HU,ID],[R,FE,FK,HA,HG,HU,ID],[EE,FE,HA,HE,HG,HU,ID],[U,EE,FE,FK,HG,HU,ID],[EE,FE,FK,HA,HG,HJ,HU],[H,EE,FE,FK,HA,HG,HU],[EE,FE,FK,HG,HK,HU,ID],[EE,FE,FK,HG,HK,ID],[G,EE,FE,FK,HG,HJ,HU],[FE,FK,HG,HJ,HU,HX,ID],[J,FE,FK,HG,HJ,HU,ID],[EE,FE,HG,HJ,HU,HZ,ID],[EE,FE,HG,HU,HZ,ID],[P,EE,FE,FK,HG,HU,ID],[EE,FE,FK,HB,HG,HU,ID],[EE,FE,FK,HB,HU,ID],[FE,FK,GM,HU,HX,HZ,ID],[J,FE,FK,GM,HU,HZ,ID],[AN,EE,FE,FK,HU,ID],[AW,DT,FK,HG,HJ,HU,ID],[AW,BH,FK,HG,HJ,HU,ID],[AW,BS,HG,HU,ID],[AW,EE,FK,GW,HG,HU,ID],[U,AW,EE,FK,HG,HU,ID],[AW,EE,FK,HA,HG,HJ,HU],[H,AW,EE,FK,HA,HG,HU],[AW,EE,FK,HG,HK,HU,ID],[AW,EE,FK,HG,HK,ID],[G,AW,EE,FK,HG,HJ,HU],[AW,EE,HG,HJ,HU,HZ,ID],[P,AW,EE,FK,HG,HU,ID],[AW,EE,FK,HB,HG,HU,ID],[AW,EE,FK,HB,HU,ID],[D,DB,EE,HA,HG,HU],[D,DB,EE,HG,HJ,HU],[L,DB,EE,HG,HJ,HU,ID],[M,DB,EE,HG,HJ,HU,ID],[BJ,DB,EE,FK,HG,HU,ID],[BU,DB,EE,FK,HA,HG,HU],[BL,DB,FK,HG,HU,ID,IL],[DB,DX,FK,HA,HG,HU,IL],[DB,DX,FK,HD,HG,HU,ID],[BL,DB,EE,FK,HA,HU,ID],[DB,EE,FK,HG,HH,HU,ID],[BO,DB,FK,HC,HG,HU,ID],[BZ,DB,EE,FK,HG,HU,ID],[DB,DV,EE,FK,HA,HU,ID],[FD,FK,GM,HJ,HU,IL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_0 : LevelN true n51_T 6 n51_d6_0 :=
  levelStep_fast (nl := 14) (nx := n51_x5) (hintWords 256 64 [0x4bde01012121154c4b144b151414091000001212121200002115211414140000000047474949494928004800000000002131213030300028002e2e0046000000,0x2e00120000002e001421212114143021121221161421143c4b4be416e3de4b4b141414e2151430305151e14c0101e0de4b4b4b4b15144bdf50104f4f4e4e4c,0x1467016501024f30e03e024b07df3e193e133e143a14013d3e19650702de013a0207024b4e023e3d025e013e140314002b1901121421e23131303030302e002e,0x14733e4b144b3e3e3e626214e33e0207070202020202717114143a02025e07e2e6e513e6143a14012be5026e414b4b146c156b146a3e4b144b3e3e3e69690702,0x628181625e62818155625e555e553a81813a3a3a3a3a3e3a3a3a3a3a3a80803a3a3a3a3a3a3a3a3a3a3a803a3a3a7e5e7d5e6b6b5454025e0101e6e54b4b0202,0x5766500a0a66717150503e0202904e909081815e5e3e623e3e62623e623d3e695e0f0f3d5e7c8181868569843e6269693e3e69693e690f5e0169015e62690f5e,0x22140000194f9007020107023e3ee701e7a8e701020702010270960f90717090909797919157577095707171959695953e7171229090519090910a9191909057,0x1209120921222114]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6_1 := [[DB,DZ,EE,HG,HU,HZ,ID],[BY,DB,FK,HG,HU,ID,IL],[DB,DT,FK,HG,HJ,HU,IL],[DB,DT,FK,HG,HS,HU,ID],[DB,EE,FK,GW,HG,HU,IL],[DB,EE,FK,GY,HG,HU,ID],[DB,DS,FK,HA,HG,HU,IL],[DB,EE,HA,HE,HG,HU,IL],[U,DB,EE,FK,HG,HU,IL],[DB,EE,FK,HA,HG,HS,HU],[DB,EE,HD,HF,HG,HU,ID],[T,DB,EE,FK,HG,HU,ID],[DB,EE,FK,HD,HG,HJ,HU],[DB,DW,FK,HG,HJ,HU,IL],[DB,EE,HG,HJ,HU,HZ,IL],[P,DB,EE,FK,HG,HU,IL],[DB,EE,HG,HS,HU,IA,ID],[O,DB,EE,FK,HG,HU,ID],[EZ,FK,GM,HJ,HU,IL],[BV,DB,FK,GM,HJ,HU],[BH,DB,FK,HG,HP,HU,ID],[DB,EE,FK,GX,HG,HU,ID],[BK,DB,EE,FK,HG,HU,ID],[DB,DY,EE,FK,HA,HG,HU],[BX,DB,EE,FK,HG,HU,ID],[DB,DU,EE,FK,HG,HJ,HU],[BQ,DB,EE,FK,GW,HG,HU],[R,BQ,DB,FK,HA,HG,HU],[BQ,DB,EE,HA,HE,HG,HU],[U,BQ,DB,EE,FK,HG,HU],[BQ,DB,EE,FK,HG,HK,HU],[BQ,DB,EE,FK,HG,HK],[BQ,DB,EE,HG,HU,HZ,ID],[J,BQ,DB,FK,HG,HJ,HU],[BQ,DB,EE,HG,HJ,HU,HZ],[P,BQ,DB,EE,FK,HG,HU],[BQ,DB,EE,FK,HB,HG,HU],[BQ,DB,EE,FK,HB,HU],[J,BQ,DB,FK,GM,HU,HZ],[BW,DB,EE,FK,HG,HU,ID],[BY,DB,EE,FK,HG,HJ,ID],[CA,DB,EE,FK,HG,HJ,HU],[DB,EE,FK,HG,HU,HW,ID],[BM,DB,EE,FK,HG,HU,ID],[DB,EE,EH,FK,HG,HJ,ID],[BS,DB,EE,HA,HG,HU],[P,DB,EE,FK,GW,HU,ID],[U,DB,EE,FK,GW,HG,ID],[DB,DS,FK,HG,HI,HU,ID],[P,DB,EE,FK,HA,HU,ID],[U,DB,EE,FK,HA,HG,HJ],[U,DB,EE,FK,HG,HJ,ID],[P,DB,EE,FK,HA,HJ,HU],[DB,DW,FK,HG,HU,HX,ID],[DB,DW,EE,HG,HU,HZ,ID],[DB,EE,HG,HU,HX,HZ,ID],[J,DB,EE,HG,HU,HZ,ID],[BN,DB,EE,HG,HU,HZ,ID]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l6_1 : LevelN true n51_T 6 n51_d6_1 :=
  levelStep_fast (nl := 14) (nx := n51_x5) (hintWords 256 64 [0x110702010129292922291a22ea2f2929292922291a22b4002990020707e39051e2eaaab4b8909007b602e09002904edfe9a9a8b60702b5de02e8b4e82b025502,0x3e4e554e4e4e4e073e0202909730070201070201e801070201eb3e3e23c73e3e3e3e90903eebc6ebea130223c3246b3e3e23c23e3e3e3e90903e900202e9c001,0x13eb3de6c62302550207023ae52b5502d89391970197919101d39397019197019090]) n51_cfg n51_l5 n51_len5 rfl (by decide +kernel)
def n51_d6 : List (List Nat) := (n51_d6_0 ++ n51_d6_1)
theorem n51_l6 : LevelN true n51_T 6 n51_d6 := (LevelN_append n51_l6_0 n51_l6_1)
def n51_x6 := toC16 n51_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len6 : 122 = n51_d6.length := by decide +kernel
def n51_d7_0 := [[FE,FK,GM,HU,ID,IL],[DB,EY,FK,GM,HU,ID,IL],[DB,FE,FK,GM,HJ,HU,IL],[B,DB,EY,FK,GM,HU,ID],[DB,EE,EX,FK,GM,HU,ID],[AV,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HO,HU,ID],[K,DB,EE,FK,GM,HJ,HU,ID],[K,DB,EE,FK,GM,HU,ID],[EE,FE,GJ,HG,HU,ID],[AY,EE,FK,GM,HU,ID],[EE,FE,FK,GM,HJ,HU,IL],[EE,FE,FK,GM,HS,HU,ID],[EY,FE,FK,GM,HU,ID,IL],[FB,FE,FK,GM,HU,IL],[C,FE,FK,GM,HU,IL],[FE,FK,GM,HG,HU,ID,IL],[FE,FK,HG,HU,ID,IL],[AM,FE,FK,HU,ID,IL],[AR,FE,FK,GM,HU,ID,IL],[FE,FK,GM,HJ,HU,ID,IL],[FE,FK,GM,HJ,HU,IL],[H,FE,FK,GM,HU,IL],[FE,FK,GM,HS,HU,ID,IL],[FC,FE,FK,GM,HU,ID],[B,EY,FE,FK,GM,HU,ID],[B,FE,FK,GM,HG,HU,ID],[B,FE,FK,HG,HU,ID],[B,AM,FE,FK,HU,ID],[B,AR,FE,FK,GM,HU,ID],[B,FE,FK,GM,HJ,HU,ID],[BQ,EE,FE,FK,GM,HJ,HU],[EE,EX,FE,FK,GM,HU,ID],[AV,EE,FE,FK,GM,HU,ID],[C,EE,EY,FK,GM,HU,ID],[EE,FE,FK,GM,HO,HU,ID],[EE,FE,GM,HG,HU,ID,IM],[EE,FE,FK,GM,HA,HU,ID],[EE,FE,HG,HU,ID,IM],[EE,FE,FK,GZ,HG,HU,ID],[EE,FE,FK,HA,HG,HU,ID],[G,EE,FE,FK,HG,HU,ID],[EE,FE,FK,HG,HJ,HU,ID],[H,EE,FE,FK,HG,HU,ID],[AQ,EE,FE,FK,GM,HU,ID],[EE,FE,FK,FN,GM,HU,ID],[AR,EE,FE,FK,GM,HJ,ID],[EE,FE,FK,GM,HT,HU,ID],[EP,FE,FK,GM,HU,ID],[DK,FE,FK,GM,HU,ID],[EE,FE,FJ,FK,GM,HU,ID],[AS,EE,FE,FK,GM,HJ,HU,ID],[AU,EE,FE,FK,GM,HU,ID],[EK,FE,FK,GM,HU,ID],[DQ,FE,FK,GM,HU,ID],[EE,FE,FK,FQ,GM,HU,ID],[FE,FK,GM,HJ,HU,HX,ID],[FE,FK,GM,HU,HX,ID],[J,FE,FK,GM,HJ,HU,ID],[J,FE,FK,GM,HU,ID],[K,EE,FE,FK,GM,HJ,HU,ID],[K,EE,FE,FK,GM,HU,ID],[EE,FE,FK,GM,HJ,HU,HZ,ID],[EE,FE,FK,GM,HU,HZ,ID]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l7_0 : LevelN true n51_T 7 n51_d7_0 :=
  levelStep_fast (nl := 122) (nx := n51_x6) (hintZip n51_h 2995 (hintWords 32 102 [0x9ffffff94a40023ff47c00fffff00380e001c0039c046318c6318c631fc6318c6318c7ffffe318c6318c7c6f1bde37bc68c631046318c411000000000000000,0x2a213e8229440288a2209f528825114425b56d7fe820084f908220884110822100421084213fa8c7fffffff47ffff93ff27e31fffffffffffffffffffffffe4,0x84b132951f2a3a94a57d412a94c55c2a633e722944029446a9a952bf9fe7ff421194651952959ca8392e6f90e444ce41920099ce72457d5ffff2a5282a2aaea,0x285f97e5f84cb585615856b094a60856158561584a50ac215842b3156b2acab2aca5298ab5ad6b5fffffffe427c96210882648a26541214972048a2108a21044,0x2dfb7fff213fffa7e9f8924fa49f4fd3f4fd3ffcfff997e5997e5b4fff998c6318c5314c00101f2008021485200802089f208822088520882210040109fa53e5,0x224212d6ffe5294be4f93ff27c80d0000fc8008c41f8c491ffc8007ffff9a52303518e4914c636f94250da41b86f290019264918812000124000046b739fda31,0x800101f2008020080246248c49f892312449124491202240462004620fffff0462097a5e97fd297811246240100401004048800100207fe4ffc9f27c9e24891,0x24b92e4b5f96b314beffa31f7a31f47fefff5affbfff7bfff7ffff98dfffffff7ffe378d587a409024b92feb5c6318c6318fffffc6318fbdef7bdef7bd189231,0x3c6fd7ff97ffeffe5efcbf2ffbe6f7ffef7ffeffffff7fdffffe637fdfffbdeffffef7ffef7bffffbfffffdffffe6f7ffff9bc6f1bfef2ebffc96bf7ff2f2e4b,0x23a8ea31fc63fffffffffd18fbdef1bc6f79bffc63f07c1f31bdef5bfeb78da37bcdffa5297a31f7a31f18dfffffed4800918dff7ffef7bffffbdff9bdff9bc6,0x3fe8c6318c7f18c6318c6318c63f8c6318ea31b6b5a8c63f8c7ffb7ffab5bffb7a31f7edefead6f7edfffbfff7e31fff5fb7fffffedfffffffffd18ea318c63a,0x4411044110448c4918ea318c6318da3a8c6318fe368c7ffffffff7bc6f1bde6822000000002318c6318c631b7ff68c631b7bd6f7bdef7a318c7fafdbffffffe,0xa5297e5b6adaffc9f2104411082f9224013e4290c4f90840108421084211118a1118a3ffd7d118a3e6d1bff37fe644491890040100401040200c44449141044,0x3c5f97e6fffff318c637cc6ffffeffffff94bfffcdff9bc6f98a6294a5298c5318bf37cb12f8ba2d8bf2f8bf2fca5ffca6f94c529804293e52fffff14a4290a5,0x108f58c6b18c6d5bd18d8c6f94b635880013c631be6310c4f7ffe37fe6318c6ffffeffffff9be6f7ffefffff37cdfffffe37cdf37cdf37fe6f9be6ffbfff17e5,0x1925bf6fffe4f93f92588121497204842109ff90842088401084fa6dfb7fff21124f9108fe73f26449fffffb46318da31b7cbf2dadeb1bc6f7804013f18fed1,0x23f8fc8400924058046b7fffcb18c63e421004213ff21084264842649f213042688421084ce7f9fe7fff9324fe7ffca084ce7390e4b9be439d1339ce48226720,0x297ffc37fffffc9324ffbfef805f203e022101b843f08421a0434084210d03f0fc3f08421084210ac3ff84d4087f18e73149096f94250dbe1b86fff90992649f,0x165597ff840c6fd021a53ffa06810fc21a7c3fa07e1fac2158421f8681c07010842ba0561353ffffcd4350d4084dffffff296d9cd8b4a17ff2d026f9421a5021,0x281f84d7ffc21a156b2ffe5a50bff94bfffff4a069fa07ff09a97ffc37ffc3f0ffffffbfefacdf2cbeb2fff0817fff97f4a7ca5fffff087ff0dc370fc3ffffff,0x37f84342ad65fd29fffe94fffff2fcbfa53ff09bf7ffc37ffc3f0ffffffbfefacdf2cbeb2fffffd3f429681fd3e1ffe9fffe9ff7e94a42052fff4a7ff4a7e97,0x2d6b0426ce6e1294210fff9b86fffe49927bc017c80f808840436f35bf0d82129421093392088108001253f4a53ffffffffd3fefd294ffe94fd3ffa17e5a52e1,0x10040108421084208822000000004000802100001080118e6f14843ff942508421c86fffe499246202008d6ead6bdaffffed6b7fd6b59adb4636bc4c935bfa,0x324b7804011ad4a529284a1284a10982609826304a628424090240902429024090512444411044290a4110241089e4a7df0a43f0fc21304c1304de087c108401,0x2e089620280a0294a52dca028005b80b70dc212fca18c43fb86e1be721094253042529339210372183e34adebe4c14fbd6087de34737087e1b17e5b07210df24,0x1292a4a92fcbf35cd735cd735ca62dee4b92e4b92e4292e4b90512444411044290a4b90441089f4a7e5497e5f97ffba6ffbfeffb9645bdc1705c1705ca5bdef7,0x2520000000000000000000000000003f1fc7f64a6dab09294a6dfb7ff6b7ed2fdbff6d81f058370dc370dc39cdcc1094a1086e12fca129724c93deb90240fd29,0x821449110882208852148220882112c94a5364a6da2fcb6b6ac6f9bff110444c7f1482c96b41104400d253600000fa53f00000b7ff69253200000b4a5694a52,0x23abd836fffffffffffffe4b1084ffc8427c99224992048525c8121084010841109627c9fcb5294a52549525d16c6318c6318c6314c530882208822088520882,0x19b87590e52509421f8421b043f08724c9021f78040903f]) (hintWords 256 64 [0x2e222c2236223522352a343232282e3131303030302e2929292a292e2e2f2e2f2e2f2e2f2e2f2e2f2e2f2e2f2e2e2e29292c192c292a29282828281615151515,0x15191515373737de151919192828df28284737de3715191915192e313030302e2e2e2e2e2e2e2e2e2e2e2e44444445444444443c3d3d3c3b3838353535353424,0x15151515155252154b4b4b4b4be44b4b4b4be34c164ce24b4b4b4b4b4b4b4b154d4d4d4d16e14c4c164b4b4b4b4c154c154b4b4b4b1515151515151515dfe019,0x15e4162e2e2e2e2ee7e62ede2e312e152e302e1515151515151515372e373737e555154c4c155454545454165454545452545452525454525252525353535315,0x5732575757574b32574b15154b4b15571557573232322837153233151532321532321615151515151515154646461546154646163715151615161516e516e816,0x302e2e2e2e162e2e1515161615325454545458545458595832585853531515151515155858155454545454325853534b4b4b3ce94b4b4b4b15574d4d573c5732,0x4b4b4b4b626262616160435f19605f5f5f5f4fe14febea194b3f3f4b4b5e383535352ee02e1b1b5b5bdf28195c3636365b363737383535355b34de3746313030,0x4b4bf5f41c415f4b4b68f3f26143f14141edec605f1bf05f5f5f5f66664fe34fefee5f3d41434141ed4141633b416341636464e9e2633b4b4b4b1b4bec3b3b4d,0xe5657676363676767641f34b4b156b74744b4b626235fdfc437241414141f6f26565fbed353535faf938353535707030e430f8f7353d356ff64b4b156b686d6d,0x5ef9e8fffe38383535353534e73734e63977ff5af816191919192e162e16191616fe16f739435e414141151541413f3f3f15435e19433f3f3f3f3f3535353535,0x35fa])) n51_cfg n51_l6 n51_len6 rfl (by decide +kernel)
def n51_d7_1 := [[EE,FE,FK,FM,GM,HU,ID],[EE,FE,FK,GN,HU,ID],[AW,EE,GJ,HG,HU,ID],[AW,DZ,FK,GM,HU,IL],[AW,EE,FK,GM,HJ,HU,IL],[AW,EE,FK,GM,HS,HU,ID],[AW,BQ,EE,FK,GM,HJ,HU],[AW,DT,FK,HG,HU,ID],[AW,BH,FK,HG,HU,ID],[AW,EE,HG,HU,ID,IM],[AW,EE,FK,GZ,HG,HU,ID],[AW,EE,FK,HA,HG,HU,ID],[G,AW,EE,FK,HG,HU,ID],[AW,EE,FK,HG,HJ,HU,ID],[H,AW,EE,FK,HG,HU,ID],[AW,EE,FK,FN,GM,HU,ID],[AR,AW,EE,FK,GM,HJ,ID],[AW,EC,FK,GM,HU,ID],[AW,BS,FK,GM,HU,ID],[AW,EE,FK,GM,HT,HU,ID],[AW,EE,FJ,FK,GM,HU,ID],[AW,EE,FK,GM,HJ,HU,HZ,ID],[AW,EE,FK,GN,HU,ID],[DB,EE,FK,GM,HJ,HU,II],[DB,EE,FK,GM,HQ,HU,ID],[DB,DI,EE,FK,GM,HJ,HU],[CC,DB,FK,GM,HJ,HU,IL],[BE,DB,EE,HG,HU,ID],[D,DB,EE,HG,HU,ID],[DB,EE,GC,HA,HG,HU,ID],[DB,EE,GC,HG,HJ,HU,ID],[DB,EE,FK,GB,GM,HJ,HU],[DB,EE,FK,GM,HM,HU,ID],[D,DB,EE,FK,GM,HJ,HU],[L,DB,EE,FK,GM,HJ,HU,ID],[DB,DT,GJ,HG,HU,ID],[BH,DB,GJ,HG,HU,ID],[DB,EE,HG,HU,ID,IN],[E,DB,EE,HG,HU,ID],[DB,EE,GJ,HA,HG,HU,ID],[DB,EE,GJ,HG,HJ,HU,ID],[DB,EE,FK,GM,HL,HU,ID],[M,DB,EE,FK,GM,HJ,HU,ID],[DF,EE,FK,GM,HJ,HU,ID],[DB,EE,FK,GM,HJ,HU,IF],[DB,EE,FK,GM,HN,HU,ID],[DB,EE,FK,FV,GM,HJ,HU],[FA,FK,GM,HU,ID,IL],[B,FA,FK,GM,HU,ID],[DB,EE,GG,HG,HU,ID],[BU,DB,EE,FK,HG,HU,ID],[DB,DX,FK,HG,HU,ID,IL],[BL,DB,EE,FK,HG,HU,ID],[BH,DB,DX,FK,HG,HU,ID],[DB,DX,EE,FK,HA,HG,HU,ID],[DB,DX,EP,FK,GM,HU,ID],[DB,EE,EG,FK,HG,HU,ID],[B,BO,DB,FK,HG,HU,ID],[DB,DV,EE,FK,HG,HU,ID],[BO,DB,DT,FK,HG,HU,ID],[BO,DB,EE,FK,HA,HG,HU,ID],[FD,FK,GM,HU,ID,IL],[EE,FD,FK,GM,HJ,HU,ID],[DB,EE,GI,HG,HU,ID]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l7_1 : LevelN true n51_T 7 n51_d7_1 :=
  levelStep_fast (nl := 122) (nx := n51_x6) (hintZip n51_h 2846 (hintWords 32 102 [0x12589525f97e9bc6ffbfeffb97e5bde374dff7b5ca5bdef7ba6258c4a92a4a5294b72a4b0841290c7370e736f8425f94218843608421c932408631010244843f,0x4221485208822009f20080200852008027c4027e94f9685f97e5fafeb5ad6b5ad6b594a65acab2acab2aca5298ab5ad6b5ad6b5ad652ad6b5ad6b5ad694c629,0x108423e86fd04fb5ad6fdbf2b5b26d7ed949a0690046b5a46900dffff6ffedfb7fff423fff905f27ffffffff07fe02fca02fcb607fe0318c6318a62980206844,0xab87d70fae0b2c0abfd29f2c0b02c0b0f9bf4fffffffe06f98a6298a62c0c537ca6f97ffffffffffe52fffffffff343ff45bf6fffe82209f4a10941102423e8,0x3fffffff5ffebfffffffff4350dfa7ff437fffffebfffebfafebfffeb4fffffffcb02c0b02c3f2ffffffffff87fe55956559570314ab5956b82e0b82e0b840b0,0x3f0fffffffe1ffd7f5ffff5ffe1059565fffff843ebfae10fc0bf840bffffe52c3ffffff0ffebfac20b2acbfffd7f5c21f856bffffffffffffffffffffffffff,0xbfffffffd7f5ffff5fffff59565ffffffffebfaffffffff814bfffffffc3f4fc214a7ff0852052ffffffffffc3f5fffffad7e55acabffd7ff97f02fe052ffff,0x1bf6b5b56b5bffb5ad6b5ad6a3edfa0a847fff47fe84100441104fa3ffffffffffffa7ff4a53ffa7fffffffff9605ffebffd4ab5957ffafffffffffffffffcbf,0x7fe0000000000000000003e00027ffccbf2fcbf2fffffffffffcdf298bf113e411044290a4113e4113e411044f90a4113e41089f6b6ad6fff6b59ad,0x3e86fdad6ffed6c0ad6d5bf6b4802348d259adfa1bf6b5adfb7e56b7edafdbffb480235ad234896cfff9cffffffffffffffffffffffffffffffc1ff800000000,0x8d53419ce7273dbf66318839099cfff39b7f3697e5836056cfff9b7ff6fe05816132fcad2a5a5294a92a4b06fdad6b5b0695b06c1a9841bfab5adffd286b7ff,0x16e5b96b5ad6bfad6b5ad6b5ad6b5ad6b5fedffdbf6fffe847fffffffffa2dfb7fff4110446728264484210746728fa8f951d4a52bea0954a62ae15318a2014a,0x3f5fd6bff8c75afebfa7fee739ce73bee739ce739cb739ce73bff739dffffe3f8fe3f8feb5ad7f5ad6b5fd6b5ad7f5fd6b5ad7f5ad6b5fd6b5ad6b5ad7f5ad6b,0x3fffffe1f8c3f1843ffffe3ffdc370c63fd7e318fe3ffd7f5ffe3ffe10ffe031ffff5feb058e10fb9ce77dce739df70fe3fb9ce77ddffffff18feefb9ce739df,0x2e1556bf528805354a2354d4fd1ff8508ce519c8d08ffd01ffc4847f3947fffffffffffffffc3f0ffeefbbffafea3ffebffffebfafffffffffffff5febf5ffff,0x611846129426298a6298ab594661856158561584a508421094cb304bffd4f9cfce7ffc21ffc21ffffff885ffff39ffd39ce727f9cea3e5475294afa82552bea,0x210b82e0ac2b084210ad6b0afffffca328ca328c3f5ac2b0ac2b0aca55842b0ac2b0ac2528421084ab2acab2ac6b2aca12ad650957fa53e5194651946130c61,0x3eb1acc6739ce5bbebfafeb1ad7f5996b739ce739df739ce739ce5b9ce739dffb9ce739ce085ce739c170423085ce08dc11846e5b9ce7396b5ad6b0846b5842e,0x1c137ccbf84dffffeb2acbffb1815857fffffff96832fc652fffff8e8170dc118c26a0d6308fff18d655946cffc2b0afe3ffdce739ce7387f1fd6e739ce59966,0x3e10b188390934e529ce7294ffe50943ff86e1bfffff8080264992353f0b7ea3e5475294afa82552beab854637ce6528805288d534dfa53fffd29ffffe5f97ee,0x3ff37fe617ffc173ffe70001705c1705c17128ffc28467282646847fe80ffe4220e84a8f951d4a52bea0954afaae15318a4a880529aa2354d4e727b1cfff843f,0x254ffe92fca92fcb637fe6318c6318a629844f9044110442904411382f88822148520882208841108217f9fff129fffe9e7ffc4ffe9fff5fe7ffc4ffe6f9b46,0x3e6314b47b974297f5b98230d2e62996ea15610aff4a7ca328ca328c2e1b82308c23184a5184c5314c5314652946558cab094340fc3f0fc25287e108c2129be6,0x1e5294a5294bf2bcd4298bf294a5ffca52b8bf28cab294a3094b5b94a5294a12aca57d29fa7e9fffffff9a86a14c55afe631bfff9be6fd3f4f9a9f318b4298df,0x1c5f94bfade41187f75ffeb5ad7f2be4b2ffe1ac97ff8572918c4fe72840001084203041ce0686a7cb2fb3e3f97e560e1f350a62fd65294a5184bffc0ab29685,0xdf33d6b59bff31a94294a5084cfffdff7be5f7cbf25ad6bfb9df30ca55aee10dcab5956bffe520ac2bfffe6fffff297f2ffd6b33fe6318c691bffa53ff5accf,0x324c9108fa3e81209c4008d4c6318c63144631fa2318c5118a3ffffe318c5118a3e6f1bdf37bc68a22844508e20481204812048123e6ffccb67fe3fafeb351e6,0xfd29f28ca328ca30b86e08c2308c6129461314c5314c5294a558cab094340fc3f0fc25287e108c2129be609728467398a2df404a8b69170a3ff]) (hintWords 512 56 [0x188c06030170b85c4422064bc5e3e0b85c44220c46030181ecf67b3d8b85c2e171285c2e2211088452211088171e0f4aa552a98882411f8fe004320864865e,0x40188c47f2f178c4623e0f4f9022f1f8aa5e3f178fc5e3f154bc7e2f1f2025e3e978fa5e3e978fa5e3e978ae7d2b9f4ae7d2b9f4ae7d2b95cbc572f1f4ae46,0x2f178aa5e2f208aa572b905026240a04c46240a04c45e3120502552f178c48140954c45e2a978ab0331189028131188c48140988aa5e2f15cc4802ba00c480,0x3121d0f0984188c46f3e188c46231179025e4095caf078318907053e1f208622f188aa622f154bc622a954bc4f278f4aa502815cae5f3e1f0c462821f10455,0x86988c4622f178ae573e188c47c3e1f0c46285418d26986410c46242a14bc8a2ac2cbc42448c06102808f47a884415cae88440d46a6285188bc8131204bc84,0x2211088442f178bc5e22111185e46179185e2f110bc442f179168542910d28522178bc552a910bc76311f0c4623141d028122a10c43d31188c462311bcc50e,0x22110887c3d154884442c2c725e4321888552f17888443d178bc5e2a954884422110bc7a2f1e8bc5e221111a5e469791a552f154bd032a954bc5e221108844,0x4995cae5d2b95cba572b95cae574a174ae914424510884424522572b95cae572b974ae2e472386230180c05229148a4942e171184430110c05c24120b85c44,0x4c95cae88381c110704895ce071389bd2c91381c1107048a44c491489c4e2913143ce26238a6130572ba20cc5028198ae66389c4cd1087a4522574995d2657,0x4ea4622341a26934974ba552b101225468951a2552a2e4d25d389b4d2692e974aa545c3438988c471389c4c46248a452e9748a4620954a9c62270388892299,0x890d13497172753a9d4ea4522974ba45231248889225128a452270380f47a9148a45229d4ea449c4e27138cc551ea45223d49a4d26624a174ae9d48a75223d,0x2b95d44a25129144a25128944a25128944165128944a21629058a251289442c51a9146a35128944a24d2692e97110c134974d2692e974d2692e971a8d45e2f,0x2bc68783c110887a3c1e2a954aa49a4cba3c52c5a291889c64bea92b95e31152b95e26258bc594ea753a9d4d152b95d26a349a8628222b95e269d489553a55,0xf122552a954ae57110886b1d17c7458220a8885822488649e4f8e0f078aa2b95cfa7d8e244791b1e24d26ad56ab0ae57552a87857])) n51_cfg n51_l6 n51_len6 rfl (by decide +kernel)
def n51_d7_2 := [[BP,DB,EE,FK,HG,HU,ID],[DB,DZ,FK,GM,HJ,HU,IL],[BI,DB,EE,FK,HG,HU,ID],[DB,DZ,EE,FK,GZ,HG,HU,ID],[DB,DZ,EE,FK,HA,HG,HU,ID],[DB,DZ,EE,FK,HG,HJ,HU,ID],[DB,DZ,EE,FK,GM,HU,HZ,ID],[DB,EE,FK,GM,HA,HU,IL],[DB,EE,FK,GM,HD,HU,ID],[DB,DT,FK,HG,HU,ID,IL],[DB,EE,FK,GZ,HG,HU,ID,IL],[DB,EE,FK,HA,HG,HU,IL],[DB,EE,FK,HD,HG,HU,ID],[DB,EE,FK,HG,HJ,HU,IL],[DB,EE,FK,HG,HS,HU,ID],[AR,DB,EE,FK,GM,HJ,IL],[AR,DB,EE,FK,GM,HS,ID],[DB,DW,FK,GM,HJ,HU,IL],[DB,EE,FK,GM,HJ,HU,HZ,IL],[DB,EE,FK,GM,HS,HU,IA,ID],[DC,EE,FK,GM,HJ,HU,ID],[DB,EE,FL,HG,HU,ID],[DB,EE,FK,HG,HP,HU,ID],[AR,DB,EE,FK,GM,HP,ID],[DB,EE,FK,GM,HC,HU,ID],[DB,EE,FK,HC,HG,HU,ID],[B,BH,DB,FK,HG,HU,ID],[B,DB,EE,FK,GZ,HG,HU,ID],[DB,EE,FW,HG,HU,ID],[DB,DY,EE,FK,HG,HU,ID],[BQ,DB,EE,FK,GM,HA,HU],[DB,DU,EE,FK,HG,HU,ID],[BQ,DB,EE,FK,GZ,HG,HU,ID],[BQ,DB,EE,FK,HA,HG,HU,ID],[BQ,DB,EE,FK,HA,HG,HU],[G,BQ,DB,EE,FK,HG,HU],[BQ,DB,EE,FK,HG,HJ,HU,ID],[BQ,DB,EE,FK,HG,HJ,HU],[H,BQ,DB,EE,FK,HG,HU],[AR,BQ,DB,EE,FK,GM,HJ],[BQ,DB,EE,FK,GM,HU,HZ,ID],[J,BQ,DB,FK,GM,HJ,HU],[BQ,DB,EE,FK,GM,HJ,HU,HZ],[DB,EE,FK,GM,HA,HI,HU,ID],[R,DB,EE,FK,GM,HA,HU,ID],[DB,EE,FK,GM,HK,ID],[BY,DB,EE,FK,HG,HU,ID],[CA,DB,EE,FK,HG,HU,ID],[DB,DT,EE,FK,HG,HJ,HU,ID],[DB,EE,EH,FK,HG,HU,ID],[DB,EE,EI,FK,HG,HU,ID],[BH,DB,EE,FK,HG,HJ,HU,ID],[BS,DB,EE,HG,HU,ID],[DB,EE,HA,HG,HU,ID,IM],[DB,EE,HA,HG,HU,IM],[G,DB,EE,HG,HU,IM],[DB,EE,HG,HJ,HU,ID,IM],[DB,EE,FK,GW,HG,HU,ID],[DB,DS,EE,FK,HA,HG,HU,ID],[DB,EE,FK,HA,HG,HI,HU,ID],[R,DB,EE,FK,HA,HG,HU,ID],[BG,DB,EE,FK,HA,HG,HU,ID],[DB,EE,HA,HE,HG,HU,ID],[DB,EE,FK,GW,HA,HG,HU,ID]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l7_2 : LevelN true n51_T 7 n51_d7_2 :=
  levelStep_fast (nl := 122) (nx := n51_x6) (hintZip n51_h 2047 (hintWords 32 102 [0xa5297ff294ae2acaf2fca528c252d6e5294a5284ab3a0e8b7eccfb0e8ffd08ffd08f908847d08ffcd4f98c6f98a531bff31a4e72ca5f94bfb84372ad655842b,0x324c93ffffe52ffca5b58a5ffdcc085df63108ffd0441108fffffffe44093e137d8597fef595e567fffa3a8c2cbff1aca32b070f97e5797e387cbf350a6297e5,0x3ffffffffffef73beeffc6b37ca5a7e9f2969f0fc7f0ffff350d4298bf32d6b37fffffcdf37d9f410e85672a73bff2b8356142e705d71fc376325f410045ad6b,0x18cfffff2fcbfffffffffffffd9f73bff295c3fbdff739cefb02e75c7f0de5f5ad655956bffc2b0afff9499f297ff297ff7382e1b83f63becfffffffcbf2ffff,0x14a57d8a5014d65ad6633f6ffed6fdbf6b1cf6fb2ce73cae7b9ccfffe5f97ee73181ab2e3f86ff62d6b2acb2fad7ff85615fff293decfb9ccffffffb9cc633ff,0xa1f8423084a6f9825c9cf9ce4e7b7ca1286cc0dc37633e701004c93246a54cba94af9d96ffd3f4ffffffffafffe9fffffffc9ffffffffd4aba94c636ca3a947,0x1ce7b9cf294a52fcbf738c60dc37f98c629565597e63182b0afff3198e730ae28ca328c2e7382308c23184a5184c5714c5314652946558cab0942e0fc3f0fc25,0xa5738a6194252d4b7297e5294a5294a5094abffca541ca85672a717e529495294ae70485b98a52fca5214852e499214bf52aea518c6334ca3a947529453288a,0x615996659966584235ac2e08c2b0ac2b0ac21087e108c210d1740acb22ffe5797e387fff29bff2fcb2294a5f9565f94a5294612c165294a5717e52b8a32bcbf,0x11ffa10847fe822088ffd0440d08420a84202862108a529fa53ffa516b5acce7156bf94b4b84372b965ffe940ac2ba529408c6118c2308c2e1b82308c2318421,0x29ff97e5ffffffffffa14b429463350230d18cffe94a3a8c32e832946ba0ff4fd1745fc74fd294a7ff4a2d6b599c52fe8fa2d7718681ade8572cbffd28158576,0x294a14b4a529fffffffffffffcbf2ffffffff47be85799e6ffe9463294a1bec32e942accba53fffffffa529f296811868e77ffffd294fd1ce294a5fffffa53ff,0x1b39b53369688413e86011f43092fa108f9ff6fffe945bf6d23fffa104423e84fd0947cd90a2d6ffed6b59f6b7ce9b7ff6b2536fffffffe947d29fa51cefd3ff,0x215bfef79a8f31be5298dff98df73be52bca55dc21b956b2ac2159d4751ce73abff51ce73a99f533ff67fe939ce73a92957ffffa7ff49da76a9ad57dbf6cdbf,0x25f2b8ab294a52d6e528c2529645294a5294ab5ffe5584a52987f2cbff67dff2fcacfffffa7e9f353e63168531bff318a5a3e9fa14abadcc118697194cb750ab,0x16b5ad6e739cb5ad6ba2d6b5adce72d6b5ad661fcabffd9ffbcab2afec296942fd65f95e5294a5adca5184a5297e5294a528ca52ffe5a957f284a52bfe52cbe5,0x3fffc3f73bee77dce70c2e739c1f8feef843ffffee751d473a94350df705c1f86a1afe9473a83a39dfa0fe3fadce7396b5ad6b5ad6b7396b5ad6b5ad6bfad6b,0x2830846108421f87e108421ffe81fb9c10b9ce739ce70dce739ce7042e184230842108c231fc7ffffee73be308c23fd3f418423fd3f4084210fc3f084210fc3f,0x1ff7bdff7ffffffdff0d7f71fc37ffd65597ff0ac2bfffff739cefb9cefbbeefb9cefbbfff87e1fd1d4750d437dc1a86bfa3821738210b82118474705c175294,0x3ff60fff0b9c1f8c2e1b82e7043ffffee739ce77fff1fe9fa7fff187e1fffffa7fff59685a0e86a7fe5f8d8b60e1f2b0bf70e9ffafffa1a9f2ffff5b070ffdff,0x7fef7fdff]) (hintWords 512 56 [0x58891602458a4d2693498b0582458090582c2793dc24f27c78ab1e180f5226f1a93c7a5f1eab8c63d5495cae3d110887229148a4531d1e0f53eaa2b95c783d,0x584a646249445d269349a4e4eb75849a44249293c9f1627ac09f2427138a0504c2609e4f7193c9eb091c895ce290c8160b359acd66b28f9f4fa572ba4d4693,0x148a45229148a45330149ed76b6160a452e5182d64eb65b4be472e12485269349a4c792a5aad65b22960906030128c2563090144a2994c8c060e4180c254b1,0x278b26a1935cd126932bba666ae31af97c572baa4af321e4ce34572b8917abb1e4cc49322b95cc4623115cae2417cba582e740a4522914888522295cc45239,0x114fc605128a653230184dc613e121ad8ac562310dc8743cf6784f60afe77381108a7539279389c984c13c9f3527940a0bf9c2ba6e1935cd92693110b0444f,0xa2a5cd2974ba5d2e974b9a4d2974ba5d2e694bbacbe19750c281445788a88229f8ba633e180c058c018090d6c964b2190671850e84c0605067030180c28022,0x761fd8c9148ab95c916331922623f98a969148c0c6091810c29422110f55293499769491a4a4d272048d1e8d45a4246026f1ad1d7e222b95e8b468f95cae3c,0x5f8f4be976925e9b4c68a452e971134523389134522d148c11dac657abd8c9148a5d2e9148988c47f3f988fe7f572458cc648d2d22c61e8f4fe7f3f9fcaa7f,0x695369e9168a45229148a458cc648cea4a3d0c864fe7f331fcfe55780f4324f69ce5a6ef2f8f4324fa73ba494e])) n51_cfg n51_l6 n51_len6 rfl (by decide +kernel)
def n51_d7_3 := [[U,DB,EE,FK,HA,HG,HU,ID],[U,DB,EE,FK,HG,HU,ID],[DB,EE,FK,HA,HG,HJ,HU,ID],[DB,EE,FK,HA,HG,HJ,HU],[H,DB,EE,FK,HA,HG,HU],[DB,EE,FK,HG,HK,HU,ID],[DB,EE,FK,HG,HK,ID],[G,DB,EE,FK,HG,HJ,HU],[DB,DW,EE,FK,HG,HJ,HU,ID],[DB,EE,FK,HG,HJ,HU,HX,ID],[J,DB,EE,FK,HG,HJ,HU,ID],[BN,DB,EE,FK,HG,HJ,HU,ID],[DB,EE,HG,HJ,HU,HZ,ID],[DB,EE,HG,HU,HZ,ID],[DB,EE,FK,GW,HG,HJ,HU,ID],[P,DB,EE,FK,HG,HJ,HU,ID],[P,DB,EE,FK,HG,HU,ID],[DB,EE,FK,HB,HG,HU,ID],[DB,EE,FK,HB,HU,ID],[AR,DB,EE,GM,HJ,HZ,ID],[EE,EZ,FK,GM,HJ,HU,ID],[DB,DW,FK,GM,HU,HX,ID],[DB,DW,EE,FK,GM,HU,HZ,ID],[DB,EE,FK,GM,HU,HX,HZ,ID],[DD,EE,FK,GM,HJ,HU,ID],[J,DB,EE,FK,GM,HU,HZ,ID],[BN,DB,EE,FK,GM,HU,HZ,ID],[DB,EE,FK,GN,HJ,ID],[AN,DB,EE,FK,HU,ID]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l7_3 : LevelN true n51_T 7 n51_d7_3 :=
  levelStep_fast (nl := 122) (nx := n51_x6) (hintZip n51_h 935 (hintWords 32 102 [0xaf1bc6f67fe1f8fe17fffffffffffffffffff633ff1fde578dfffb06efbfef7bdfffbfffffffffffe3738affb1ff295eeb84372ad655842bffdfffffef2b06f,0x1e573dcefbfef2bcaf73beffb03565c7f0ddecfb3f47d1655959fffdff0ac2b67fff7bdef739ec77fff67d9fffdec614657bde10b3fffbd9f7fdff2fde5fbdef,0x3e17b3ff67fff67fff63def7bdef639ccfbdce67dce67fffffdce7399f633ff67d9ffd1cc753f4fd3fffd18cffff4fb9dfffffffffff633ffffe9ffffff7b9cc,0x3ff0fdcefb19ffffffab18c67ffffffe1f87fffffffffffff87e1ffff2fffebfd0acf9bfff97ef62d9fffdec2b3f2ffd7ff9bff2ffff5b3fffb9dff94bff8583,0x2b7f956b2ac215ffeffffef7b3e5fb3ff7bfe5ffd9f0b86e08fecffc6108c231846308c211842308fec67d630ac23fffff184230b03ff84230843f0fc210843f,0x3ff633ff67e9ffffff7b9cc7bdef2b9c378caf739ce7b0370dfecfd1f45956567fff7fc2b0ad9fffdff7ffeffffff7fffffffffffdee2bd8ff8cbf73ff7187e1,0x14ad2ae157fea2354847d1f50944e2b8a6a7eafaad66d94a5294a57dee731ee733ef7fd8e739cc63dec1b1c3633f4731d4fd1f4fd3f46329f653ee77fff7ffff,0x1b36ce6d4cdbf37fff27fec2048c0fc394a739ca536d14250db41b86ffffffc270992648d4dc81486df027ff97c2447fe857eca5294ae29aa521595294afa825,0x3fffbff7086e1f86018060108421fc3e185c370dc3708c61b86e1084213bfff39feaffd5f39fea67d4cffd9ffa7e739fea4a549ffd294a53f6fdaa6b55f6fdb3,0xc7ffec606e1b86e1bffff]) (hintWords 512 56 [0x48c1de64f281412ed24bd4aa0974bb5522226b2449e4f180c1aa9128141aa91833c9a54fa8b552291a8b5122919dc99a8916a2460af1a6a52a094a6a45a891,0x4bb492ed24ba5d9e971225e7a3d1e8f52e974b8f52e62349a8d26a349a52e9734a5d109734c24d2f5351a52e974ba5d233c1ea44d46934a4610f44899cce91,0x48a46812c1ea46af56aad50e0702a95616f9ab8c1b03c48d5a7ed97c244de3548d5461537bd525753508f5226f1aa5d2e974ba44dc6e48a1d0e91853d86097,0x48d065ada48b69230c7db492f4c48b6aa4d2a636922971134a995168a4522c6632467d1e48b198c912a95d8c552a955f455633192e97633192291112452e97,0x17d55fd542a88aa6dc110886b3017aed2e974a252863d1e8f47a62311ccc46239988e66231220c50e313f4e662a10f5227331189230d7e53d2e976d2452e97,0x174ba35ae9746b489acd6ba2ac01badd6e890d2dd6ea69346934a69badd349a5badd349a6af56a20e5feaf2a8d46a2f])) n51_cfg n51_l6 n51_len6 rfl (by decide +kernel)
def n51_d7 : List (List Nat) := ((n51_d7_0 ++ n51_d7_1) ++ (n51_d7_2 ++ n51_d7_3))
theorem n51_l7 : LevelN true n51_T 7 n51_d7 := (LevelN_append (LevelN_append n51_l7_0 n51_l7_1) (LevelN_append n51_l7_2 n51_l7_3))
def n51_x7 := toC16 n51_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len7 : 221 = n51_d7.length := by decide +kernel
def n51_d8_0 := [[EE,FE,FK,GM,HU,ID],[DB,DZ,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HU,ID,IL],[DB,FE,FK,GM,HU,ID,IL],[B,DB,FE,FK,GM,HU,ID],[DB,EE,EY,FK,GM,HU,ID],[DB,EE,FB,FK,GM,HU,ID],[C,DB,EE,FK,GM,HU,ID],[DB,EE,FE,FK,GM,HJ,HU,ID],[EE,FE,FK,GJ,GM,HU,ID],[AK,EE,FE,FK,GM,HU,ID],[EE,FE,FK,GM,GV,HU,ID],[Z,EE,FE,FK,GM,HU,ID],[DX,EE,FE,FK,GM,HU,ID],[BO,EE,FE,FK,GM,HU,ID],[DZ,EE,FE,FK,GM,HU,ID],[EE,FE,FK,GM,HU,ID,IL],[FE,FK,GM,HU,ID,IL],[B,EE,FE,FK,GM,HU,ID],[B,FE,FK,GM,HU,ID],[BQ,EE,FE,FK,GM,HU,ID],[EE,EY,FE,FK,GM,HU,ID],[EE,FB,FE,FK,GM,HU,ID],[C,EE,FE,FK,GM,HU,ID],[EE,FE,FK,GM,HG,HU,ID],[EE,FE,FK,HG,HU,ID],[AM,EE,FE,FK,HU,ID],[AR,EE,FE,FK,GM,HU,ID],[EE,FE,FK,GM,HU,ID,IM],[AS,EE,FE,FK,GM,HU,ID],[EE,FE,FK,GM,HU,ID,IO],[AE,EE,FE,FK,GM,HU,ID],[EE,FE,FK,GM,HJ,HU,ID],[H,EE,FE,FK,GM,HU,ID],[AW,EE,FK,GJ,GM,HU,ID],[AK,AW,EE,FK,GM,HU,ID],[AW,DX,EE,FK,GM,HU,ID],[AW,BO,EE,FK,GM,HU,ID],[AW,DZ,EE,FK,GM,HU,ID],[AW,EE,FK,GM,HU,ID,IL],[B,AW,EE,FK,GM,HU,ID],[AW,BQ,EE,FK,GM,HU,ID],[AW,EE,FK,HG,HU,ID],[AR,AW,EE,FK,GM,HU,ID],[AW,EE,FK,GM,HU,ID,IM],[AS,AW,EE,FK,GM,HU,ID],[AW,EE,FK,GM,HJ,HU,ID],[H,AW,EE,FK,GM,HU,ID],[DB,DH,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HU,ID,II],[DB,DI,EE,FK,GM,HU,ID],[CC,DB,FK,GM,HU,ID,IL],[B,CC,DB,FK,GM,HU,ID],[CC,DB,EE,FK,GM,HJ,HU,ID],[DB,DO,EE,FK,GM,HU,ID],[BE,DB,EE,FK,GM,HU,ID],[DB,EE,GC,HG,HU,ID],[DB,EE,FK,GA,GM,HU,ID],[DB,EE,FK,GB,GM,HU,ID],[D,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GC,GM,HJ,HU,ID],[DB,EB,EE,FK,GM,HU,ID],[BR,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HJ,HU,ID,IJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l8_0 : LevelN true n51_T 8 n51_d8_0 :=
  levelStep_fast (nl := 221) (nx := n51_x7) (hintZip n51_h 6658 (hintWords 32 102 [0x4439c8822082208822148220884110442089d1009b1088026929ffd29ffffafe0c9360da363e6c60c048360d8360d8360d80c0f8be010040100401004016fa0,0xe739ce039ce73800000000000000000007c00001073a1072a0bf2d9073a0c6318c6298a6020e4380e020085214802008002342111e21106511205192a219062,0x70000700007000070000000039cef39ce73fce739cff3c0e739ce339ce73fffff8ce739cf539ce73b0cc33186630c701ce739ce038000024000000000000,0x1120051046209ce31fcc11882718cfffffc11882718ce5e97a5ff4a5e000118f400000008c7f300000003e00000000000003b1046310001c046318801c0001c,0x2319fffafce319fcda37fe6ffcc2012332080407c802008020082144918cc8214c8214c8214c8214c8214c8214c821100088882208822088220844e804489044,0x32751f3f5000a1e60a8646aae46a1e6aa07c9f0100a2032a0100401004028440104acf49bc904ad13626ab79267e4ce09bc904ad009bd8880513a4d90938c673,0x8993f30008020080200802008024ce4efc04110484912241044110441105826c441112726f6220084f93642655957fffffd59fe55f963f856719563f2c625f,0x8739fe7391e73906739207392a73906739044390043900721c9b11c87222734227347ffffa2539c91f963f8fcb18f8008ffde47ffe41fe0487c64ac8641e2a4,0x2c2b641f20bf90589fffffffffe94a7bf6a5a739ce739cfffffe739cec3b18c6318c63180390e720080200802008021c4721ce726c4414c82208822088499124,0x20080c000000000010002000000004c000000cce79ce673ffee1b87ff0dc37ffd073a14f7a80acffe407f3f513ef7fffffb3f3fcfe017c80f808d6fd29fdb5f,0x92108922889228880007e21104226929ffc290fc3f080260002600026000260002608026084c1304c1318260ffe608402084010040100421080200802008401,0xa00140501400280a02fc05b9405000094a5250942509421304c1304c6094c508481204812048520481200444808020085214860000111042224422244224842,0x422000535c4435c44f88441089f4a7e02a4002fc002e8002fc05497e5f97e0117f74dff7fde570140535e572c8b7b82e0b82e005c0501417b80a505ef7bdc1f,0x3e5113e5110c2110c2113a2110422252949525497e5f9ae6b9ae6b9ae5316f725c9725c972149725c80111202008027c0501444b900410889108891089f1089f,0xf800030000900000000000000000094a52549525f96c6318c6318c6314c53008020080200852008020044480800089a000a42900401042224422244220000,0x9f28886108861089f1089f1089a4a6df4a7f6ffed2324d6348d291a523000000000000000000000000d0000068000000000000000000001a0000900002003e0,0x240002400024000240002400001294a4a92a4bf2d8c6318c6318c6298a60100401004010a401004000444800020085214802008211000068422684227ca2,0x1f0481e00a3a002208fc094c63f4fc008823f026314fffffc8008822602631348d234be6948c000220880000462000000000000000000000003f10452000009,0xc01104220011d0844d0844f9444f94443084430844f88441089ffc7f18ffff8c7fffc63ffc63fffffff463ef463effbfefffdfff81d8c7e007e31ffc1f07c1f,0x3e2d0be2f8be2f88dffc751d47f1fc4d1347ff1263149625497e5b1a31318c6318c5314c024480200802148020089003f104444d0044d0044f9444f944430044,0x120000000000000000000000000010009000090000900009000060000900000000000001f0001a8c7ff8c7fffebfe8c4df368dff9bff30a31,0x99c137927f292273f20019fe7e4fe7e436704c64c4de880f93e02000406480200802009be900411004111294a7e94a529fffff4992691a46948d29180000000,0x3ff27fff21a582630622524003e4ffc0020080200802008026fe4013ff113ff01044cdb36ffffffdb3fcdb12c4b16ce336c7e58c4b3f26f2406744d833bc933f,0x11fa524d2524fa524fa52432524c24c4da482274112009f1449f4a7ff4a7ffffff89253296258963f2c62400248900004010040101826c040001ffe89affc9f,0xbf280a2280a22c8a62c8a62fee5f84b0841318a5318a7ffffd298c649c7b1ec7fd8c79200022926c0407c8020080200800449f882240100401004010049cc80,0xd8fcbfffffe54fd25fffe5d7f45fffe5f87e5f87e5f87e5f84c628717f86e1b86fff87ffc04c5f9821c0701f87000e0a02e03f0e0bf2e03f087e10cbe5fc8b2,0xd2f9a5f37e4691a46318c6c7e5ffffffffff8fe3ffffcd291bfffffffffffffff1837f06c1b06fe31fc7f1fc7f1fc7f1f34bff34be6fc8d2348d2348d831be6,0x21c0421c0701c6838b0421084210cbe6fc8d6358c137c26084dffffff4853ff84c637c3f0fc3f0eb41c0401007011180105841fffffc1b06c1b06fe3f8fe3f8,0x1380a4268a4c609826c0701fff0108029080380862148701c0421084210812208022326318c4c9324c132426084d39cffab6bf6f87e1f87e109826d18da098d8,0x21084210853e3792691a4609be130426fffe631bfed075ef87e1f87e1f85290e020080380fc5e3003f07bc2098d1d2521487e94c629f8521487e148621f87e1,0x237fdff7fdcbf2dc1749405fdef1ba6ffbfee52def7bdc0511405115312c62549525294a5b95258421f4a7ff0a43f0fc29319213182609b010e0210a4380e038,0x13f2fd25f97e5294a5b97e58421ffffffd175ff952929aff2fee62fee0282ff2fc5f280bf07ca22a531d2525497e94c6294fca92a629fa4bf2fff73152535d37,0x35fb02dff83ffb7ffffffffffd3f4ffff4a6c9b2416ffc49ffc16127e9fa7e9fa7bdffd29fa7e9497ff2ffff2fff74dff7fdff72fcb7ba6ffbfeffb94b7bdef7,0x1298fd29ffd294c7ff4a53132531fa4d1fa411025311241102451d69294e93ad69294fd29ffedafeadfb7fffffedf4a7ffb6bfab7ec6fffe6b7ffffffff4a7f6,0x150000000000000000000000000000000000000009d25314a5318a6dfd59318a6ded5bfff7ffe4c629b6bf6fffffffffe4a631fc5314a5294a5294a5294ce73,0x449084490844f9444814440000211302113494ffff4ffffffc009800030000300003000080000303f5fd7f5fd4df37fff37fe01000000000000000000000000,0x4430844108822088d234822148220882113e2111294a4bf2fcbf2fff5fd7f5fd4df298bf0100401004290a4a800000882208822089f2148227c821112211262,0x1a0681ad035a0681a0681a00000d0340d0352d4b4a92a5bf2b4c6319a6334c6298a6008890100d113400148521804008891089310880037e511205112a2,0x422208820882208852088220844f8844d352dfa53f6ffed9192669a4d948d29181a00000d0000001a00000000012068006cc006880df800d8000da800df800d,0x3e0f800007c1f00000000000000007c000227342265417e5b2273418c6318c5314c04089f9800020085214860100220008d0844d0844f944481444a884430844,0x205112a2110c21104227c422005fd001f07fe09cffffce0007c1ff827ffcffffffe007c1fa827ffce4691a5f34a4600000003ff9800000009000000000000000,0x100401004010000008020080227ffccbf2ccbf2da7ffccc6318c6298a698000f889a0100221485200802089f20882208852088227c422001fd0844d0844f9444,0x2b0ac2bfad7f5ae31242673fa1139a3ffffd139a24691a5234a4698000001000000000000000090080848008480084800880008a800848008000004200840100,0x1bf6fdb56fdb8fffff9b67ffb6b56fff06c3ff6ffff1180d0584d0344d1340dfffff87e1f87e1fffebffd7f5fd7fffc8d2348d237e5087cdfa9be6afebfafebf,0x3ff98a73ffe69324df327f5ffea2983e2f82b3ffeb3acebfacff5ffea99cfba6ebedfffff6ffedfd7f5d56bffd5bfffffffc8d2334d66fcdffd7ffafdbf6b5ad,0x31ffd6a8fffe8d7fe8ffe0887fe89cfe230100f89004090240115aff539fe7ffce7ffce1f9fe1fffe7ffffffffe7ffcff5fceb5fd7f5ffffffffffffe6098be0,0x4dfa7e9fa7e94350dfb5bf6b44d0344d037edfb7edfb7fdfa273423f347ffffceb59fea8fd7f5fffffffd139a24691be6ffebffd508423e8fa3e8fa3f547fe8,0x1bf84e736d6736fe7568a6068262681a2689a06e9136cf53d69139b5139a3edd774d837ff87fed44e68fb75dd37edaffffab7ffffffffa27f9a1a9b340d12416,0xd565b96e5b96e40d065a0501a068153d4e7f9b67ffcdbfd367ffcdbfd37fffffff4cff3fcda94b5294a5294a66dfb5ad6b66d9b66d9b5339ce7fecdbffce70,0xcab2afa53f5672af99265672a948d29181a00000503390280000000003593a8f90284050f20543205572050f205032050320565b96814d,0x10041ce779ce739fe739ce7f9e0739ce719ce739fffffc6739ce7a9ce739d866198c3318601ce739c0739ce701c0000000000000000739ce701c0739ce700000,0x3e89cd1f348d2f9a5232260000004000000000000000080848008480081800880008a800818008e8000020e00010042008401004010040100400080010041d00,0x1ff8273ffff307fe09fff3fffff07fe09fff391a4697cd291800ffc0007fe00000000000000000000007ffc0000007000000000001f000084ce7f4227347fff,0x3ff997e5997e5b4fff998c6318c5314c227c8220882214822089300080f889a01002214852008027c422001f11044290a411044008841100411004e80442005f,0x8220882110822744026c42200999cf39cce76d14250db41b86ffffe7f9fc024901601324c912d4b7e8f9fe7fa1497a80a0092405802513e97a589fa5adffd33,0x4a52928ca328ca31d4751d475a8cb528f8020044e0080110652146400c8301382390e211382113821106511385190000106311063208822088220c8520883,0x2a31800000800000020000000c00180000080000002000000000000800000000001b00000100e0380001000010000180001000010000180000000000000003a0,0x3796fffff8fe3f8fe3f8ff5f8ea3a8ebf18c7f1fffffffffffc63fffe3f8ffffd7ffafff5ffebff8c7fafffffffffffffffffe3f8fe3f8c751d4751d6a3a8fff,0x3e35672afe4ea3e6aa18d43cd550c8d43a8ea35647955463a8c6055723cd55c1704ace5431706050b20c895c18c596e5a25344d565b968940689a0565b96e6ad,0x2a87d6a818ea8854681a2a31a0751d6a31d463020f518ea84085c12382e0862e0c081081c123831884840908120481a048120e812008120681551b1232acabe3,0x5c1f06311c4739ce73ec55156a3a886218ea2a892211ce7f9ce779ce719ce781ce7a9ce719ce711ce701ce701ce73ec4739ce8fce7f4206398d1f1fc631a3f5,0x2bfa8ff9aaabf7bffff86e1bffffffdadffc0200be9fa7ffffc5fc8335e83fffb58dffce739fe739ce719fe3f8c6739ce71d475a8ea3ffea319ce7388fc17043,0x44020e43a044e0844e084419444e1464e08641884439c882208220882214822088220882110822744026c42200999cf39cce7ffdc370a3e7f9fe8fa9ef50d59,0x1004000046c00020483a0e8020400204002060020400204002060020e73810002008e800841ce841ca82fcb641ce8318c6318a62990721ce401004290a4e0080,0xe743188b850c620e7420e810108421a86fd02465199a1084a0e7420e747ffffa0e74499264bec9498839ce74000000000000000080242100408080010040100,0x6b50a3ab28467a846727420e747fe80dd08]) (hintWords 512 56 [0x160b1c422110986e3716064362c0d86c582c0cb8dc4e16f86c66150a8c86415190c9c2e00c85432150a899be2512890482412378441c0d86436190c8642ede,0xc900723f1f8fdce191c0e06a351a8d5cce51a38844221a0d4682e700b86e391a0dc68391a0d070341c0d06a341a8dc482412091c82c1106c442c160884437,0xabc42cf00abbddc1d76bb06e4a758642aea7486432190a8642a150b86432397405c32190c86432190c86486412086432192110472390e06482411f8fc7e39,0xc86c36197bbadfa190c86432de7e0542a5a0a855f6fa0abe5f0377b8cc2a326f05c2a157b05c2a170a8e432432b05c2e167a859e8f3790542a150a8582a16,0x2e975f0ee20864321b0a86c2a15803b602190d85c6e370d86436190d86432371b8ddfc190c86c361b0c8ddd8371b85c6e1d1b86c321b0c86c36198006dfefe,0xe424390821c1c87062187087058206cba5d2e974ba5d2e974baf977b9c80410e104384321c0c86432087082430d90c36430d90c37020c86436190c904ba5d,0x218661f0e8690c323f1fc12041c860fc7e3f1fbede23f2a954ab0b3b1da14192190c321c0e07038753a9d4ea757d3c0801b0c86c321b0c86c321b0c9d4ea19,0x219047e3f1f86c861b2086c2a150c9047e190c85438412090c87150d86e281589854381b0c90483121f8fc36430d904363b888fc7e3f1f954aa55884283243,0x2186470430e06622358607214358ec7038381ac2038351a0dc691b8d0d1fc341c0d070341a8d06afd7e3cde4e98cc622f161c0e46a391b90438190c8543641,0x2f178bc5e2f178bc5e2f178bc5e2a8e4f45e2f1e8bc7a2f178bc5e2f178bd202a978bc150e056121c3c1e0f2780a9e0e4787a07036198f90e3c370e0e0381c,0xc8648844221148844221102e442aba088442248c88449111088552211032450c914aa4422110884522484884422111bc1990954ac190c86432552a864aa1c,0x2a978bc5e3d178bc5e2a954bc7a2f154ab2d2a954aa552f178aa552a978df2c37cae552937ca0aa4093954aa5521100ab2692902401d0e9bcde400ec903219,0x2a97888442f1e8bc7a2f154bc5e22178bc552f154bd272a954bc5e98110892f22110bc5e2f178884422110bc5e2f17a5c7a2f1e8bc5e3d178bc552f154bc5e,0x1b8dc6e371b8dc38372f1e8bc7a2f178bc5e2a978bc552f178bc7a2f178bc552a978f4552a978aa5599218aa862a954bc5e2a9790c44221126244221788844,0xc88858229b4d4482412090582c161108844229108886211150d2c2121888442211084559a154845521108ab2e2aa28ab3321109152b2122a49221c8e47239,0x4924a72191a8d45d38174dc5d35170886a1c1a2391c8e47a391c8e4705d1c8e472391c8e9c2391c8e470651e1947a391c8e4723d1c8e472391c8e6f4dc5822,0x1ba49249148a21233c444ed22919d174ba204995d26574995d26574995e72572e95cba572b874ba572b874ba570e974ba572b874ae5d2b95d2237488dd2492,0x482416064481912090489a4d4fd2b3d4ad0068221125d2e351acf07035178bc6e341a0dc68911a0d068341b8d27e92494e8493e1bcf52492])) n51_cfg n51_l7 n51_len7 rfl (by decide +kernel)
def n51_d8_1 := [[DB,EE,FK,GM,HR,HU,ID],[DB,EE,ET,FK,GM,HU,ID],[CM,DB,EE,FK,GM,HU,ID],[CZ,DB,EE,FK,GM,HU,ID],[CK,DB,EE,FK,GM,HJ,HU,ID],[AK,DB,EE,GJ,GM,HU,ID],[DB,EE,GJ,GM,HG,HU,ID],[DB,EE,GJ,HG,HU,ID],[DB,EE,FK,GF,GM,HU,ID],[DB,EE,FK,GH,GM,HU,ID],[DB,EE,FK,GM,HU,ID,IN],[E,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GJ,GM,HJ,HU,ID],[AK,DF,EE,FK,GM,HU,ID],[DF,EE,FK,GM,HU,ID],[AK,CT,EE,FK,GM,HU,ID],[AI,DB,EE,FK,GM,HU,ID],[DB,EE,FK,FT,GM,HU,ID],[AJ,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HU,ID,IF],[DB,EE,FK,FV,GM,HU,ID],[AK,DB,EE,FK,GM,HJ,HU,ID],[AP,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GM,GU,HU,ID],[F,DB,EE,FK,GM,HU,ID],[DE,EE,FK,GM,HU,ID],[DB,EE,FK,FP,GM,HU,ID],[DB,EE,FK,GM,HU,ID,IE],[DB,EE,FK,GM,GR,HU,ID],[DX,EE,FA,FK,GM,HU,ID],[EE,FA,FK,GM,HU,ID],[AZ,DX,EE,FK,GM,HU,ID],[DB,EE,FK,GG,GM,HU,ID],[DB,DW,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HU,ID,IK],[BU,DB,EE,FK,GM,HU,ID],[DB,DX,FK,GM,HU,ID,IL],[B,DB,DX,FK,GM,HU,ID],[DB,DX,EE,FK,HG,HU,ID],[AS,DB,DX,EE,FK,GM,HU,ID],[DB,EE,FK,FU,GM,HU,ID],[DB,EE,FK,GM,HU,ID,IH],[DB,EE,EG,FK,GM,HU,ID],[BO,DB,FK,GM,HU,ID,IL],[B,BO,DB,FK,GM,HU,ID],[BO,DB,EE,FK,HG,HU,ID],[AS,BO,DB,EE,FK,GM,HU,ID],[DZ,EE,FD,FK,GM,HU,ID],[EE,FD,FK,GM,HU,ID],[AX,DZ,EE,FK,GM,HU,ID],[DB,EE,FK,GI,GM,HU,ID],[BP,DB,EE,FK,GM,HU,ID],[DB,DZ,EE,FK,GM,HU,IL],[DB,DZ,FK,GM,HU,ID,IL],[DB,DZ,EE,FK,GM,HG,HU,ID],[DB,DZ,EE,FK,HG,HU,ID],[AM,DB,DZ,EE,FK,HU,ID],[AR,DB,DZ,EE,FK,GM,HU,ID],[AS,DB,DZ,EE,FK,GM,HU,ID],[AE,DB,DZ,EE,FK,GM,HU,ID],[DB,DZ,EE,FK,GM,HJ,HU,ID],[DB,EE,FK,GM,HG,HU,ID,IL],[DB,EE,FK,HG,HU,ID,IL],[AM,DB,EE,FK,HU,ID,IL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l8_1 : LevelN true n51_T 8 n51_d8_1 :=
  levelStep_fast (nl := 221) (nx := n51_x7) (hintZip n51_h 6477 (hintWords 32 102 [0x1473a9073a3eacff2a828798646a41ce8c2b38ca86aae479aab1f6630c41ce85672a028590644ae0b82e0b82cb72d129a26a84a0344d02b2dcb72dcb73d6ef2d,0x40000400004000040000600006000040000001000000040000000000000000000400000000000000001000007400000e00000000360000193a8f953f2751f3d,0x4411044110a41104411044d88442704721c00270422704220ca2270a32704320c4220844e804439362110049ce739ce73fffff9ce7394a5294a5294800380e0,0x26dde5b99b7796cf2751f205084a1e60a8646aae46a1e6aa1640a0644a034ea1340a9ce732ccb32fcb69ce73318c6318a629b8020044e0080110a42900401044,0x108fa3ed6cd4844e6850148123334204accd1344d1344d1342113cab3354e739ab3954e739ab3956318c631c1704ace55c1705c170599b6796894d135596e5b9,0x802008021485200000902409024090a409024200802106419064190a320ca4d806100c802106426508ce72747fe80dd1ffa2e147fe8fa040421a86e66840919,0x652fc630fc6b08cab28c6159565595651946528c45594c5594651fd615856158561294230acbf2ac3f08461097ebf84a94a5250942509421004010040129420,0x7f5fcdf5996659beb1afe35996659966fac6bf9b185fd7f5fd7f5fd635fd6bfad6bfafeb5fffff9465194651fca30fca30fca30fca308c650fc6308c2308c61,0x1400286382a061a8661986a30c6a30c6618c6aa9863aa8060180a3000a01803028460004a00c06e378d535aa1b78d1280d1340ae346d019a6037ffffc7f1fc7f,0x1034186340cc33186330c6341cc31d50041800400c0300c0181073000240060320084011c4710347102401024011c40d00320c047d5f57c7f1a87f57cc751cc6,0x2309c6109c2708c2318461f8c6109c0739ce7000000800100420004e13840109c2708020084210842108000081094a1034a3e3f8c0047cc643cc640c70440c3,0x6031ce7380fc070030701c00c00980c001ce7f9ce779ce719ce781ce7a9ce719ce711ce701ce7e80e739f6239ce739cef39c270fce739ce309c2708c2709c23,0x10a7bd40504df303e1328df7bffff86a1affffffd29ffc020098c6258908020fb7edffce739ce739fe3f8c6739ce71986630cc3ffcc3180e739ce0300c030060,0x2308c6128ca11104411044290a41886308c8120481204812148120484110442246322463248632486320ca320ca320c6110c9d10c9a4a75ad253fffc3f0a0e7,0x24319065190651900008864d8864d253ff8d23f8fe31986619866c0c7818f82e0b82e0862e0f831884916c5b16c7f10c431985d16c424a529284a1284a108c23,0x14328d43184432740320d5b10c80525294942509425084611846118c25194202008020085214830000119024090240902429024090822088448c6498c6490c64,0x1aa1b44d1280d1340a1346d149b21352a4a8a1285412a82308d430a86128ca1110445104a290a41902409024511aa090a40902420882211233a8e31aa4350ca3,0x432740320c9b10c8027d4957c691a87f56be751d3250c6a18e0a87c6a198661a8c31aa431c86302aa618eaa489225085612862f8c0a10816128c31884d1354d,0x531cc4310c7314c49109094a1012a0a1285030a02308c6128ca14104411044290a4190244110409024090a40902420882211234686323c6320ca320ca320c61,0x12241ce779ce739fe739ce7f9e0739ce719ce739c67f8fe319ce739ea719ce739c66199831b06301ce739c4739ce711d224886248cc31884739ce701ce739c53,0x68f8fe318d094bd094c9031c11048d034186340cc33486390c6041cc31d508109224244910c491810211d2241863121084090240d0240900409004090340928,0x105c610046110401b25294d929ffca1287ff0d435ffd290100462529090244a7e849fe74a1497aa4a48d2495923513e97a7e94a7ad4a7ff4b5094a7e840c69,0x3effdc370dc37086e1b86e1b8c230fc63084060180601826bdc6105c200dc200802008021084210843f0482095ce13dc6195c617dc611846308c3818c2000457,0x10f7fd1042610441f0789074c2034212947dfff8d1590ff547ff0fc3e04240040120481074800240200481204a1084711c40900409004711c4711c403e8f810f,0x1ff633f0643e039ce738120482004812049ce73f01c0701c0701c002604800739fe739de739c6739e0739ea739c6739c4739c0739c0739c4739d094a00047fef,0x22080230802108421308c113d29fc130fc1f07fcc937cdf363f0c40dc1705c1705c1705c1704280a0280a0280a0280a02e8b6211ce73c0e739cf07c1e739cff,0x49109e94fee1b86e1b84613dce135c6135c6135f031846100c23086e1b86e1b8c230fc6308463098461184610c3735c20b8c2008af718422b86018060180421,0x3e739ce7f9e0739ce719e0739ce783e0f19ce739ea739ce731fe6f999f8320601ce739c4739ce711d2248922808c23084739ce701ce739c50140501405014053,0x1107c1e041d3080d083192647cdf30d1530d3547ff0fc0c810922424491010211d234245011846121084090240900409004090240902409284890739de739ce7,0xc5308822288d508852088220844488825089a108a42904411044208844884a4884ae095f2895f28946109461095d10882111094a7e8109094bd094fd1042610,0x82210441109b1089a4a7ff4a7ffd6bf8324d8368d8c1b1830922d8b62d8b62d8b62373e2ff05c1705c1705c1705d10b6212549515254ab45518c6328c6518c5,0x108421098460892a4a8a92a55f2a8c631946328c6298a6008890100a1134001485200802244254c425000af944a8144aa884a3084a108822088a2354221482,0x13f1846118461184e3384c3006a3184c318461184611846130c61184c318461f8c6108c61308c2308c208c6100c610044318c2110c290fc3f0fc210844100461,0x12542be5520c6428c6518c5314c2408891088a2094521482208891234250ca2540a35544350c425084441104511aa110a411044208822104ae8804d884402b49,0xff3c0e739ce339ce73fffff8ce739cf539ce73fccc33186630c039ce7388e739ce23a4491244911846108e739ce039ce738a6298a6298a6298a624884852548,0x109109291212248922488c2309084204812048120481204942448109094bd07481034c11048d1530d034d51d1244041d291200812048020e73bce739cff39ce7,0x13ffebe9ffcc9ffcdf368dff9bff325294a45ffa442000091244611840ffc02ffc0200802008020081c1241f4f04042529fa1094a3ffd7d064a3e6d1bff37fe6,0xa64884417c44d0845214822088227c822088221482208822089f1088448be21088f1088521482208822089d108841108221042fbd3f4fd294ffff4a7ff4a7ff,0xc5318a6317e6315863164637ca328ca62e2a630cbf198d5298c5fd3f2fbff2f94b2ffcdff98a6f9be5317e6aff06ffea54ffe92fca92fcb637fe6318c6318a6,0x26f859530461354c63183f323060a0c653deaf94bf32444303e0f904a30cc861be352082111f4a7cb42fcaf2bcc6350c6318c6f98c6317e6298c62bcc6f94a5,0x6308c2308c211846308c3218c2118420004060180601823004001840110c00080230802008020084211040118401084210fc12080c6498c6324c6f99073a3e6,0xe73d4e739cff633ec6318c600e739ce2380e739ce048120481204812239ce7380e739cfc0701c0701c070009812006b5ad0c2308c2308c2719c3218c3518c32,0x1004693f00100481204812048120468e9ee8001210842388e2388e2388e2048ee808de8480201a4680839cef39ce73e8e739cfa3c0e739ce339ce73fffff8ce7,0x3e0000000000000000e8000f83e007c00f83e0024000000000000000000011a4a74842528fff5f42528fcb5fffe5fffc0046bef41d2240ff0443e34564340f55,0x35ffffe01085f07c0604800100400001fb3fefb7fffffcdf37f40fe85fd6ac0d7c0f07c1f003fffffff07fe0ffffffffff07fe0fffffffe5f97ff297c1ff801f,0x3ebfafebfafebffd7ffad725c96bfc98b64a4b318df90d637c97530d639556f7aeabfafebaaffffdbffffedfd5bfff9ac6d1bff37fe617fe0100401004010040,0x3ff86a10d65f404283194f7abef7fd29d0be0003e26884d02be3fa19ff81487fdff7fdff7bdef948df91a4679bf292fe692ccf319eb31a4b32fe65accb59beb,0xc6298a64110411044110a41104412044488422088521482208822104427048d0844d0844f9444f94443084430844e8844f88444992694bfff9be6949073a0c6,0xa4110442088221362113494ffe94fffad7f0649b06d1b18363061245b16c5b16c5b16c46e7c5fe0b82e0b82e0b82e0ba216c4242528424a82fcb6418c8318c6,0x2008c2008421084c2304489cd0899505f96c89cd06318c6314c53010224c0001004290a4010040011a1089a1089f28890288951088610882111044104411044,0x1426815a4a7e308c2308c2009c6709863098630986308c2308c2308c261846118c230fc6308463098461184610463080670802218c6108861487e1f87e108422,0x13f56b4af992651b4affcdff9b49d0bfa489421584ad0b42308c21344d535aa1344d1344d169ba1375f3a8e90284250f5054343554c350f5550840502c7501a2,0xe7014e5017e5b00e7018c6318c5314c00000020044290a401004f8040d0882110a429044110e720087200802008520080213e0010040108020884d7d49fabe9,0xb5c142539ce739ce839cff41ce73a0e747ffff9ce73a0e747ccc333e6630df3a4e7023e9425284a128320c83a0e841d08020481204812048123889a3e9e2100,0x306ffea541ca82e8b62d0bf2fcbf294d429be5314a629585290a4294a529645f95e5f94a329065288a4194b02960528ca5fdca5184a529444293e52cbff294b0,0xbf2fcc6350c6318c6f98c6318ac318c5314a5294c6298c5918df318af318bf28ca3298b8a98c32fc66354a6317f4fcbf2fcbe52cbff37fe629be6f94c5f9abf,0xc637d8631be6f9be6fc8c6f98dff98dfa987f19abf31bfffffff97e5f37cdf37cdff9bff357f837ff5fffffffffff9be6f98df37c66f987f97ffffd29f2d0bf,0x18041044401086210322088413f631ac6318c6f9be6519ea09be1a8435318c60fccdc182d41ce831be52d8d620004110c332be6b0c8a20844fffff318c6318c6,0x10544108fa108422c8fa0a8323e811108f950419100423e84088822104419083190841908fa3e80a3e865508185083a10647d08c2108422c8fa3e82a0e811108,0xa8b6906fa3ff423e84a04827d0027d08fa908fbd0a02902413e840944fa1e8623e83a104411094750dfa10d41508f97e542105423e87a3e542205422e81a0a8,0x187fb3ffd6bf06146e0c1c51b02c7399ffffe6307eeb8dc1bb9df67fec330cc930ac2cbe0900404fc4b32ccb586a1a880207d7f5fff297e5242109420e8b7d1f,0x1d5331ce738cc330df631925b166730c692ccbf9a4b32fe65accb59bebabbeeaafee72febfafebfafff5ffeb92e4bfca4b594af63fecf8d8539d87397ecfb0e7,0x3e6ffebfffebffffffffffffffff97e5ffca5fffd83fb3e3633ff67ffffb3ec37fe6fffff319cf631cf77d8c639df60d8c70ddf6318e77d9ffffe3661d577dc3,0x18dffb19f67fec633fffb06cafc7fa999ff998661992fb3e6fb0c697cdff9be6]) (hintWords 512 56 [0x488f523461ed152291a250c3620a1505269349a4d265d2ec81ce9d48a7522924924924240d86c32932e9543222110b06a221a8bc68340c86432190c86c3624,0x1a5312492a5d29249216249242c4924a929249249249a4d24925484888844974ba45234648a445c2e1a0d072394924a8824a3a468692490e4582c492492491,0xa686c38a10ca4924194907c4a254924924910f87032924924924924924924a01c8b13e92490b1249f4907d24391ca45221f2aa6934974ba45234ca50892349,0x52a944aa552a954a2c530b14aa552a945825535444aa552a954aa552d35422c1108858a1115414225128b04824160b04491a7954aa550c954381b0d86c374e,0x16088443916090482c160b0aa2c16248aa1916554582c105504151a9d42a54f2b95cae572b95cae572b95cae1d2b974aea552a954ca552a954b4e52a954aa5,0x562ad56ab55aad56ab558b072ab5589458ab558b156ab160b15819162ad562c55aac582c550b158aa552ad56ab55aad563955aac5822110b0589f115593e22,0x160b0582c160b07a201ed687a19abd65269349a4d269349a4d2693ab560ba5d162ad562c55aac58ac162ad56a05655d40ab558b156ab1cab032ab55aad58ab,0x1cab8ae572bd7c5822120885822130e6b624134845839160b0589f4fd793e3916246ba552a9544455ae06c361b0d85eb6220d8e42e2c160b05892490b0322c,0x2c160b0582c074b0752c160446b358893e222c8893e582c1615c582c160443cb1d8879614fd7ac15d2b95cae572b95cae572b95cae1d2b974ae9f1e27d3e9f,0xb1d7c722a1c8e4722248d70442216090362c12090482c16248aa2c110b0582c4915444af111acd6222c160b0582c27cb0af2c160b0582c1acb0222c160b058,0x2914972b9295b2d76ab4ac04ab0b450c4951b3974ba9349a4d269349a4d2693778944b665859560b012ac048b012090482412095609349a4d26ee1108ac822,0x174af5d2e84aba5d09574ba5d2e8a4525d148a42529148ea525d1d574525cae974525c94972525c949725229149e0522909174ba5d2e84824120904852])) n51_cfg n51_l7 n51_len7 rfl (by decide +kernel)
def n51_d8_2 := [[AR,DB,EE,FK,GM,HU,ID,IL],[AT,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HJ,HU,ID,IL],[DB,EE,FK,GM,HJ,HU,IL],[H,DB,EE,FK,GM,HU,IL],[DB,EE,FK,GM,HS,HU,ID,IL],[DB,EE,FK,GM,HS,HU,ID],[DC,EE,FK,GM,HU,ID],[DB,EE,FK,FL,GM,HU,ID],[DB,EE,FK,GM,HP,HU,ID],[B,DB,EE,FK,GM,HG,HU,ID],[B,DB,EE,FK,HG,HU,ID],[B,AM,DB,EE,FK,HU,ID],[B,AR,DB,EE,FK,GM,HU,ID],[B,DB,EE,FK,GM,HJ,HU,ID],[DB,EE,FK,FW,GM,HU,ID],[DB,DY,EE,FK,GM,HU,ID],[BQ,DB,EE,FK,GM,HG,HU,ID],[BQ,DB,EE,FK,HG,HU,ID],[AM,BQ,DB,EE,FK,HU,ID],[AR,BQ,DB,EE,FK,GM,HU,ID],[AS,BQ,DB,EE,FK,GM,HU,ID],[AE,BQ,DB,EE,FK,GM,HU,ID],[BQ,DB,EE,FK,GM,HJ,HU,ID],[BQ,DB,EE,FK,GM,HJ,HU],[H,BQ,DB,EE,FK,GM,HU],[DB,DT,EE,FK,GM,HU,ID],[BH,DB,EE,FK,GM,HU,ID],[DB,EE,GM,HG,HU,ID,IM],[DB,EE,FK,GM,HA,HU,ID],[G,DB,EE,FK,GM,HU,ID],[DB,DT,EE,FK,HG,HU,ID],[BH,DB,EE,FK,HG,HU,ID],[DB,EE,HG,HU,ID,IM],[DB,EE,FK,GZ,HG,HU,ID],[DB,EE,FK,HA,HG,HU,ID],[G,DB,EE,FK,HG,HU,ID],[DB,EE,FK,HG,HJ,HU,ID],[H,DB,EE,FK,HG,HU,ID],[DB,EE,EO,FK,GM,HU,ID],[DB,DL,EE,FK,GM,HU,ID],[AQ,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HU,ID,IG],[A,DB,EE,FK,GM,HU,ID],[DB,EE,FK,FN,GM,HU,ID],[AR,DB,EE,FK,GM,HJ,ID],[DB,EC,EE,FK,GM,HU,ID],[BS,DB,EE,FK,GM,HU,ID],[AS,DB,EE,GM,HU,ID,IM],[DB,EE,FK,GM,HJ,HU,ID,IM],[DB,EE,FK,GM,HT,HU,ID],[DB,EE,EP,FK,GM,HU,ID],[DB,DK,EE,FK,GM,HU,ID],[DB,EE,FJ,FK,GM,HU,ID],[AS,DB,EE,FK,GM,HJ,HU,ID],[DB,ED,EE,FK,GM,HU,ID],[BT,DB,EE,FK,GM,HU,ID],[AU,DB,EE,FK,GM,HU,ID],[DB,EE,EK,FK,GM,HU,ID],[DB,DQ,EE,FK,GM,HU,ID],[DB,EE,FK,FQ,GM,HU,ID],[DB,EE,FK,GM,HJ,HU,HV,ID],[CI,DB,EE,FK,GM,HJ,HU,ID],[DB,DW,EE,FK,GM,HJ,HU,ID]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l8_2 : LevelN true n51_T 8 n51_d8_2 :=
  levelStep_fast (nl := 221) (nx := n51_x7) (hintZip n51_h 6664 (hintWords 32 102 [0x2308c2738443004001840118441004c6fb1ea7fd8a65becb7c3f086a1ab0da3319fffcdf37fe1685b297e52fb3e73a8e760d8a61cec31bffffd9a1000200840,0x3e73fc4010273fa66c39d8309c2308c2139ce11846118c211842039cc0300c11802000401184e100401004210f02118421f82410546709ce30b0630bc6308c23,0x13f39fffffffffffffffffffffffffffffffff39dea3ab4739ce7d1f47d1cef39fff39fffffffffb0e7630e76318c330cc6211f47cff427e902002025029b4ed,0xe739ce73fce739ce739ce739c4739ce739ce739dfa3bcf6d6b4739fe73fff6fff56b7ff661cecfd99fd5accfdbff67fecffffffa7ff4ffe24ffe24fd3f4fd3f,0x120000004a40069da0000000001f000ef39ce739ce739edffd8e739ecc6598c6318c3a4fffa7e94fd3f4fd3f49ce73fffffffffffffffcff3ffd33fffa7,0x1424800250120481204f1a76f14de3542501a26815c6f1bc6f1a0fb7e069cfa39d4739ce739ecf3e8e739cff3d8e7f9cfffffffffd873b18c61986630e039ce0,0x382e0b82e0b8211cf314c5314c5314c531745b10be751cea7fcea39faa39d5f39fff57ffa54143fc3e357ce7ffd4cfe94355583fd55ffb3ff600e74814900140,0x2318461f8c6109ce131ce2308c208c6100c610044318c2110c270cc330cc210844100461004210842611822d1cfff9cfffff5f61ce6c1b46c7cd8c1b8738b82,0xfa389421584a028420584af8b42308c2134ed535aa1280d1340a1344d1344d169ba135873b061384611846139ce1a8c6130c6130c61184611842739c2309863,0xa539483294e520ca5814b0294652fee528c25294b0a94b8094bf3a8e753fe751cfd51ceaf9cfffabfad2a0a1fe1a1abe739bea36b4a1aaa61eaaaffcdff9b49,0xa3298b8a98c32fc66354a6317f537cc5c7cdfa94a72b0ba2d8ae2b0bf2fca5738a6f94c529985297e5f94a4288a4294a529444293e52ffff297e5fb0bf2bcbf,0x3f5f8cc6ffcc3fb1ce615c5617e5f99ce738c6318df31986319c62fcc5318bf294a6298c5318bf73bfffffff297ffffffff98a6ffcdff958677cc62bcc62fca3,0x14467fec37fe6318c6618c6f9bff37cc6f9be6ffffffffffffffff9be6ffcdfffd9ffb3ffffcdf37cc6ffffffb0dff98dff98dfa987f19abf31bffa9be6fe3e6,0x1477abf63fcef3b0ec3a11d69cff99dacb18d6318df318d6318df37d873d8c6f94b6358800108211186fa8c6fbcca09be1a843531bed307013346a31cc4fd8c7,0x60180608c0100061384430002008c2008020080210844100461004210842902420b1ce73d8e7b7cbf2daccb1986631093a2c9fa00400904110449cfe99fce7,0x69aa8493a80012b8de354d6ab8de378de34096a40d1280d1340a4a5291846118461184e338523185e31864318461184611846148c2308c61187e31842000406,0xa9049030d2055c0b41857fbd0230d2ec65421aa52a4a5494a52afe9494a52a9695ffcbff90129481205240050120481204a52751d225000a1a60a8246aaa46a,0x6b1d24bc56861afe3a52ab631755fd7f5d57ffa127f9fe8fff5affe94ffffff98d4a7ffffc8df330ac2804012ccb32d624091f5fd7ffca452fdef927e901503,0x3ff37ffffcbe3fffe3ffff4a7ffffd29fffffffb286a50d2348df949863316632ccb32ccb32d665acdf5fd7f5fd7f5fd7ffafff5ae4b92d6631bf47adf492ff4,0x10047c695253f0215ffffffffcdf348d2330c667cc6f9be6f9be6ffffffffffffffffcbf2ffcc637ff2ffff2fd4c3f8ff5fb19faffffffebfffffffffff97e46,0x61420e842108423e8fa3e8fa0e8489080010842108021034212840108fdbffb7cdf34a5f37cd2918ca7bd41ffc35086acfb4216a0e7418dfffff2f880012042,0x109423ffffd0542109421284a12342205422e81a0e842108423e8fa0e8323e84890800108421080210242128401084a106423ec41908425084a1280a1284d508,0x11fffd084210942509420e842528ffd1ffa1094a3ff41be8ffd09fa3e842502020084210842108425084a9084a50a1290042128401484a1284a1283a1a843528,0x3e7f9d294a529fdbffd591ffa3f6fff5647fe8ffffffffe9fa51f127ff123e9fa7e9fa7e8fa108423e8fa3e8fa3ff47fe84a5e87a528121e8ef5284250942509,0x4411044113a20136211004b7f56b3356ffd9ffb3e9fa7e9fa7e9fa7fffffffffffffffe9fa7ff4bfe94fd3f4fd3f4fce73ffffffd294a4e949d2749c493fc47,0x6619866198c3298a310889113422084411444808a41086418864488e438844d084478844008a22620228c8010864f8c4311063208822088220c8520883213e2,0x507ca5800a0280a0194002800000000000a500000017e000000017e5380e5003e5001e500060280b8800a0288a000ca00000501400014004a52928ca328ca3,0x3e3187e3184630fc611847473a9fa7e83084630d07f18c3f08461085c1f87e1f842108c3f0fc23087fff87effbfe5194651946330cc330cd219645183e5000a0,0x1eff8102f83e240e101b063622084411f43d0240102401034410c40d1ffa3ff40fee18423fb9df184610fc6308c23707e31846118c3f70c2e08c61f8dc173861,0x2a739c6739c4739c0739c0739c4739d1ffbfe818d1ffbd0f7fd104306c84110f8ff01d50c38f1f840681a3ecf8c681bc7f1a3e767fe31d51f18fe31fd0cfb11f,0xe739fe73c0e739ce780e0319ce739c6f1b1831b06349ce739d294a47080d231a4e739e079c2701c20398c709ce099c0e73ffe739cfd79ce738ce739f1039ce7,0x66317e62fcc5318a628ca3314c6197e330cbf318ac318bf318af318b23171531865f8cc3a94632fe1f87e1f87ca587fe3f8e05f9a1f37e05317e6aff06ffea5,0x16b197e35acbf5fd7f5fd7f2957ffafe3597f282e4b817e562d8592fe57ade592cc62d4bf1ad632e2ab58c65a97ebf96ab7d29f2d0bf2bcaf198d41986619be6,0x7f73be31fdceffc7f1fff477dd4a39d4fd3f4f8c74ffddf77fee77f1fc7fe31fe9ffff1f7fdff2fcbf2bcaf1c8df1986619bf21afe592cb25957f28cc5194c5,0x1effbc631bdef1ffff1fc6378c6f7fc631d5e31d5fffffef7bdef18df2799ef799fff8fe3ffe1f83e0f8406387df583df587fe3f8e1ffc3ff8630efb9dffb9df,0x18378d9ff8c63c7eacffc63ab3ff67d9ffbdfff8c7f97cdf97cdffb07f1b3f083210fc1f080c70ffeb0ffeb0fb07f1c3ff87ff07bdef1bc6f18deffbc637bd8f,0x6383183f8e14fc3ff80c6effd8c7bbef63d8efb19567c6e70c78ab9c6a31d2a19d587ddffd5cffb1fff8c6c630631fdff1bc631ffef7bdfffb18c18fecffc63,0x3ecfffecfb19ffbdffffebfffebffbdfffb3fffb3fffffff7b1cefb18318dcc60de378c6e77dc37306f1b3ec1fe8e63a9fa3e9f18e8c60fe3a7e0e7421f83e10,0x6cab8d463a5433abffbbffab9ef6318f7bdef6318ffb1ffffdeffbde37ffe37ffecfb3ec67feffbd83fe3f567fe3fd59ffffff67d9ffbdff97cdf97cdffbdff,0x63def7318f639df63def7b1ce7398c7bd9f633f4731d4fd1f4fd1f46329f653ee77fff7ffff7fd8cffd9fa7fffffdef77d8cffd8c1bbe363d8eab06e,0x2df1fc7f1fc6330cc330cd218e431800701c1f000020001f00010000030000300002000000000007c00000001800000000000000000000000000000000000000,0x66198c3298a311044d0882110a42904320c64488e438844d08440084419444814640086418c4418c8220882208832148220c84110442089d1009b1088026ada,0x1481850a18543084610a2cc42ad65046308c211a1a86a9ad505a1685a1687edf85bf1a18350c2350c2350c6110c0a00c6a0346a1340a4a52928ca328ca319866,0xe738ce739cff1fc6339ce73d4e339ce738d83fb06360c6039ce7388e739ce94a5234a46918d2239ce7380e739cf39ce639cc7318e739cd339a15f5202342823,0x2139ce75252a08c61184230b42d535aa0b42d0b42d0cda90b4e73fceaf8ce13abe3384ea19c2239d4039d4069d4269d4739cef39ce73e0ff39ce739cff3c0e7,0x1831a06c1ffe31fc631a0ec18ea843188fffff1ffe30205f07c4860c6c42108fa3e81a3e8120081200862068ffd1ffa0e751cea384e15046a09c2750c2a18423,0x2d657ffffb3ffb7dac6a9ad57dbf6b1bf6dbedffdbff9d47ffd5551d58ffd4affd5ffabbdfd9565354d523ffffd081fd1f1fc631a3ff7a0ffaa0638221f1a068,0x44d08447884419444814640086418c4439c8221c82208832148220c84f884411044113a20136211004ffffffffeaffd5f67feafd59ffd55ffffffffff6fb2ca,0x80739ce0024000240000c00040000080000c0001ce7000000000049ce929ca328ca319ce61986630ca628c4721ce411044290a410c8319002390e7,0x280a03342428d9c6138d0340d011a06140d0342108424e74a4e71fc7f18ce730cc3348721fff218c0739ce0000000000000c00000073800000000000000001f,0xff39de73fffff87e142107433ff0d435633ff624e74a4e9324d369da1a86b349ce73842741ce808421404e8184613842741ce84a52908c610a028421080a028,0x1431c3e350ce7f8d4c18d43555831d55f18fe31a4e74a93650142482c250d3f1b0634cda76a9ad50940689a050dbf6b1a36a7edffda73bce751ce757ce73fcff,0x2000006000060380400000060000003e0000001800300000000000000000000000000000000000000000001f00000f9d473a9ff3a8e7ea8e757ce71fd43ffd50,0x441944481464008e418c4418c8220882208832148220c822089f10884113a201362110046252cf8d23f8fe3198661986660c6c18c00380e06000078000f8000,0xa1581612bed6354d6a86dfb58d1b44a0344d02adf6ffed4a52928ca328ca3198661986630ca628d2220844d0882110652146410c8319122390e211342111e2,0x1481a10c4206a47d0f41d094310d421acfabec57c7f1a87f50d83f8d4c18d4c18d831b3e751ff550c6af8d8382bf067c6aab0ea18eaafd99655aca1ffe360c76,0x205192a219062110e72088720882208852088221044110822744026c4220088423e841d1ffa03f4218847fe8622a34051f621883490842108fa10c5210c7a155,0x92800928003280b0280b528003280073940500005001273a4a72a4af2bcc7398c6318c6298a611c8739044110a2240a411044008e439c44d08447884401444,0x6118703184e708ae0082e308023088200a4e7494e5495e57a4e74fdff64be5917e0394e7280a029605014a0280a039c0000000294000000500000288a739ca0,0x280a007c00015e73fff70dc61b86e109ee70dc370dc61187e31842939d3f4bd21bdc37086e138601806010842108421fc3e1856e709ee30b2e30bee308c23,0xa92fcaf2bfe94ffeffcbff2c8bf000e5383e5001e5003e5016053946500065002a5000a0f9400283e52c0a02940028245000a00000000000294000000028000,0xa648882113422084428890290c220844488e438864d084478844014e481464a88641884410882208822088221482208822089f10884113a201362110047a53f,0x61186e1fdc370dc61187e318423187ec67fef7fc37b84171840115ee10dc300c0300c0210844100461004210843f87c304a5292a4a92bcaf318c6318c6318a6,0x1a86b54d565a06b5ad6fded6fda1bb5bffb5bf6dc2dffd1f6a7ed68b8d4354a5284a6b7aa6b7ef63ff7187f70dc61fdc2309ee70fee30bee30fef818c2309c61,0x3e857d4a0295f53d4c57d495288d5352aea9bf5354a521595294afa83752beab855ffa3ea1714d4754d129aa6fdb6ea1535280a57d4f5315f52556535486a1ad,0x14a4290a5295f57caa56946fabff423e84a84a27d49]) (hintWords 512 56 [0x178b85e2e178b85e2e178b85e2e9c0ba442e79ba5c02e17088482412090482412090542eaf8b05e2e791555f6eb6a49242c160b0582c163c55eaf122c16024,0x231188cbc232f08cbc232f08cbc232f08c46233d08c46128904825120944825b6896e025125ac4a2a150b84a2e17094542e175bc5c2e170b85c2e178b85e2e,0x160b14024120b2eaa0125d14024b9dc848240d8904824160b0582c128904a24128b0596e12dc44a24b609646ea128904824120904824123d448241c9188c46,0x2c074b0ba3a96174ba122e879791255ef0573115cc4573115cc4572b988ae573115df2322bdd2ef730e95cba571209048a01c95cc4572bbe064a0bb2b8582c,0x19092eaaf491555eba5d2e974ba2c280b0582c160b0ba5d210b0842c210b0842c210b0587d0c8b0585d2e848241209048582c210b058422e940ba57ae974ba,0x49a4d269349a4d269349a4ef77dbd174baa150afef8bf160b17e195f8657e191108832221124d269349a857eae0ca84337b50de848241cbf04a25115c858fb,0x292e4a45229148a4a1359495e6b29148d65229148ea523a948a422359ac441911064441929148a4b95c948a46b0c9aca4a1c260f04bfc0e02febf50afefc19,0xc308b042a1708858225f8b05824110b05822110b30a2c160b0582c492485822162fc442c160b044a1359ad4222111aca45229148a4b9292e4a4b9292e4a4b9,0x231188c46231188c46151188cbc5088942221161460a11862142221860d4222170bb0e2a170b85c2e170bc5e2f178bc5e2e923f45c25150b844221108858a1,0xda4924920ca458c922e9fcfe7f31248aa7f811fc72391cb2d98396586d94245089308a1231188c462311978465e11978465e11978465e1188c46231188c46,0xacd071b8c1015cae572b95cae572bc94ae570e95cba5767e2d9e9416251282c4a2503ece1209058240da519ccebe594582cc5624585f66c0cbe24630903624,0x48a472c1b10657299348a4725431ea447a5d31174c46231188c4553149cc504310f7223d0f8f43378a9d09269349a4d269349a4e4d90c786cba5dc707c3f67,0x67338419cc05fed362ad5503e1fcde6b339867514be5f2e97cba5f674ecbf298317c3f97682b922ae48dfaf368b0b415c915718cc65d68155226394414c691,0x1a9bc6a6f2e8d4de5d1a9bc6a6f6b8d678351acacdf081a9bf4b95126047a3d1e988d0889541cd1a4d18819c1b2e974c5a2d0e81281fcfe7b2f9d67653261f,0x31188c488314b0c50939189afb0d787cc45d2e98b4ba1d0349a5aed6e5f58d7cb35d5ed748b5f57aa48881ae91c1e0ad7631008353a8d3e9b238e6ba468c91,0x4924924af160b1242c57abc58af578b1249257abc58af490da5b0b1b244361f57abd2492160b0ab0a57a492492490e55eafd1093083d1e8f4c46239188c472,0xc9066612f57abc589a4ba692e974d25d2e2c6bec52ed74ba5dae974be14596d4ba6934974ba5c58974d25e5d0c1aabc58af1635d5e97693492e97578b058af,0x160b12492490b0582c0d87d242c49248589299440e50f49249249eaac38582c492492492490b122914924a630d1aabd5eaf57889349a492492e97cb0912492,0x1c0d068351a8d45e341a0912492122b8481f1209122912ac56282412248489249091249212094482589889241f48956249249249242c4d26924974b88a2222,0x22116d045a6b7ecd42391124764221a8886a2f1a0886a22])) n51_cfg n51_l7 n51_len7 rfl (by decide +kernel)
def n51_d8_3 := [[DB,EE,FK,GM,HJ,HU,HX,ID],[DB,EE,FK,GM,HU,HX,ID],[J,DB,EE,FK,GM,HJ,HU,ID],[J,DB,EE,FK,GM,HU,ID],[BN,DB,EE,FK,GM,HJ,HU,ID],[DB,EE,FK,GM,HJ,HU,HZ,ID],[DB,EE,FK,GM,HU,HZ,ID],[AQ,DB,EE,FK,GM,HJ,HU,ID],[H,DB,EE,FK,GM,HJ,ID],[DB,EE,EF,FK,GM,HU,ID],[DB,EA,EE,FK,GM,HU,ID],[DB,EE,FK,FM,GM,HU,ID],[H,DB,EE,FK,GN,HU,ID],[DB,EE,FK,GN,HU,ID]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l8_3 : LevelN true n51_T 8 n51_d8_3 :=
  levelStep_fast (nl := 221) (nx := n51_x7) (hintZip n51_h 1317 (hintWords 32 102 [0x7c00001e8f9fe7fa2c94d92a7ab56125294bfefb5bf6ffed667ed6fda5fb7fff47fe85294a02809fa9366fdbc07016b7edf,0x1e9627e952bad4a7ff4b400380e0f83494d84038000f83e94fe0000000182dffda494c86000000a82d295a5294a5200000f80000000007c00000000000000000,0x9a1088011c832889028c9510c8310882113a011044d8844012c94a5364a6da2fcb6b6ac6f9bfffa1294295f525225104411129fa7fd424ff3a50a4bd40b27e9,0x14a1295f53d4c57d565354d525294952549745b18c6318c6318c5314c9108821089a110422148520882208822088220885208822088227c42213a9108e438842,0x3ffab18c63feffffff0fc284295f57fea1a82cfa99fffffffffe9fa7fffffedfb43f0ffff5290a4294a57d5ffa95f54beaffd08fa3ff5240a0294d6a9b6d2149,0x611846118461187e318c2308c3f18c230fc63087ec67c031840110fffffc231846108c2c0fc41004610043f0fc21084210843fffc3f41ce8fb19f79feaefdea,0xe7530ea3a8ea6a9aa5290a4294a57d41fa95ffa9835055ffa2cab594a6b54db7d0a6295552bea7abea4aaca6a9aa184e3387a3fb19fa8ce1187e31846118461,0x7ea1073a15ffa9073a14c6299f6319f4a0e73a1494a9294a5294a50d4354d6aa6d9b66d9b6736a66d39cfbe9d4739d5ff9cea,0x44e8804d8844011273a5273a6dffd9273a6cc95a5f64a4c000e739c400004000120002000006000060002a001ce73800000120000000000039ce039c0000000,0xa92fcb631ce6318c6318a629842390e23934220844290a41104400847274e23889a10880108832889028c9510c8310887390443904411044290441108220884,0x630b07f18c230fc6308c2139ce118c230b0630846109ce149ce9fa7e908c6100c610044360c2308c270cc330cc2108441004610058108c210fe7f0cd273a4a7,0x1ec49ce739d494a9294a5294a4ed3b54d6aa6d9b66d9b6736a66d39cfff9d5ff9cec39d5f39d4939d4939d5069d5369d4c61cec60c2708c2308c2739c3518c35,0x1f79cfffc0e7fc1f07fce767dff67ff0fc3e939d3f4bd3f8412c4fd3339e1f83e108420c87e09fc3ff81de739cea39ce753dea39ce753dea631ec]) (hintWords 512 56 [0x99c704422112877022d48a85cdc1124632a0dba8351876e4606e25112476c341c89432190c86472258b8b84a2e110943225488976a25d38a85c2ed98d22c39,0x48abc449157a4522d748eaf0d6448abd5e912a954aa552ac74aaaf57a5d2eaf57888449a4d24925b14ba5dae9148ea92291c45c07291dc6df6bb41a0d0aa55,0x20dc88048924924b74920fa487224490dd25348f8df72200d891241b0fa455e558f0904819120884422116e4489a4925dae22])) n51_cfg n51_l7 n51_len7 rfl (by decide +kernel)
def n51_d8 : List (List Nat) := ((n51_d8_0 ++ n51_d8_1) ++ (n51_d8_2 ++ n51_d8_3))
theorem n51_l8 : LevelN true n51_T 8 n51_d8 := (LevelN_append (LevelN_append n51_l8_0 n51_l8_1) (LevelN_append n51_l8_2 n51_l8_3))
def n51_x8 := toC16 n51_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len8 : 206 = n51_d8.length := by decide +kernel
def n51_d9 := [[DB,EE,FE,FK,GM,HU,ID],[EE,FE,FK,GM,HU,ID],[AW,EE,FK,GM,HU,ID],[CC,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GC,GM,HU,ID],[CJ,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HU,ID,IJ],[CK,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GJ,GM,HU,ID],[AK,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GM,GV,HU,ID],[Z,DB,EE,FK,GM,HU,ID],[DB,DX,EE,FK,GM,HU,ID],[BO,DB,EE,FK,GM,HU,ID],[DB,DZ,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HU,ID,IL],[B,DB,EE,FK,GM,HU,ID],[BQ,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HG,HU,ID],[DB,EE,FK,HG,HU,ID],[AM,DB,EE,FK,HU,ID],[AR,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HU,ID,IM],[AS,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HU,ID,IO],[AE,DB,EE,FK,GM,HU,ID],[DB,EE,FK,GM,HJ,HU,ID],[H,DB,EE,FK,GM,HU,ID]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l9 : LevelN true n51_T 9 n51_d9 :=
  levelStep_fast (nl := 206) (nx := n51_x8) (hintZip n51_h 2890 (hintWords 32 102 [0x3f2c625b07f7b07f7b0777b07f7b07f7b07f7b0637b06360f8be010040100401004016fa0d8be0d8be0d8be0d8be0d8be0d8be0d8b00d8b00dec1b07ffb07f60,0x3bfef7bdeffbfeffbfeffffffffffffffffffffe3f8fe3f8fff1ffe37fdff7fdff7fdff78de3fffffffffffffffffc7ff8ffffdffffffffffffff89625896258,0x200802008020081fd8360d83e0d8be0d8be0d8ba0d8be0d8be0d8b00d8b00d8bbb07f7b077fdffffffffbdffffffffbdfffffffffffffffef7ffffffffffff,0x5c1705c10c5c1fc5b1ec7f1706316c5517ebb1545fa8ea21ef62d8b63c6ea2f8b6216929ffd29ffffafe0c9360da363e6c60c0f8be010040100401004010802,0x362e8b621777b1777b1777bfef62fef62c6f62c6f62e8b62e8b62dec5ffffff1fc7f1fc7b1febb1febb1f6bb1febb1fc7b1fc63a8ea3a8eb81e07ffe063de07c,0x382e0b82dec5b16cffdcf6298bf314c5314c5317c5b10bbfff7ffffffffff18c6318c6318c6318e0b82e0b82e0b82e0b821777b16fbbdec5bdec5b17f62c6f62,0x3b3d8bf3d8bf3d8b13d8b13d8be2d8be2d8b7b16fa7eef67d9ffbe9cfffef67d9ffbf9cfffffffc6f67d9f1b61cecc330cc7d98c33e2d9f67f8b8738b82e0b82,0x380e0060e0360e8360e83801801f07c00ece7ffce7ffffffc4e78c6318c6318c6382e0b82e0b82e0b82e0bfb9ec5b98a6298a6298b13d8a62f8b6217773fcf62,0x3e3ffc78c0bfdf8b63fefe2e8ffffffe3f8fe3f8fe0f9be0f9be0e9ba0f9be0f8fe0f8c661986619be3f8ffff8c7ff8c06018060180600f180601f1e3e6e0380,0x1c0701c003e0f801a4a7ff1a47f1fc6330cc330cdf18fe31a4491485210c5f1e3e6f8f021245f17c5f1fc4310c6617c5f10be9f8fe9f8ff2e8fb2f8fe3f8fe3,0x3e2d8bfbf8ba27fdfff83fff83fff83afe83ef87e1f83e0fffe1f97e5f7fe5ffe01f063fffc3f0f83e0f81e0fffe0f83f0fffe0f825c0701c0701b0741b0741c,0x5d13d29fc130fc1f07fcc937cdf37ff0fc0c91245f13c5fffff0f88c2308501405014050140501405f17c42fa7e2fa7e2fbfa2ebfe2ffe1837c5f3605ff8bfd,0x13ffeb5ff9926f9b46ffcdff993f17d22feba2eff5f17c461185f4fc5f4fc5ffebfff8bfff8b06f8be6c0bbd10922f8b42e8ba2e8ba230be2f885b17ffd17ffb,0x3ff97e5f96a5ffcbff903faf835dfeba0fe81f07c1204b80e0380e0380e0380e001f07c00febe0febe0fff5fffc1fffc1897c1f9601de83a0d8360e83494ffe9,0x346ffcdff9be9f8bff4e85a17c5f1184617fe9feba2eebe2fffe2fffe2c1be2f9b02ffc4248be2d0be2f8be2f88c2f8be216c5fff45ffec5d16bfafffffffffa,0x3fffffff660ff3e18c39d9f67d9ffb3ff67fe0f83e7ffd3f0241f48120481204ec1d3ecfd070e70701c0701c0701c07c1f07fff003494ffe94fffad7fe649be6,0x5f11846108e798a6298a6298a629fc5f17fff10bff3ff5d3f75f3ffff3ffff3e0df3fcd83ffe2ff7e2d9ffbf8ba7ffcfdffcfd3fffff9cfffffff3fcffffce7,0x9e0380e0380e0380e038007c1f003ff4fd3d0753f07d3f07d3f0613f07d3807fe0e8360d83a0d1cfff9cfffff5f61ce6f9b46ffcdff9bff4fcff17f42d7c5f,0x3ff1fc7fffc7f87e1f1ffe3f8ff88621883e1b8747b1f6181fe1887c7ff8fe3863f0fe21ffa53fffd29fffffffd2997e5f97ff2ffe5ffa7e0fa4090240902409,0x3fffe3fffe31fc7f1fc7f1fc7ff8c7f18c7fffc7dff7ffe3fffe3fffe3ebfa3fbff0f8ff0f8ff0f8ff0f8f1818ffff8fe378ffff8ffff8f03fe07ffffff7bfff,0x363dffa3ffffffe3f8fe3f8ffffffffffc7ff8c7f1fc7f1fc6318c7fffc7fffffffffffffffffffff18fffffffffffffffffff8fff1fc7f1ffffffffffffffff,0x27ffffffffc7f1fc7f18fe3ff71fe8f1ff8c7f18ffffffffffc7ff8fe31ff1fc7f1fffc7ff8fe31ff1ffff1ffffe3fffe3c63ff1fc7f1fc7de8ffff8ffff8fbf,0x3e7e9ffff9cfff8fe7f9fe3f9ce3f8fe3ffc7f1e0ffc306c1b3e3f8ffff8c7f4fcff3fd2939d3f4fd234fc6c18d3b9f4fb3f67339e789e2639fc6c18e69fcff8,0x3e3f8ff867c7860d8367c63f8c7f633fffffe3ffc6c18d98633f8fe3e3ffc6c18d98ffff8fe30cfb3a3eb3e3f8fe3f8fe3ffc7f67c7f67c7d66c7b67478c1fbf,0x1e73ffff87e1f3ffff83e0ffff07f9f1ff9cecfbfecffe1f87fe9f9fe7fa5273a7e97a7f082589fa770e9f67ec2673c3f07c21084190fc13f87ff0fb19ff8fe3,0x1fffffff7fffffc3f0fffffffdefffe10fffffffe1f87e0f8421087e1f87ff0ffe1ffffefec3affc3ff863ff87ff887fff87fff8761b86e1d87fe7ebfe7e9fef,0x3fffffffffffffffbfeffffc7fffc7fffffffffffffffffdefffffffffffffffffffffffdff7bdef77fef77fef7fdff7fdff7ffefffd7fdfffffff87ff0fbff0,0x13f4fd3f4fd2c4fd3339e7f9fe7f9fe6c9fe69fcfff9f7a7ffffffffff3ffffffcf867cff660ff4fcff4fcfd9ecfb9f4fdeffffef7bdeffffffffffffbfeffff,0x3fdef4ffffce7ffffdfb0e767d9d67fecffd9f49fe7]) (hintWords 512 56 [0xdbddecf57a071e61b0dbc9e2f077bb9daec0e071d61b753a436e8738743a1d1b8ddcc1b0c86c321b0c86c321972b91c61b0db89c21d0e8703a1b0d8743a1d,0xe9088442859021440849003a42204203a4083c1a0b0481c08841d0e9088101801003a1d21074801d6f0743a1c7f871fcfd0dbf0361c0d87036fb7d3e438f8,0xe8743a371b86c361b0d86c361b0d86c361b488dd231a4924924928cc622e1b0dc5837158a0743a1d8986c321b0c864331288876210f8706c36de86c303a42,0x488e5232a492492492134a651274f498361f0f86c3c1e92c903d230f48c3d0073c88361b0d86c361b0e876421b0dc823f1e8e86c36241206c481b12092391b,0x4924924929a2483e92102483e921c8e4401b0d86c3e1b10065241d74ccd2492490783c920f48caa552aa4a02e89909a633097cb8361f0f86c3d230ecb6592b,0xdcba7c37813ac3b3d9e4ec40194924924204907c321b100643e1b0ebaa74269c87c401f0f87c3f380d86c3a1f9b87c7220134d8721f9a8e43e200c8643e1f,0x1c8804019a5882954910278321981bb2909ea3898409e0d8643e1f0c86d3d46100804020105144020105104143a12784020105044d409f8813c1b1007c3e20,0x82bbddce1ad5653e9f4fd62af564fd56a8261354ea4391c8984d519f86c721f0f8e43730a80984c371c8e47239823b43b4fa7534722010064721910064334c,0x1359c4c1b120983e240d89accdf130744d65130984c254f592c625b1586c01f1206c3e1b12090482512094495f945784b5d12572b626130984d53a95268511,0xba065421950866e77250dc43370b78984c261341de4df135b84c1b1307c3626b6b804d6c120914024125aed424b4da04c261309a9543120e6250678bc1c4e0,0xf87ef61f0f8803e200f8803e200f8803caebd2b95c1b0d880361e0ddbed15baa08041790f87c3f780f8803e1f100795d245707c401b2a86c3af650ddeed75,0xd86c3620c2083061fc107f021f1007f001e0f5fc3c1e0f0803c1eb85a6b955a58804144bf07c3f7d0f07a4a1e0e874401d0f8743d1684075ee1d100803f7c,0xc42bf0eaf0d87c3e1bc32bd3d8557cb8aa551008040200f0783c1eb8daabb561008040200f0783a1d100803a1d7c074401b1006c401b1006c3c200f0803620,0xbd07b1a269463072914924a14fa102bc40afc58812492492495eaf57abc3c1eb95aebd57102bd5e20492495eaf2a954aaaf2aa4924552ac24aaf92ae295f89,0x4924924dbc70783d73ac5312291a2a4924552a955249285955f655c9e1c361f0f86c3d8ec909b233048e27209148e3c3e1b0f86d2492496383d8e0f0783d7f,0xd86c36241007c3e1f4907f3492cc8904d981207c361b0f880401f0f87c36200d8932e920fa49249249081241f496584c1fca8e448920da483afc0da472892,0x99ca9af228ee7336201035e3513863f9cc241008036240f86c48200fa4848925724924ae102483e92ba09049591008048245724924ae0d89036ae4906c3afd,0x10080402010080401f1006c401f1006c41946be3daf8b10081af87d2b5f49a36b88040d7c1881af76badb2c360ad0804026d1687419fcf4ff3a201008040d7,0x41a6100904820120904020126104177b10e472241c8e46e37120dc6f0d7f8dc41a61008036201207f561fd50903789d4ea13da7136984020106984020])) n51_cfg n51_l8 n51_len8 rfl (by decide +kernel)
def n51_x9 := toC16 n51_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len9 : 28 = n51_d9.length := by decide +kernel
def n51_d10 := [[DB,EE,FK,GM,HU,ID]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l10 : LevelN true n51_T 10 n51_d10 :=
  levelStep_fast (nl := 28) (nx := n51_x9) (hintWords 256 64 [0x20f920f8f720f62020202020f51ef41ef31e201ef2201ef1f01eefeeedeceb2020ea20e9e8201ee7e61ee51de41de320201d201d1d201e1de21ee1e01ddfde1d]) n51_cfg n51_l9 n51_len9 rfl (by decide +kernel)
def n51_x10 := toC16 n51_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len10 : 1 = n51_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 11 :=
  lowSearch n51_B n51_l10 (by decide +kernel)

def raw : Nat := 17212757841076695615
def wit : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [3, 2]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [5, 1]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [17, 12]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n51_T) (V := 13) (p0 := 0) (p1 := 8) (p2 := 9) (p3 := 11)
    (by decide +kernel) (by decide +kernel) n51_B n51_L h hlt
end PEqualNP.Outside.V_meta_127783__k13
theorem PEqualNP.Outside.V_meta_127783__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17212757841076695615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17212757841076695615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127783__k13.upper, PEqualNP.Outside.V_meta_127783__k13.lower⟩
