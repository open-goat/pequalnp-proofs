import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127746__k13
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


def w0 : Nat := 0x22222222

def w1 : Nat := 0x33303330

def w2 : Nat := 0x33330000

def w3 : Nat := 0xaaaaaaaa

def w4 : Nat := 0xcccc0000

def w5 : Nat := 0xcccccccc

def w6 : Nat := 0xccffcccc

def w7 : Nat := 0xfcfcfcfc

def w8 : Nat := 0xffccffcc

def w9 : Nat := 0xfff0fff0

def w10 : Nat := 0xffff0000

def w11 : Nat := 0x330033003300

def w12 : Nat := 0x505000005050

def w13 : Nat := 0xaaaa0000aaaa

def w14 : Nat := 0xcccc0000cccc

def w15 : Nat := 0xcccccccccccc

def w16 : Nat := 0xffccffccffcc

def w17 : Nat := 0xfff00000fff0

def w18 : Nat := 0xffff00000000

def w19 : Nat := 0xffff33330000

def w20 : Nat := 0x50005000500050

def w21 : Nat := 0x50505000505050

def w22 : Nat := 0xcc00cc00cc00cc

def w23 : Nat := 0xdc00dc00dc00dc

def w24 : Nat := 0xdd00cc00dd00cc

def w25 : Nat := 0xf000f000f000f0

def w26 : Nat := 0xf0f0f000f0f0f0

def w27 : Nat := 0xff000000ff0000

def w28 : Nat := 0xff0000ccffcccc

def w29 : Nat := 0xff00ff00000000

def w30 : Nat := 0xff00ff00330000

def w31 : Nat := 0xff00ff00cc00cc

def w32 : Nat := 0xff00ff00ff0000

def w33 : Nat := 0xa0a0a0a0a0a0a0a

def w34 : Nat := 0xc0c0c0c0c0c0c0c

def w35 : Nat := 0xf000f000f000f00

def w36 : Nat := 0xf0f00000f0f0000

def w37 : Nat := 0xf0f0f0f00000000

def w38 : Nat := 0xf0f0f0f0c0c0c0c

def w39 : Nat := 0x2222222222222222

def w40 : Nat := 0x2a2a2a2a2a2a2a2a

def w41 : Nat := 0x3030303030303030

def w42 : Nat := 0x30f030f030f030f0

def w43 : Nat := 0x3232323232323232

def w44 : Nat := 0x3300330033000000

def w45 : Nat := 0x3300330033003300

def w46 : Nat := 0x33003300ffccffcc

def w47 : Nat := 0x3300ff003300ff00

def w48 : Nat := 0x3300ffcc3300ffcc

def w49 : Nat := 0x3322332233223322

def w50 : Nat := 0x3330333033303330

def w51 : Nat := 0x3333000033330000

def w52 : Nat := 0x33330000bbbbaaaa

def w53 : Nat := 0x3333303033333030

def w54 : Nat := 0x3333330033003300

def w55 : Nat := 0x3333330033333300

def w56 : Nat := 0x3333333300000000

def w57 : Nat := 0x3333333300330000

def w58 : Nat := 0x3333333302020202

def w59 : Nat := 0x3333333303030000

def w60 : Nat := 0x3333333322220000

def w61 : Nat := 0x3333333330303030

def w62 : Nat := 0x3333333333003300

def w63 : Nat := 0x3333333333330000

def w64 : Nat := 0x3333cccc3333cccc

def w65 : Nat := 0x3333ffff33330000

def w66 : Nat := 0x4444444444444444

def w67 : Nat := 0x44444444cccccccc

def w68 : Nat := 0x4444cccc4444cccc

def w69 : Nat := 0x4c4c4c4c4c4c4c4c

def w70 : Nat := 0x5000500050005000

def w71 : Nat := 0x5050000050500000

def w72 : Nat := 0x5050505050505050

def w73 : Nat := 0x50ff000050ff0000

def w74 : Nat := 0x5500550055005500

def w75 : Nat := 0x5555000055550000

def w76 : Nat := 0x5555ffff4444cccc

def w77 : Nat := 0x7777000077770000

def w78 : Nat := 0x8888888888888888

def w79 : Nat := 0x8888aaaa8888aaaa

def w80 : Nat := 0x88aa88aa88aa8888

def w81 : Nat := 0xa0a0a0a0a0a0a0a0

def w82 : Nat := 0xa0a0a0a0aaaaaaaa

def w83 : Nat := 0xa0f0a0f0a0f0a0f0

def w84 : Nat := 0xa2a2a2a2a2a2a2a2

def w85 : Nat := 0xa8a8a8a8a8a8a8a8

def w86 : Nat := 0xaa00ff00aa00ff00

def w87 : Nat := 0xaa88ffccaa88ffcc

def w88 : Nat := 0xaaa0aaa0aaa0aaa0

def w89 : Nat := 0xaaaa0000aaaa0000

def w90 : Nat := 0xaaaa888888888888

def w91 : Nat := 0xaaaaaaaa00000000

def w92 : Nat := 0xaaaaaaaa88888888

def w93 : Nat := 0xaaaaaaaaa8a8a8a8

def w94 : Nat := 0xaaaaaaaaaaaaaaaa

def w95 : Nat := 0xaaaafafaaaaafafa

def w96 : Nat := 0xaafafafaaafafafa

def w97 : Nat := 0xaaffaaaaaaffaaaa

def w98 : Nat := 0xaf00af00af00af00

def w99 : Nat := 0xaf8caf8caf8caf8c

def w100 : Nat := 0xafaf0000afaf0000

def w101 : Nat := 0xb0b0b0b0b0b0b0b0

def w102 : Nat := 0xbabababababababa

def w103 : Nat := 0xbb00bb00bb00bb00

def w104 : Nat := 0xbbaabbaabbaabbaa

def w105 : Nat := 0xbbbb000033330000

def w106 : Nat := 0xc0c0c0c0c0c0c0c0

def w107 : Nat := 0xc0c0c0c0cccccccc

def w108 : Nat := 0xc0c0ccccc0c0cccc

def w109 : Nat := 0xc0f0c0f0c0f0c0f0

def w110 : Nat := 0xc4c4c4c4c4c4c4c4

def w111 : Nat := 0xcc00cc00cc00cc00

def w112 : Nat := 0xcc00cc00cccccccc

def w113 : Nat := 0xcc00cccccc00cccc

def w114 : Nat := 0xccc0ccc0ccc0ccc0

def w115 : Nat := 0xccc0ccc0fff0fff0

def w116 : Nat := 0xcccc0000cccc0000

def w117 : Nat := 0xcccc0000cccccccc

def w118 : Nat := 0xcccc4444cccc4444

def w119 : Nat := 0xccccc0c0ccccc0c0

def w120 : Nat := 0xcccccc00cccccc00

def w121 : Nat := 0xcccccccc00000000

def w122 : Nat := 0xcccccccc44444444

def w123 : Nat := 0xccccccccc0c0c0c0

def w124 : Nat := 0xcccccccccc00cc00

def w125 : Nat := 0xcccccccccccc0000

def w126 : Nat := 0xcccccccccccccccc

def w127 : Nat := 0xcccccccceeeeeeee

def w128 : Nat := 0xccccccccfffcfffc

def w129 : Nat := 0xcccceeeecccceeee

def w130 : Nat := 0xccccffffcccccccc

def w131 : Nat := 0xccffccccccffcccc

def w132 : Nat := 0xccffccffcccccccc

def w133 : Nat := 0xccffccffccff0000

def w134 : Nat := 0xccffccffccffcccc

def w135 : Nat := 0xcececececececece

def w136 : Nat := 0xcf00cf00cf00cf00

def w137 : Nat := 0xcfcccfcccfcccfcc

def w138 : Nat := 0xcfcfcccccfcfcccc

def w139 : Nat := 0xcfcfcfcfcccccccc

def w140 : Nat := 0xdcdcccccdcdccccc

def w141 : Nat := 0xdcdcdcdcdcdcdcdc

def w142 : Nat := 0xdddd0000dddd0000

def w143 : Nat := 0xddddccccddddcccc

def w144 : Nat := 0xe0e0e0e0e0e0e0e0

def w145 : Nat := 0xeaeaeaeaeaeaeaea

def w146 : Nat := 0xeafaeafaeafaeafa

def w147 : Nat := 0xecececececececec

def w148 : Nat := 0xeeeecccceeeecccc

def w149 : Nat := 0xeeeeeeeecccccccc

def w150 : Nat := 0xeeeeeeeeeeeeeeee

def w151 : Nat := 0xf000f000f000f000

def w152 : Nat := 0xf030f030f030f030

def w153 : Nat := 0xf050f000f050f000

def w154 : Nat := 0xf0f0c0c0c0c0c0c0

def w155 : Nat := 0xf0f0f0f0f0f0f0f0

def w156 : Nat := 0xf2f2f2f2f2f2f2f2

def w157 : Nat := 0xf3f30000f3f30000

def w158 : Nat := 0xf500f500f500f500

def w159 : Nat := 0xf5f5f5f500000000

def w160 : Nat := 0xfaaafaaafaaafaaa

def w161 : Nat := 0xfafaaaaafafaaaaa

def w162 : Nat := 0xfafafafafafafafa

def w163 : Nat := 0xfcccfcccfcccfccc

def w164 : Nat := 0xfcf0fcf0fcf0fcf0

def w165 : Nat := 0xfcfcfcfcfcfcfcfc

def w166 : Nat := 0xfdfdfdfdcccccccc

def w167 : Nat := 0xff000000ff000000

def w168 : Nat := 0xff00ff0033000000

def w169 : Nat := 0xff00ff0033003300

def w170 : Nat := 0xff00ff00ff00ff00

def w171 : Nat := 0xff00ff00ffccffcc

def w172 : Nat := 0xff00ffccff00ffcc

def w173 : Nat := 0xff00ffffcc00cccc

def w174 : Nat := 0xff0cff0cff0cff0c

def w175 : Nat := 0xff222222ff222222

def w176 : Nat := 0xff22ff22ff22ff22

def w177 : Nat := 0xff500000ff500000

def w178 : Nat := 0xff505050ff505050

def w179 : Nat := 0xff50af00ff50af00

def w180 : Nat := 0xff50ff50ff50ff50

def w181 : Nat := 0xff55ff00ff55ff00

def w182 : Nat := 0xff88ff88ff88ff88

def w183 : Nat := 0xffaaaaaaffaaaaaa

def w184 : Nat := 0xffaaffaaffaaffaa

def w185 : Nat := 0xffccff00ffccff00

def w186 : Nat := 0xffccffcc00000000

def w187 : Nat := 0xffccffcc33003300

def w188 : Nat := 0xffccffccff00ff00

def w189 : Nat := 0xffccffccffccffcc

def w190 : Nat := 0xfff00000fff00000

def w191 : Nat := 0xfff0fff0ccc0ccc0

def w192 : Nat := 0xfff0fff0fff0fff0

def w193 : Nat := 0xffff000000000000

def w194 : Nat := 0xffff000033330000

def w195 : Nat := 0xffff000055550000

def w196 : Nat := 0xffff000088880000

def w197 : Nat := 0xffff0000cccc0000

def w198 : Nat := 0xffff0000ffff0000

def w199 : Nat := 0xffff0000ffffcccc

def w200 : Nat := 0xffff0c0cffff0c0c

def w201 : Nat := 0xffff330033003300

def w202 : Nat := 0xffff888888888888

def w203 : Nat := 0xffffaaaaffffaaaa

def w204 : Nat := 0xffffcccccccccccc

def w205 : Nat := 0xffffccccffffcccc

def w206 : Nat := 0xfffff0f0fffff0f0

def w207 : Nat := 0xffffff00ff00ff00

def w208 : Nat := 0xffffff00ffccff00

def w209 : Nat := 0xffffff00ffffff00

def w210 : Nat := 0xffffff88ff88ff88

def w211 : Nat := 0xffffffccffccffcc

def w212 : Nat := 0xffffffff00000000

def w213 : Nat := 0xffffffff00cc00cc

def w214 : Nat := 0xffffffff00ff0000

def w215 : Nat := 0xffffffff0a0a0a0a

def w216 : Nat := 0xffffffff0c0c0c0c

def w217 : Nat := 0xffffffff0f0f0000

def w218 : Nat := 0xffffffff22222222

def w219 : Nat := 0xffffffff33330000

def w220 : Nat := 0xffffffff4444cccc

def w221 : Nat := 0xffffffff88888888

def w222 : Nat := 0xffffffffaaaa0000

def w223 : Nat := 0xffffffffc0c0cccc

def w224 : Nat := 0xffffffffc4c4c4c4

def w225 : Nat := 0xffffffffcc00cccc

def w226 : Nat := 0xffffffffccc0ccc0

def w227 : Nat := 0xffffffffcccc0000

def w228 : Nat := 0xffffffffcccccccc

def w229 : Nat := 0xffffffffccffcccc

def w230 : Nat := 0xfffffffff0f0f0f0

def w231 : Nat := 0xfffffffffcfcfcfc

def w232 : Nat := 0xffffffffff00ff00

def w233 : Nat := 0xffffffffffccffcc

def w234 : Nat := 0xffffffffffff0000

def n6_T : Nat := 0x2828282828282828
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [8,32]
def n6_QM : List Nat := [1,2,4,16,64,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 63 2 6 64 65 0xfff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_d1_0 : List (List Nat) := [[w78,w81],[w33,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1_0 : LevelN true n6_T 1 n6_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_d1 : List (List Nat) := n6_d1_0
theorem n6_l1 : LevelN true n6_T 1 n6_d1 := n6_l1_0
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 2 = n6_d1.length := by decide +kernel
def n6_d2_0 : List (List Nat) := [[w78,w94,w155],[w33,w94,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2_0 : LevelN true n6_T 2 n6_d2_0 :=
  levelStep_fast (nl := 2) (nx := n6_x1) (hintWords 2 64 [2]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_d2 : List (List Nat) := n6_d2_0
theorem n6_l2 : LevelN true n6_T 2 n6_d2 := n6_l2_0
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 2 = n6_d2.length := by decide +kernel
def n6_d3_0 : List (List Nat) := [[w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 :=
  levelStep_fast (nl := 2) (nx := n6_x2) (hintWords 4 32 [0x6c]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0x9a9a9a9a9a9a9a9a
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,8,16,0x80]
def n7_QM : List Nat := [1,4,32,64]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d1_0 : List (List Nat) := [[w41,w94]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l1_0 : LevelN true n7_T 1 n7_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n7_cfg (LevelN_nil true n7_T 0) rfl rfl (by decide +kernel)
def n7_d1 : List (List Nat) := n7_d1_0
theorem n7_l1 : LevelN true n7_T 1 n7_d1 := n7_l1_0
def n7_x1 := toC16 n7_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len1 : 1 = n7_d1.length := by decide +kernel
def n7_d2_0 : List (List Nat) := [[w94,w106,w155],[w94,w126,w165],[w41,w94,w126],[w41,w94,w155],[w41,w94]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 :=
  levelStep_fast (nl := 1) (nx := n7_x1) (hintWords 2 64 [0]) n7_cfg n7_l1 n7_len1 rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 5 = n7_d2.length := by decide +kernel
def n7_d3_0 : List (List Nat) := [[w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 :=
  levelStep_fast (nl := 5) (nx := n7_x2) (hintWords 8 21 [0x4688]) n7_cfg n7_l2 n7_len2 rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)

def n9_T : Nat := 0x9898989898989898
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [8,16,0x80]
def n9_QM : List Nat := [1,2,4,32,64]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 31 3 5 32 0x421 0x7fff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_d1_0 : List (List Nat) := [[w43,w94]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l1_0 : LevelN true n9_T 1 n9_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n9_cfg (LevelN_nil true n9_T 0) rfl rfl (by decide +kernel)
def n9_d1 : List (List Nat) := n9_d1_0
theorem n9_l1 : LevelN true n9_T 1 n9_d1 := n9_l1_0
def n9_x1 := toC16 n9_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len1 : 1 = n9_d1.length := by decide +kernel
def n9_d2_0 : List (List Nat) := [[w94,w126,w162],[w41,w94,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 :=
  levelStep_fast (nl := 1) (nx := n9_x1) (hintWords 2 64 [0]) n9_cfg n9_l1 n9_len1 rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 2 = n9_d2.length := by decide +kernel
def n9_d3_0 : List (List Nat) := [[w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 :=
  levelStep_fast (nl := 2) (nx := n9_x2) (hintWords 4 32 [0x6c]) n9_cfg n9_l2 n9_len2 rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)

def n10_T : Nat := 0x98a898a898a898a8
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n10_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s1 : SliceProp true n10_R n10_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n10_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s2 : SliceProp true n10_R n10_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n10_B n9_B n9_L (by decide +kernel)
def n10_Z : List SliceD := [(0x3333,4,[2,0,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n10_s0
  · exact n10_s1
  · exact n10_s2
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[3,5,7,11,12,15],[0,1,2,4,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [8,32,0x80,0x800,0x1000,0x8000]
def n10_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x2000,0x4000]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 3 3 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d5_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l5_0 : LevelN true n10_T 5 n10_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x840055500aa55]) n10_cfg (LevelN_nil true n10_T 4) rfl rfl (by decide +kernel)
def n10_d5 : List (List Nat) := n10_d5_0
theorem n10_l5 : LevelN true n10_T 5 n10_d5 := n10_l5_0
def n10_x5 := toC16 n10_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len5 : 1 = n10_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 6 :=
  lowSearch n10_B n10_l5 (by decide +kernel)

def n12_T : Nat := 0x2c2c2c2c2c2c2c2c
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [4,8,32]
def n12_QM : List Nat := [1,2,16,64,0x80]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 31 3 5 32 0x421 0x7fff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d1_0 : List (List Nat) := [[w126,w144],[w141,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1_0 : LevelN true n12_T 1 n12_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_d1 : List (List Nat) := n12_d1_0
theorem n12_l1 : LevelN true n12_T 1 n12_d1 := n12_l1_0
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 2 = n12_d1.length := by decide +kernel
def n12_d2_0 : List (List Nat) := [[w126,w150,w155],[w39,w126,w155],[w81,w126,w155],[w72,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2_0 : LevelN true n12_T 2 n12_d2_0 :=
  levelStep_fast (nl := 2) (nx := n12_x1) (hintWords 2 64 [2]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_d2 : List (List Nat) := n12_d2_0
theorem n12_l2 : LevelN true n12_T 2 n12_d2 := n12_l2_0
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 4 = n12_d2.length := by decide +kernel
def n12_d3_0 : List (List Nat) := [[w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 4) (nx := n12_x2) (hintWords 4 32 [0xe4]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)

def n13_T : Nat := 0x2e2e2e2e2e2e2e2e
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4,8,32]
def n13_QM : List Nat := [1,16,64,0x80]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 15 4 4 16 0x1111 0xffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d2_0 : List (List Nat) := [[w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2_0 : LevelN true n13_T 2 n13_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n13_cfg (LevelN_nil true n13_T 1) rfl rfl (by decide +kernel)
def n13_d2 : List (List Nat) := n13_d2_0
theorem n13_l2 : LevelN true n13_T 2 n13_d2 := n13_l2_0
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 1 = n13_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 3 :=
  lowSearch n13_B n13_l2 (by decide +kernel)

def n14_T : Nat := 0x1a1a1a1a1a1a1a1a
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,16]
def n14_QM : List Nat := [1,4,32,64,0x80]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 31 3 5 32 0x421 0x7fff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d1_0 : List (List Nat) := [[w94,w101],[w145,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1_0 : LevelN true n14_T 1 n14_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_d1 : List (List Nat) := n14_d1_0
theorem n14_l1 : LevelN true n14_T 1 n14_d1 := n14_l1_0
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 2 = n14_d1.length := by decide +kernel
def n14_d2_0 : List (List Nat) := [[w94,w150,w155],[w66,w94,w155],[w94,w106,w155],[w41,w94,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2_0 : LevelN true n14_T 2 n14_d2_0 :=
  levelStep_fast (nl := 2) (nx := n14_x1) (hintWords 2 64 [2]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_d2 : List (List Nat) := n14_d2_0
theorem n14_l2 : LevelN true n14_T 2 n14_d2 := n14_l2_0
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 4 = n14_d2.length := by decide +kernel
def n14_d3_0 : List (List Nat) := [[w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3_0 : LevelN true n14_T 3 n14_d3_0 :=
  levelStep_fast (nl := 4) (nx := n14_x2) (hintWords 4 32 [0xe4]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_d3 : List (List Nat) := n14_d3_0
theorem n14_l3 : LevelN true n14_T 3 n14_d3 := n14_l3_0
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)

def n15_T : Nat := 0xacacacacacacacac
def n15_R : List Nat := [0,1,2]
def n15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := []
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by simp [n15_Z]
def n15_C : List (Nat × List (Nat × Nat × Nat)) := []
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,32,0x80]
def n15_QM : List Nat := [1,2,16,64]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 0 0 15 4 4 16 0x1111 0xffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_d2_0 : List (List Nat) := [[w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2_0 : LevelN true n15_T 2 n15_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n15_cfg (LevelN_nil true n15_T 1) rfl rfl (by decide +kernel)
def n15_d2 : List (List Nat) := n15_d2_0
theorem n15_l2 : LevelN true n15_T 2 n15_d2 := n15_l2_0
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 1 = n15_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 3 :=
  lowSearch n15_B n15_l2 (by decide +kernel)

def n16_T : Nat := 0x1aca1aca1aca1aca
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n16_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s1 : SliceProp true n16_R n16_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n16_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s2 : SliceProp true n16_R n16_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n16_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s3 : SliceProp true n16_R n16_T (0xf0f0,4,[1,0,3],false) :=
  mkSlice (w := 4) n16_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s4 : SliceProp true n16_R n16_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n16_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s5 : SliceProp true n16_R n16_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n16_B n14_B n14_L (by decide +kernel)
def n16_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[3,0,2],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[1,0,3],false),(0xff,3,[1,0,2],false),(0xff00,4,[0,1,2],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n16_s0
  · exact n16_s1
  · exact n16_s2
  · exact n16_s3
  · exact n16_s4
  · exact n16_s5
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(4,[]),(1,[]),(5,[]),(3,[(1,0,1)]),(5,[(1,0,1)]),(0,[]),(3,[(3,1,2)]),(0,[(0,0,1)]),(5,[(0,1,2)]),(5,[(3,1,2)]),(0,[(2,0,1)]),(5,[(3,0,1)]),(5,[(0,1,2),(1,0,3)]),(1,[(0,0,2)]),(0,[(0,0,2)]),(1,[(3,0,2)]),(0,[(2,0,2)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[1,3,6,7,9,11,12],[0,2,4,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,64,0x80,0x200,0x800,0x1000]
def n16_QM : List Nat := [1,4,16,32,0x100,0x400,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 19 19 511 7 9 512 0x40201008040201 0x7fffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d3_0 : List (List Nat) := [[w94,w126,w144,w151],[w41,w83,w94,w170],[w126,w146,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [14]) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 3 = n16_d3.length := by decide +kernel
def n16_d4_0 : List (List Nat) := [[w94,w126,w144,w155,w170],[w94,w126,w150,w151,w155],[w25,w94,w126,w150,w155],[w83,w94,w126,w155,w170],[w74,w94,w106,w155,w170],[w41,w74,w94,w155,w170],[w94,w102,w126,w155,w170],[w41,w94,w102,w155,w170],[w41,w94,w136,w155,w170],[w94,w104,w126,w155,w170],[w94,w109,w126,w155,w170],[w94,w126,w155,w160,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 :=
  levelStep_fast (nl := 3) (nx := n16_x3) (hintWords 32 12 [0xa00540201398405,0x42504003d5a1]) n16_cfg n16_l3 n16_len3 rfl (by decide +kernel)
def n16_d4_1 : List (List Nat) := [[w94,w126,w151,w155,w160],[w94,w126,w151,w155,w163]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_1 : LevelN true n16_T 4 n16_d4_1 :=
  levelStep_fast (nl := 3) (nx := n16_x3) (hintWords 2 64 []) n16_cfg n16_l3 n16_len3 rfl (by decide +kernel)
def n16_d4 : List (List Nat) := (n16_d4_0 ++ n16_d4_1)
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := (LevelN_append n16_l4_0 n16_l4_1)
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 14 = n16_d4.length := by decide +kernel
def n16_d5_0 : List (List Nat) := [[w94,w126,w150,w155,w170],[w72,w94,w126,w155,w170],[w74,w94,w126,w155,w170],[w94,w106,w155,w170],[w41,w94,w126,w155,w170],[w41,w94,w155,w170],[w45,w94,w126,w155,w170],[w94,w126,w151,w155,w170],[w94,w126,w151,w155],[w25,w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5_0 : LevelN true n16_T 5 n16_d5_0 :=
  levelStep_fast (nl := 14) (nx := n16_x4) (hintWords 64 10 [0x41145043041043,0x42040053181043,0xc1043000554044,0x7084102007,0xc1042102000000,0x82208082582002,0xc3102102617084,0x2890000000c30c3,0x328a0c00c05ca,0x47059040000000,0x410c2044040041,0x2c10c00410c0043,0x300c05a040001,0x2cc0000006c12c1,0x70100000000060b,0x817410010411c1,0x84084081041043,0xc10821040821de,0x80082104080001,0x4143c2102002002,0x8000000241f08f,0x23e0,0x104104104104004,0x11495440100104,0]) n16_cfg n16_l4 n16_len4 rfl (by decide +kernel)
def n16_d5 : List (List Nat) := n16_d5_0
theorem n16_l5 : LevelN true n16_T 5 n16_d5 := n16_l5_0
def n16_x5 := toC16 n16_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len5 : 10 = n16_d5.length := by decide +kernel
def n16_d6_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l6_0 : LevelN true n16_T 6 n16_d6_0 :=
  levelStep_fast (nl := 10) (nx := n16_x5) (hintWords 32 12 [0xa9087a000719e63,0xdeb2420f17002c3,0x7080]) n16_cfg n16_l5 n16_len5 rfl (by decide +kernel)
def n16_d6 : List (List Nat) := n16_d6_0
theorem n16_l6 : LevelN true n16_T 6 n16_d6 := n16_l6_0
def n16_x6 := toC16 n16_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len6 : 1 = n16_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 7 :=
  lowSearch n16_B n16_l6 (by decide +kernel)

def n17_T : Nat := 0xbebebebebebebebe
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,16,32,0x80]
def n17_QM : List Nat := [1,64]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 3 6 2 4 0x555 0xfff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d1_0 : List (List Nat) := [[w66,w162]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l1_0 : LevelN true n17_T 1 n17_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n17_cfg (LevelN_nil true n17_T 0) rfl rfl (by decide +kernel)
def n17_d1 : List (List Nat) := n17_d1_0
theorem n17_l1 : LevelN true n17_T 1 n17_d1 := n17_l1_0
def n17_x1 := toC16 n17_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len1 : 1 = n17_d1.length := by decide +kernel
def n17_d2_0 : List (List Nat) := [[w94,w126,w162],[w66,w94,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2_0 : LevelN true n17_T 2 n17_d2_0 :=
  levelStep_fast (nl := 1) (nx := n17_x1) (hintWords 2 64 [0]) n17_cfg n17_l1 n17_len1 rfl (by decide +kernel)
def n17_d2 : List (List Nat) := n17_d2_0
theorem n17_l2 : LevelN true n17_T 2 n17_d2 := n17_l2_0
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 2 = n17_d2.length := by decide +kernel
def n17_d3_0 : List (List Nat) := [[w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 2) (nx := n17_x2) (hintWords 4 32 [0xc6]) n17_cfg n17_l2 n17_len2 rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)

def n18_T : Nat := 0x1ade1ade1ade1ade
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x5555,3,[2,1,3],false) :=
  mkSlice (w := 0) n18_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xf0f0,3,[3,0,1],true) :=
  mkSlice (w := 4) n18_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n18_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s3 : SliceProp true n18_R n18_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n18_B n14_B n14_L (by decide +kernel)
def n18_Z : List SliceD := [(0x5555,3,[2,1,3],false),(0xf0f0,3,[3,0,1],true),(0xff,4,[1,0,2],false),(0xff00,4,[0,1,2],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n18_s0
  · exact n18_s1
  · exact n18_s2
  · exact n18_s3
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(3,[(1,0,1)]),(2,[]),(1,[]),(3,[(3,0,1),(2,2,3)]),(3,[(3,0,1)]),(3,[(0,1,2),(1,0,3)]),(3,[(0,1,2)]),(3,[(3,1,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[1,2,3,4,6,7,9,11,12],[0,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,8,16,64,0x80,0x200,0x800,0x1000]
def n18_QM : List Nat := [1,32,0x100,0x400,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 10 10 127 9 7 128 0x102040810204081 0x7fffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d3_0 : List (List Nat) := [[w94,w101,w126,w170],[w126,w145,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [61]) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 2 = n18_d3.length := by decide +kernel
def n18_d4_0 : List (List Nat) := [[w94,w126,w150,w155,w170],[w66,w94,w126,w155,w170],[w72,w94,w126,w155,w170],[w94,w106,w126,w155,w170],[w41,w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 :=
  levelStep_fast (nl := 2) (nx := n18_x3) (hintWords 16 16 [0x93081b16a4032]) n18_cfg n18_l3 n18_len3 rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 5 = n18_d4.length := by decide +kernel
def n18_d5_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 :=
  levelStep_fast (nl := 5) (nx := n18_x4) (hintWords 16 16 [0xe44d0101c141b1a1,0x4040000030]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
def n18_x5 := toC16 n18_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len5 : 1 = n18_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 :=
  lowSearch n18_B n18_l5 (by decide +kernel)

def n19_T : Nat := 0x3e3e3e3e3e3e3e3e
def n19_R : List Nat := [0,1,2]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := []
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by simp [n19_Z]
def n19_C : List (Nat × List (Nat × Nat × Nat)) := []
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,4,8,16,32]
def n19_QM : List Nat := [1,64,0x80]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 0 0 7 5 3 8 0x1249 0x7fff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d1_0 : List (List Nat) := [[w126,w156]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l1_0 : LevelN true n19_T 1 n19_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n19_cfg (LevelN_nil true n19_T 0) rfl rfl (by decide +kernel)
def n19_d1 : List (List Nat) := n19_d1_0
theorem n19_l1 : LevelN true n19_T 1 n19_d1 := n19_l1_0
def n19_x1 := toC16 n19_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len1 : 1 = n19_d1.length := by decide +kernel
def n19_d2_0 : List (List Nat) := [[w126,w150,w155],[w33,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2_0 : LevelN true n19_T 2 n19_d2_0 :=
  levelStep_fast (nl := 1) (nx := n19_x1) (hintWords 2 64 [1]) n19_cfg n19_l1 n19_len1 rfl (by decide +kernel)
def n19_d2 : List (List Nat) := n19_d2_0
theorem n19_l2 : LevelN true n19_T 2 n19_d2 := n19_l2_0
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 2 = n19_d2.length := by decide +kernel
def n19_d3_0 : List (List Nat) := [[w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 :=
  levelStep_fast (nl := 2) (nx := n19_x2) (hintWords 4 32 [0x6c]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 :=
  lowSearch n19_B n19_l3 (by decide +kernel)

def n21_T : Nat := 0xaf80af80af80af8
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n21_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n21_B n13_B n13_L (by decide +kernel)
def n21_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n21_s0
  · exact n21_s1
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(2,0,1)]),(0,[(2,0,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [8,16,32,64,0x80,0x200,0x800]
def n21_QM : List Nat := [1,2,4,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d4_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xd904]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)

def n24_T : Nat := 0xafe0afe0afe0afe
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := []
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by simp [n24_Z]
def n24_C : List (Nat × List (Nat × Nat × Nat)) := []
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x800]
def n24_QM : List Nat := [1,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_d3_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3_0 : LevelN true n24_T 3 n24_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_d3 : List (List Nat) := n24_d3_0
theorem n24_l3 : LevelN true n24_T 3 n24_d3 := n24_l3_0
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)

def n25_T : Nat := 0xee00ee00ee00ee0
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n25_B n6_B n6_L (by decide +kernel)
def n25_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n25_s0
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [32,64,0x80,0x200,0x400,0x800]
def n25_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d4_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l4_0 : LevelN true n25_T 4 n25_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n25_cfg (LevelN_nil true n25_T 3) rfl rfl (by decide +kernel)
def n25_d4 : List (List Nat) := n25_d4_0
theorem n25_l4 : LevelN true n25_T 4 n25_d4 := n25_l4_0
def n25_x4 := toC16 n25_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len4 : 1 = n25_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 5 :=
  lowSearch n25_B n25_l4 (by decide +kernel)

def n26_T : Nat := 0xaaecaaecaaecaaec
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n26_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x4000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_d3_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3_0 : LevelN true n26_T 3 n26_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_d3 : List (List Nat) := n26_d3_0
theorem n26_l3 : LevelN true n26_T 3 n26_d3 := n26_l3_0
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 :=
  lowSearch n26_B n26_l3 (by decide +kernel)

def n27_T : Nat := 0x3ce03ce03ce03ce
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n27_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s1 : SliceProp true n27_R n27_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n27_B n19_B n19_L (by decide +kernel)
def n27_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xf0f,4,[0,1,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n27_s0
  · exact n27_s1
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,1)]),(1,[]),(1,[(2,0,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,4,8,64,0x80,0x100,0x200]
def n27_QM : List Nat := [1,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_d4_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4_0 : LevelN true n27_T 4 n27_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xac84]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_d4 : List (List Nat) := n27_d4_0
theorem n27_l4 : LevelN true n27_T 4 n27_d4 := n27_l4_0
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)

def n28_T : Nat := 0xaeeaaeeaaeeaaeea
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n28_B n17_B n17_L (by decide +kernel)
def n28_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(3,0,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[1,3,5,6,7,9,10,11,13,15],[0,2,4,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n28_QM : List Nat := [1,4,16,0x100,0x1000,0x4000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 5 5 63 10 6 64 0x41041041041041 0xfffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d4_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l4_0 : LevelN true n28_T 4 n28_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440]) n28_cfg (LevelN_nil true n28_T 3) rfl rfl (by decide +kernel)
def n28_d4 : List (List Nat) := n28_d4_0
theorem n28_l4 : LevelN true n28_T 4 n28_d4 := n28_l4_0
def n28_x4 := toC16 n28_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len4 : 1 = n28_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 5 :=
  lowSearch n28_B n28_l4 (by decide +kernel)

def n31_T : Nat := 0x880088008800880
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n31_B n6_B n6_L (by decide +kernel)
def n31_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n31_s0
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[7,11],[0,1,2,3,4,5,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [0x80,0x800]
def n31_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 5 5 16383 2 14 16384 0x4001 0xfffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d4_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x4688000000]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)

def n34_T : Nat := 0xeaea0000eaea00
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n34_B n31_B n31_L (by decide +kernel)
def n34_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n34_s0
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[9,11,13,14,15,17,19,21,22,23],[0,1,2,3,4,5,6,7,8,10,12,16,18,20,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000]
def n34_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x100,0x400,0x1000,0x10000,0x40000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 4 4 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d5_0 : List (List Nat) := [[w94,w126,w155,w170,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x38055]) n34_cfg (LevelN_nil true n34_T 4) rfl rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
def n34_x5 := toC16 n34_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len5 : 1 = n34_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 6 :=
  lowSearch n34_B n34_l5 (by decide +kernel)

def n36_T : Nat := 0x2aee2aee2aee2aee
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800,0x2000]
def n36_QM : List Nat := [1,16,0x100,0x400,0x1000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d3_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_d3 : List (List Nat) := n36_d3_0
theorem n36_l3 : LevelN true n36_T 3 n36_d3 := n36_l3_0
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 1 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 4 :=
  lowSearch n36_B n36_l3 (by decide +kernel)

def n37_T : Nat := 0xadf8adf8adf8adf8
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n37_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n37_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xf0f,3,[1,3,0],false) :=
  mkSlice (w := 0) n37_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xff00,4,[2,1,0],true) :=
  mkSlice (w := 8) n37_B n14_B n14_L (by decide +kernel)
def n37_Z : List SliceD := [(0x3333,4,[2,0,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[1,3,0],false),(0xff00,4,[2,1,0],true)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(1,[]),(0,[]),(1,[(3,0,2),(1,0,1)]),(0,[(3,1,2)]),(1,[(1,0,1)]),(1,[(3,0,2)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[3,4,5,6,7,8,10,11,13,15],[0,1,2,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,16,32,64,0x80,0x100,0x400,0x800,0x2000,0x8000]
def n37_QM : List Nat := [1,2,4,0x200,0x1000,0x4000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 8 8 63 10 6 64 0x41041041041041 0xfffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_d3_0 : List (List Nat) := [[w74,w126,w155,w162],[w94,w126,w155,w158],[w33,w74,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x16c]) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_d3 : List (List Nat) := n37_d3_0
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := n37_l3_0
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 3 = n37_d3.length := by decide +kernel
def n37_d4_0 : List (List Nat) := [[w94,w126,w155,w162,w170],[w33,w94,w126,w155,w170],[w74,w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 :=
  levelStep_fast (nl := 3) (nx := n37_x3) (hintWords 16 16 [0x5755700a90232368,0x57a877]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 3 = n37_d4.length := by decide +kernel
def n37_d5_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 :=
  levelStep_fast (nl := 3) (nx := n37_x4) (hintWords 16 16 [0xa000001981222232,0x1010000132221]) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_d5 : List (List Nat) := n37_d5_0
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := n37_l5_0
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 1 = n37_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 6 :=
  lowSearch n37_B n37_l5 (by decide +kernel)

def n38_T : Nat := 0xaac0aac0aac0aac0
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n38_B n15_B n15_L (by decide +kernel)
def n38_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n38_s0
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000]
def n38_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d3_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_d3 : List (List Nat) := n38_d3_0
theorem n38_l3 : LevelN true n38_T 3 n38_d3 := n38_l3_0
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 4 :=
  lowSearch n38_B n38_l3 (by decide +kernel)

def n39_T : Nat := 0xeac8eac8eac8eac8
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n39_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d3_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 4 :=
  lowSearch n39_B n39_l3 (by decide +kernel)

def n40_T : Nat := 0xaad8aad8aad8aad8
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n40_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xff,3,[1,2,0],false) :=
  mkSlice (w := 0) n40_B n15_B n15_L (by decide +kernel)
def n40_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xff,3,[1,2,0],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n40_s0
  · exact n40_s1
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(1,[])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def n40_QM : List Nat := [1,2,4,32,0x100,0x400,0x1000,0x4000]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d4_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff90]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_d4 : List (List Nat) := n40_d4_0
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := n40_l4_0
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)

def n41_T : Nat := 0xaad8fa88aad8fa88
def n41_R : List Nat := [0,1,2,3,4]
def n41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,1,9),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n41_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0x33333333,6,[3,0,2,4],false) :=
  mkSlice (w := 0) n41_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n41_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s3 : SliceProp true n41_R n41_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n41_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s4 : SliceProp true n41_R n41_T (0xff00ff,4,[1,2,4,0],false) :=
  mkSlice (w := 0) n41_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s5 : SliceProp true n41_R n41_T (0xffff,4,[0,3,2,1],false) :=
  mkSlice (w := 0) n41_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s6 : SliceProp true n41_R n41_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n41_B n40_B n40_L (by decide +kernel)
def n41_Z : List SliceD := [(0x11111111,4,[2,3,4],false),(0x33333333,6,[3,0,2,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff,4,[1,2,4,0],false),(0xffff,4,[0,3,2,1],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
  · exact n41_s3
  · exact n41_s4
  · exact n41_s5
  · exact n41_s6
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(2,[(1,0,1)]),(2,[(3,0,1)]),(2,[(1,0,3)]),(5,[]),(4,[]),(3,[(0,0,1)]),(3,[]),(3,[(1,0,2)]),(3,[(2,0,2)]),(6,[]),(3,[(3,0,3)]),(3,[(2,1,2)]),(0,[]),(1,[]),(3,[(2,0,1),(1,2,4)]),(3,[(2,1,2),(2,0,4)]),(3,[(0,0,1),(3,2,4)]),(3,[(2,0,1)]),(6,[(2,0,1)]),(3,[(2,0,1),(1,0,3)]),(0,[(2,0,2)]),(3,[(2,0,1),(3,0,3)]),(0,[(0,0,2)]),(3,[(3,0,3),(1,0,2)]),(0,[(0,0,2),(0,0,1)]),(0,[(0,0,1),(0,0,2)]),(3,[(1,1,2),(1,0,2)]),(0,[(0,0,1)]),(3,[(2,0,2),(3,0,3)]),(6,[(3,0,2)]),(3,[(3,0,2)]),(3,[(1,0,2),(3,0,3)]),(0,[(2,0,2),(2,0,1)]),(3,[(1,1,2),(3,0,2)]),(3,[(0,0,1),(1,2,4)]),(0,[(2,0,1)]),(3,[(1,0,3)]),(3,[(1,1,2),(1,0,3)]),(6,[(1,0,2)]),(3,[(1,1,2),(3,0,3)]),(3,[(1,1,2)]),(2,[(1,0,2)]),(3,[(1,0,2),(1,1,2)]),(3,[(1,0,2),(0,1,4)]),(2,[(3,0,2)]),(3,[(3,0,2),(1,1,2)]),(2,[(3,0,3)]),(6,[(1,1,3)]),(6,[(2,1,3)]),(3,[(3,0,3),(1,1,4)]),(3,[(3,0,3),(0,0,1)]),(3,[(3,0,3),(1,1,2)]),(3,[(3,0,3),(2,1,2)]),(1,[(0,0,3)]),(3,[(0,2,3)]),(6,[(2,2,3)]),(1,[(0,0,3),(2,2,4)]),(3,[(3,2,3)]),(1,[(3,0,3)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[]],[3,7,9,11,12,13,14,15,19,20,22,23,25,27,29,31],[0,1,2,4,5,6,8,10,16,17,18,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [8,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def n41_QM : List Nat := [1,2,4,16,32,64,0x100,0x400,0x10000,0x20000,0x40000,0x200000,0x1000000,0x4000000,0x10000000,0x40000000]
def n41_C16 := toC16 n41_t.cuts
def n41_K16 := toC16 (n41_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 60 60 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 n41_K16 := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_d2_0 : List (List Nat) := [[w71,w160,w189],[w20,w95,w189]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2_0 : LevelN true n41_T 2 n41_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 12 [25]) n41_cfg (LevelN_nil true n41_T 1) rfl rfl (by decide +kernel)
def n41_d2 : List (List Nat) := n41_d2_0
theorem n41_l2 : LevelN true n41_T 2 n41_d2 := n41_l2_0
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 2 = n41_d2.length := by decide +kernel
def n41_d3_0 : List (List Nat) := [[w70,w71,w94,w189],[w94,w126,w170,w179],[w12,w20,w94,w189],[w72,w140,w161,w170],[w71,w94,w99,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 2) (nx := n41_x2) (hintWords 64 10 [0x87d6bc]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_d3 : List (List Nat) := n41_d3_0
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := n41_l3_0
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 5 = n41_d3.length := by decide +kernel
def n41_d4_0 : List (List Nat) := [[w94,w155,w170,w175,w198],[w26,w39,w94,w170,w198],[w71,w72,w94,w141,w170],[w12,w72,w94,w141,w170],[w23,w72,w94,w170,w198],[w70,w71,w94,w126,w170],[w70,w72,w94,w189,w198],[w12,w94,w126,w170,w180],[w72,w94,w126,w170,w177],[w12,w20,w94,w126,w170],[w20,w72,w94,w189,w198],[w71,w94,w98,w126,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 :=
  levelStep_fast (nl := 5) (nx := n41_x3) (hintWords 64 10 [0x75cf1bf185d6554,0xf64fa38be83d]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4_1 : List (List Nat) := [[w72,w73,w94,w126,w170],[w71,w72,w126,w161,w170],[w71,w72,w94,w140,w170],[w71,w72,w94,w170,w189],[w12,w72,w94,w170,w189],[w72,w94,w99,w170,w198],[w94,w126,w170,w178,w198],[w21,w94,w126,w170,w198],[w94,w126,w153,w170,w198],[w87,w94,w155,w170,w198],[w24,w75,w94,w155,w170],[w75,w94,w126,w153,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_1 : LevelN true n41_T 4 n41_d4_1 :=
  levelStep_fast (nl := 5) (nx := n41_x3) (hintWords 128 9 [0x3e505e03c4cfcbbf,0x27460a015]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4_2 : List (List Nat) := [[w75,w87,w94,w155,w170],[w94,w96,w126,w170,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_2 : LevelN true n41_T 4 n41_d4_2 :=
  levelStep_fast (nl := 5) (nx := n41_x3) (hintWords 64 10 [47]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4 : List (List Nat) := (n41_d4_0 ++ (n41_d4_1 ++ n41_d4_2))
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := (LevelN_append n41_l4_0 (LevelN_append n41_l4_1 n41_l4_2))
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 26 = n41_d4.length := by decide +kernel
def n41_d5_0 : List (List Nat) := [[w94,w155,w170,w176,w198],[w39,w94,w155,w167,w170,w198],[w27,w39,w94,w155,w170,w198],[w72,w94,w141,w170,w198],[w70,w72,w94,w126,w170,w198],[w72,w94,w126,w170,w180,w198],[w20,w72,w94,w126,w170,w198],[w72,w94,w98,w126,w170,w198],[w71,w72,w94,w126,w170,w198],[w71,w72,w94,w126,w170],[w12,w72,w94,w126,w170],[w72,w94,w100,w126,w170,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_0 : LevelN true n41_T 5 n41_d5_0 :=
  levelStep_fast (nl := 26) (nx := n41_x4) (hintWords 128 9 [0xf1a348901a3468f,0x124f4900780000f,0x21a341067ef8106,0x4385046821008140,0x468a3411f3d10682,0x1e1a092c83c34147,0xb165e5254b24f1e,0x1e2f2cb978f04bbe,0x3f4e94f1e162cf0b,0x16566152b16195]) n41_cfg n41_l4 n41_len4 rfl (by decide +kernel)
def n41_d5_1 : List (List Nat) := [[w72,w94,w170,w189,w198],[w72,w94,w126,w167,w170,w198],[w27,w72,w94,w126,w170,w198],[w94,w155,w170,w184,w189,w198],[w94,w155,w184,w189,w198],[w49,w94,w155,w170,w184,w198],[w74,w94,w155,w189,w198],[w94,w155,w170,w189,w203],[w94,w126,w155,w170,w181,w198],[w75,w94,w155,w170,w189,w198],[w75,w94,w143,w155,w170],[w75,w94,w126,w155,w170,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_1 : LevelN true n41_T 5 n41_d5_1 :=
  levelStep_fast (nl := 26) (nx := n41_x4) (hintWords 128 9 [0xd992e6828d080a9,0xc1a341021a0868d,0x463428d053e702,0xd54a950d0a146ab,0x2a46a86ab566cd8d,0x2d0a882aa0ab152a,0x265cb868d5a346ae,0x264cc17831a3468d,0x501a001b006c5826,0x308c06d10010207,0x2f1ac97b36411784,0x5d31abc252]) n41_cfg n41_l4 n41_len4 rfl (by decide +kernel)
def n41_d5_2 : List (List Nat) := [[w75,w86,w94,w126,w155,w170],[w75,w94,w155,w170,w189],[w27,w94,w155,w170,w189,w198],[w94,w126,w155,w170,w183,w198],[w26,w94,w126,w170,w198],[w94,w97,w126,w155,w170,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_2 : LevelN true n41_T 5 n41_d5_2 :=
  levelStep_fast (nl := 26) (nx := n41_x4) (hintWords 128 9 [0x545ea14036035784,0x2f5e3578d1a346b4,0x700342055ed5a34,0x387ae5c049f541cf,0x300342050a14284]) n41_cfg n41_l4 n41_len4 rfl (by decide +kernel)
def n41_d5 : List (List Nat) := (n41_d5_0 ++ (n41_d5_1 ++ n41_d5_2))
theorem n41_l5 : LevelN true n41_T 5 n41_d5 := (LevelN_append n41_l5_0 (LevelN_append n41_l5_1 n41_l5_2))
def n41_x5 := toC16 n41_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len5 : 30 = n41_d5.length := by decide +kernel
def n41_d6_0 : List (List Nat) := [[w39,w94,w155,w170,w198],[w72,w94,w126,w170,w198],[w94,w126,w155,w170,w184,w198],[w74,w94,w126,w155,w170,w198],[w94,w126,w155,w170,w203],[w75,w94,w126,w155,w170,w198],[w75,w94,w126,w155,w170],[w94,w155,w170,w189,w198],[w94,w126,w155,w167,w170,w198],[w27,w94,w126,w155,w170,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6_0 : LevelN true n41_T 6 n41_d6_0 :=
  levelStep_fast (nl := 30) (nx := n41_x5) (hintWords 128 9 [0x18000,0xf0000,0xd24489122400000,0xd263498d1a3468d,0x132648912244890d,0x70e1df1326f4912,0x42830068d04fc10d,0xd1b1e31e3d16243,0xd1a3468d1a34102,0xd900868d1a7869e,0x1e3d2411e043410d,0x51a1468d10346ca,0x2a1b325aa1a34285,0x8013400d003468d,0xa0834488101c407,0x50000285101420a,0x50a7c2870a34685,0x51a7c68d0814505,0x59c1568d1a14685,0xd1a0c18d1a7cf85,0xd1a346a54a952a5,0xd06941a5142c50d,0xa06285031a36783,0xa4a292a54a94503,0xa082850a142850a,0x41a342040000204,0x408142500a2c207,0xa14105041a2c68d,0xa081052f0836884,0xa142820a141020a,0xb161068d0949784,0xd1b50253082c584,0xb162c58b1a357af,0x2f16bc58d1a3468d,0xb162d78d1b5578d,0x4b0b214a952a548b,0x6809c146cc,0x290b568b09ec0680,0x2900000000aa54a9,0x5003002952c1829,0x3d6c0000001582b0,0x5082828dae164b7,0x50a146851a00280,0x40b602b70e14385,0x50a102840a1428a,0x41a100041a12c84,0x3e761428a08e8207,0x51411dd6082a53a,0x10284]) n41_cfg n41_l5 n41_len5 rfl (by decide +kernel)
def n41_d6 : List (List Nat) := n41_d6_0
theorem n41_l6 : LevelN true n41_T 6 n41_d6 := n41_l6_0
def n41_x6 := toC16 n41_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len6 : 10 = n41_d6.length := by decide +kernel
def n41_d7_0 : List (List Nat) := [[w94,w126,w155,w170,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7_0 : LevelN true n41_T 7 n41_d7_0 :=
  levelStep_fast (nl := 10) (nx := n41_x6) (hintWords 128 9 [0x70e1c6bc000070d,0xa1afc6be1af4387,0xd001c0078504540,0x14006801c36180,0x714283870e1c387,0x45142a207]) n41_cfg n41_l6 n41_len6 rfl (by decide +kernel)
def n41_d7 : List (List Nat) := n41_d7_0
theorem n41_l7 : LevelN true n41_T 7 n41_d7 := n41_l7_0
def n41_x7 := toC16 n41_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len7 : 1 = n41_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 8 :=
  lowSearch n41_B n41_l7 (by decide +kernel)

def n42_T : Nat := 0x1818181818181818
def n42_R : List Nat := [0,1,2]
def n42_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
def n42_Z : List SliceD := []
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by simp [n42_Z]
def n42_C : List (Nat × List (Nat × Nat × Nat)) := []
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [8,16]
def n42_QM : List Nat := [1,2,4,32,64,0x80]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 0 0 63 2 6 64 65 0xfff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d2_0 : List (List Nat) := [[w78,w150,w155],[w94,w126,w156],[w94,w101,w126],[w94,w147,w155],[w40,w126,w155],[w85,w126,w155],[w43,w94,w155],[w33,w72,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l2_0 : LevelN true n42_T 2 n42_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n42_cfg (LevelN_nil true n42_T 1) rfl rfl (by decide +kernel)
def n42_d2 : List (List Nat) := n42_d2_0
theorem n42_l2 : LevelN true n42_T 2 n42_d2 := n42_l2_0
def n42_x2 := toC16 n42_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len2 : 8 = n42_d2.length := by decide +kernel
def n42_d3_0 : List (List Nat) := [[w78,w94,w126,w155],[w94,w126,w150,w155],[w39,w94,w126,w155],[w81,w94,w126,w155],[w94,w126,w155,w162],[w33,w94,w126,w155],[w41,w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3_0 : LevelN true n42_T 3 n42_d3_0 :=
  levelStep_fast (nl := 8) (nx := n42_x2) (hintWords 16 16 [0xf76dc3a100]) n42_cfg n42_l2 n42_len2 rfl (by decide +kernel)
def n42_d3 : List (List Nat) := n42_d3_0
theorem n42_l3 : LevelN true n42_T 3 n42_d3 := n42_l3_0
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 7 = n42_d3.length := by decide +kernel
def n42_d4_0 : List (List Nat) := [[w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 7) (nx := n42_x3) (hintWords 16 16 [0x6cbad5439210]) n42_cfg n42_l3 n42_len3 rfl (by decide +kernel)
def n42_d4 : List (List Nat) := n42_d4_0
theorem n42_l4 : LevelN true n42_T 4 n42_d4 := n42_l4_0
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 1 = n42_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 5 :=
  lowSearch n42_B n42_l4 (by decide +kernel)

def n44_T : Nat := 0xbcbcbcbcbcbcbcbc
def n44_R : List Nat := [0,1,2]
def n44_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [4,8,16,32,0x80]
def n44_QM : List Nat := [1,2,64]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 0 7 5 3 8 0x1249 0x7fff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d1_0 : List (List Nat) := [[w69,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l1_0 : LevelN true n44_T 1 n44_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n44_cfg (LevelN_nil true n44_T 0) rfl rfl (by decide +kernel)
def n44_d1 : List (List Nat) := n44_d1_0
theorem n44_l1 : LevelN true n44_T 1 n44_d1 := n44_l1_0
def n44_x1 := toC16 n44_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len1 : 1 = n44_d1.length := by decide +kernel
def n44_d2_0 : List (List Nat) := [[w78,w126,w155],[w66,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l2_0 : LevelN true n44_T 2 n44_d2_0 :=
  levelStep_fast (nl := 1) (nx := n44_x1) (hintWords 2 64 [1]) n44_cfg n44_l1 n44_len1 rfl (by decide +kernel)
def n44_d2 : List (List Nat) := n44_d2_0
theorem n44_l2 : LevelN true n44_T 2 n44_d2 := n44_l2_0
def n44_x2 := toC16 n44_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len2 : 2 = n44_d2.length := by decide +kernel
def n44_d3_0 : List (List Nat) := [[w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 2) (nx := n44_x2) (hintWords 4 32 [0xe4]) n44_cfg n44_l2 n44_len2 rfl (by decide +kernel)
def n44_d3 : List (List Nat) := n44_d3_0
theorem n44_l3 : LevelN true n44_T 3 n44_d3 := n44_l3_0
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 1 = n44_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 4 :=
  lowSearch n44_B n44_l3 (by decide +kernel)

def n45_T : Nat := 0x19aa19aa19aa19aa
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,11,15),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n45_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n45_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n45_B n44_B n44_L (by decide +kernel)
def n45_Z : List SliceD := [(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[2,0,1],true)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(2,[]),(1,[(3,0,1),(2,2,3)]),(1,[(3,0,1)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[]],[1,3,5,7,8,11,12],[0,2,4,6,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [2,8,32,0x80,0x100,0x800,0x1000]
def n45_QM : List Nat := [1,4,16,64,0x200,0x400,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
def n45_K16 := toC16 (n45_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n45_PM n45_QM n45_C16 n45_K16 := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_d3_0 : List (List Nat) := [[w94,w103,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3_0 : LevelN true n45_T 3 n45_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_d3 : List (List Nat) := n45_d3_0
theorem n45_l3 : LevelN true n45_T 3 n45_d3 := n45_l3_0
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 1 = n45_d3.length := by decide +kernel
def n45_d4_0 : List (List Nat) := [[w78,w94,w126,w155,w170],[w94,w126,w150,w155,w170],[w39,w94,w126,w155,w170],[w66,w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4_0 : LevelN true n45_T 4 n45_d4_0 :=
  levelStep_fast (nl := 1) (nx := n45_x3) (hintWords 8 21 [0xb99040281]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_d4 : List (List Nat) := n45_d4_0
theorem n45_l4 : LevelN true n45_T 4 n45_d4 := n45_l4_0
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 4 = n45_d4.length := by decide +kernel
def n45_d5_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5_0 : LevelN true n45_T 5 n45_d5_0 :=
  levelStep_fast (nl := 4) (nx := n45_x4) (hintWords 16 16 [0x1033330000109876,0x303333330000]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_d5 : List (List Nat) := n45_d5_0
theorem n45_l5 : LevelN true n45_T 5 n45_d5 := n45_l5_0
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 1 = n45_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 6 :=
  lowSearch n45_B n45_l5 (by decide +kernel)

def n48_T : Nat := 0x3c203c203c203c2
def n48_R : List Nat := [0,1,2,3]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n48_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xaaaa,4,[3,1,2],true) :=
  mkSlice (w := 1) n48_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0xff,4,[1,2,0],false) :=
  mkSlice (w := 0) n48_B n9_B n9_L (by decide +kernel)
def n48_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0xaaaa,4,[3,1,2],true),(0xff,4,[1,2,0],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,6,7,8,9],[0,2,3,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,64,0x80,0x100,0x200]
def n48_QM : List Nat := [1,4,8,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n48_C16 := toC16 n48_t.cuts
def n48_K16 := toC16 (n48_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 7 7 2047 5 11 2048 0x100200400801 0x7fffffffffffff n48_PM n48_QM n48_C16 n48_K16 := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_d5_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5_0 : LevelN true n48_T 5 n48_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x58c000028924a249,6]) n48_cfg (LevelN_nil true n48_T 4) rfl rfl (by decide +kernel)
def n48_d5 : List (List Nat) := n48_d5_0
theorem n48_l5 : LevelN true n48_T 5 n48_d5 := n48_l5_0
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 1 = n48_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 6 :=
  lowSearch n48_B n48_l5 (by decide +kernel)

def n50_T : Nat := 0x8a008a008a008a0
def n50_R : List Nat := [0,1,2,3]
def n50_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n50_B n12_B n12_L (by decide +kernel)
def n50_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [32,0x80,0x800]
def n50_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d4_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l4_0 : LevelN true n50_T 4 n50_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n50_cfg (LevelN_nil true n50_T 3) rfl rfl (by decide +kernel)
def n50_d4 : List (List Nat) := n50_d4_0
theorem n50_l4 : LevelN true n50_T 4 n50_d4 := n50_l4_0
def n50_x4 := toC16 n50_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len4 : 1 = n50_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 5 :=
  lowSearch n50_B n50_l4 (by decide +kernel)

def n51_T : Nat := 0x2aea2aea2aea2aea
def n51_R : List Nat := [0,1,2,3]
def n51_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_s0 : SliceProp true n51_R n51_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n51_B n13_B n13_L (by decide +kernel)
def n51_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by
  simp only [n51_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n51_s0
def n51_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000]
def n51_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x4000,0x8000]
def n51_C16 := toC16 n51_t.cuts
def n51_K16 := toC16 (n51_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n51_PM n51_QM n51_C16 n51_K16 := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_d3_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l3_0 : LevelN true n51_T 3 n51_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n51_cfg (LevelN_nil true n51_T 2) rfl rfl (by decide +kernel)
def n51_d3 : List (List Nat) := n51_d3_0
theorem n51_l3 : LevelN true n51_T 3 n51_d3 := n51_l3_0
def n51_x3 := toC16 n51_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len3 : 1 = n51_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 4 :=
  lowSearch n51_B n51_l3 (by decide +kernel)

def n52_T : Nat := 0xa8c8a8c8a8c8a8c8
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n52_B n15_B n15_L (by decide +kernel)
def n52_Z : List SliceD := [(0xf0f0,3,[0,1,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n52_s0
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[],[3,6,7,11,13,15],[0,1,2,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [8,64,0x80,0x800,0x2000,0x8000]
def n52_QM : List Nat := [1,2,4,16,32,0x100,0x200,0x400,0x1000,0x4000]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d4_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4_0 : LevelN true n52_T 4 n52_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n52_cfg (LevelN_nil true n52_T 3) rfl rfl (by decide +kernel)
def n52_d4 : List (List Nat) := n52_d4_0
theorem n52_l4 : LevelN true n52_T 4 n52_d4 := n52_l4_0
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 1 = n52_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 5 :=
  lowSearch n52_B n52_l4 (by decide +kernel)

def n54_T : Nat := 0xaca0aca0aca0aca
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n54_B n13_B n13_L (by decide +kernel)
def n54_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [2,8,64,0x80,0x200,0x800]
def n54_QM : List Nat := [1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d3_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_0 : LevelN true n54_T 3 n54_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n54_cfg (LevelN_nil true n54_T 2) rfl rfl (by decide +kernel)
def n54_d3 : List (List Nat) := n54_d3_0
theorem n54_l3 : LevelN true n54_T 3 n54_d3 := n54_l3_0
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 1 = n54_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 4 :=
  lowSearch n54_B n54_l3 (by decide +kernel)

def n57_T : Nat := 0x8bf08bf08bf08bf0
def n57_R : List Nat := [0,1,2,3]
def n57_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_B : baseOK n57_T n57_R n57_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s0 : SliceProp true n57_R n57_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n57_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s1 : SliceProp true n57_R n57_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n57_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s2 : SliceProp true n57_R n57_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n57_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_s3 : SliceProp true n57_R n57_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n57_B n13_B n13_L (by decide +kernel)
def n57_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xff00,3,[2,1,0],true)]
theorem n57_Z_ok : ∀ s ∈ n57_Z, SliceProp true n57_R n57_T s := by
  simp only [n57_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n57_s0
  · exact n57_s1
  · exact n57_s2
  · exact n57_s3
def n57_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(0,0,2)]),(0,[(0,1,2),(1,0,3)]),(1,[(0,0,2),(2,1,3)])]
def n57_t : Tabs := (n57_C.map (mkCut true n57_Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_tp : TabsP true n57_R n57_T n57_t :=
  mkTabsP (cutsGood n57_Z_ok (by decide +kernel)) (by decide +kernel)
def n57_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x8000]
def n57_QM : List Nat := [1,2,4,8,0x400,0x1000,0x2000,0x4000]
def n57_C16 := toC16 n57_t.cuts
def n57_K16 := toC16 (n57_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_cfg : DagCfg true n57_R n57_T n57_E n57_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n57_PM n57_QM n57_C16 n57_K16 := mkDagCfg n57_B n57_tp (by decide +kernel)
def n57_d3_0 : List (List Nat) := [[w94,w126,w164,w170],[w42,w94,w126,w170],[w94,w111,w164,w170],[w42,w94,w111,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l3_0 : LevelN true n57_T 3 n57_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x9898]) n57_cfg (LevelN_nil true n57_T 2) rfl rfl (by decide +kernel)
def n57_d3 : List (List Nat) := n57_d3_0
theorem n57_l3 : LevelN true n57_T 3 n57_d3 := n57_l3_0
def n57_x3 := toC16 n57_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len3 : 4 = n57_d3.length := by decide +kernel
def n57_d4_0 : List (List Nat) := [[w94,w106,w126,w155,w170],[w34,w94,w126,w155,w170],[w94,w111,w126,w155,w170],[w94,w111,w155,w170],[w45,w94,w155,w170],[w94,w126,w151,w155,w170],[w35,w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l4_0 : LevelN true n57_T 4 n57_d4_0 :=
  levelStep_fast (nl := 4) (nx := n57_x3) (hintWords 16 16 [0xdc11760ba763254,0x1110000]) n57_cfg n57_l3 n57_len3 rfl (by decide +kernel)
def n57_d4 : List (List Nat) := n57_d4_0
theorem n57_l4 : LevelN true n57_T 4 n57_d4 := n57_l4_0
def n57_x4 := toC16 n57_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len4 : 7 = n57_d4.length := by decide +kernel
def n57_d5_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_l5_0 : LevelN true n57_T 5 n57_d5_0 :=
  levelStep_fast (nl := 7) (nx := n57_x4) (hintWords 32 12 [0x108421086200042,0x81ac02c0a18821,0x2010bdc0]) n57_cfg n57_l4 n57_len4 rfl (by decide +kernel)
def n57_d5 : List (List Nat) := n57_d5_0
theorem n57_l5 : LevelN true n57_T 5 n57_d5 := n57_l5_0
def n57_x5 := toC16 n57_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_len5 : 1 = n57_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n57_L : LowN true n57_R n57_T 6 :=
  lowSearch n57_B n57_l5 (by decide +kernel)

def n61_T : Nat := 0xaec0aec0aec0aec
def n61_R : List Nat := [0,1,2,3]
def n61_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_B : baseOK n61_T n61_R n61_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s0 : SliceProp true n61_R n61_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n61_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s1 : SliceProp true n61_R n61_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n61_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_s2 : SliceProp true n61_R n61_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n61_B n15_B n15_L (by decide +kernel)
def n61_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n61_Z_ok : ∀ s ∈ n61_Z, SliceProp true n61_R n61_T s := by
  simp only [n61_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n61_s0
  · exact n61_s1
  · exact n61_s2
def n61_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[])]
def n61_t : Tabs := (n61_C.map (mkCut true n61_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_tp : TabsP true n61_R n61_T n61_t :=
  mkTabsP (cutsGood n61_Z_ok (by decide +kernel)) (by decide +kernel)
def n61_PM : List Nat := [4,8,32,64,0x80,0x200,0x800]
def n61_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n61_C16 := toC16 n61_t.cuts
def n61_K16 := toC16 (n61_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_cfg : DagCfg true n61_R n61_T n61_E n61_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n61_PM n61_QM n61_C16 n61_K16 := mkDagCfg n61_B n61_tp (by decide +kernel)
def n61_d3_0 : List (List Nat) := [[w88,w126,w155,w170],[w94,w137,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l3_0 : LevelN true n61_T 3 n61_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n61_cfg (LevelN_nil true n61_T 2) rfl rfl (by decide +kernel)
def n61_d3 : List (List Nat) := n61_d3_0
theorem n61_l3 : LevelN true n61_T 3 n61_d3 := n61_l3_0
def n61_x3 := toC16 n61_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len3 : 2 = n61_d3.length := by decide +kernel
def n61_d4_0 : List (List Nat) := [[w94,w155,w170,w189],[w94,w126,w155,w170,w192],[w35,w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l4_0 : LevelN true n61_T 4 n61_d4_0 :=
  levelStep_fast (nl := 2) (nx := n61_x3) (hintWords 8 21 [0x98d8d2]) n61_cfg n61_l3 n61_len3 rfl (by decide +kernel)
def n61_d4 : List (List Nat) := n61_d4_0
theorem n61_l4 : LevelN true n61_T 4 n61_d4 := n61_l4_0
def n61_x4 := toC16 n61_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len4 : 3 = n61_d4.length := by decide +kernel
def n61_d5_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_l5_0 : LevelN true n61_T 5 n61_d5_0 :=
  levelStep_fast (nl := 3) (nx := n61_x4) (hintWords 8 21 [0x5904809241248249,0x1c6124]) n61_cfg n61_l4 n61_len4 rfl (by decide +kernel)
def n61_d5 : List (List Nat) := n61_d5_0
theorem n61_l5 : LevelN true n61_T 5 n61_d5 := n61_l5_0
def n61_x5 := toC16 n61_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_len5 : 1 = n61_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n61_L : LowN true n61_R n61_T 6 :=
  lowSearch n61_B n61_l5 (by decide +kernel)

def n63_T : Nat := 0xa8cca000a8cca0
def n63_R : List Nat := [0,1,2,3,4]
def n63_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0xaaaaaaaa,6,[1,2,4,3],false) :=
  mkSlice (w := 1) n63_B n61_B n61_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n63_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0xf0f0f0f,5,[1,0,3,4],false) :=
  mkSlice (w := 0) n63_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s3 : SliceProp true n63_R n63_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n63_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s4 : SliceProp true n63_R n63_T (0xffff,4,[1,0,2,3],false) :=
  mkSlice (w := 0) n63_B n38_B n38_L (by decide +kernel)
def n63_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,4,3],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[1,0,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xffff,4,[1,0,2,3],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
  · exact n63_s3
  · exact n63_s4
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(4,[]),(1,[]),(0,[]),(0,[(1,1,3)]),(0,[(1,2,3)]),(0,[(3,2,3)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[5,7,10,11,14,15,19,21,23],[0,1,2,3,4,6,8,9,12,13,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [32,0x80,0x400,0x800,0x4000,0x8000,0x80000,0x200000,0x800000]
def n63_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x1000,0x2000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 8 8 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d6_0 : List (List Nat) := [[w94,w126,w155,w170,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_0 : LevelN true n63_T 6 n63_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x5229249042406db,0x1440a426db4db609,0x17c88]) n63_cfg (LevelN_nil true n63_T 5) rfl rfl (by decide +kernel)
def n63_d6 : List (List Nat) := n63_d6_0
theorem n63_l6 : LevelN true n63_T 6 n63_d6 := n63_l6_0
def n63_x6 := toC16 n63_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len6 : 1 = n63_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 7 :=
  lowSearch n63_B n63_l6 (by decide +kernel)

def n90_T : Nat := 0x6a6a6a6a6a6a6a6a
def n90_R : List Nat := [0,1,2]
def n90_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_B : baseOK n90_T n90_R n90_E = true := by decide +kernel
def n90_Z : List SliceD := []
theorem n90_Z_ok : ∀ s ∈ n90_Z, SliceProp true n90_R n90_T s := by simp [n90_Z]
def n90_C : List (Nat × List (Nat × Nat × Nat)) := []
def n90_t : Tabs := (n90_C.map (mkCut true n90_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_tp : TabsP true n90_R n90_T n90_t :=
  mkTabsP (cutsGood n90_Z_ok (by decide +kernel)) (by decide +kernel)
def n90_PM : List Nat := [2,8,32,64]
def n90_QM : List Nat := [1,4,16,0x80]
def n90_C16 := toC16 n90_t.cuts
def n90_K16 := toC16 (n90_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_cfg : DagCfg true n90_R n90_T n90_E n90_t 0 0 15 4 4 16 0x1111 0xffff n90_PM n90_QM n90_C16 n90_K16 := mkDagCfg n90_B n90_tp (by decide +kernel)
def n90_d1_0 : List (List Nat) := [[w94,w106]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_l1_0 : LevelN true n90_T 1 n90_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n90_cfg (LevelN_nil true n90_T 0) rfl rfl (by decide +kernel)
def n90_d1 : List (List Nat) := n90_d1_0
theorem n90_l1 : LevelN true n90_T 1 n90_d1 := n90_l1_0
def n90_x1 := toC16 n90_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_len1 : 1 = n90_d1.length := by decide +kernel
def n90_d2_0 : List (List Nat) := [[w94,w106,w126],[w94,w106],[w34,w94,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_l2_0 : LevelN true n90_T 2 n90_d2_0 :=
  levelStep_fast (nl := 1) (nx := n90_x1) (hintWords 2 64 [0]) n90_cfg n90_l1 n90_len1 rfl (by decide +kernel)
def n90_d2 : List (List Nat) := n90_d2_0
theorem n90_l2 : LevelN true n90_T 2 n90_d2 := n90_l2_0
def n90_x2 := toC16 n90_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_len2 : 3 = n90_d2.length := by decide +kernel
def n90_d3_0 : List (List Nat) := [[w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_l3_0 : LevelN true n90_T 3 n90_d3_0 :=
  levelStep_fast (nl := 3) (nx := n90_x2) (hintWords 8 21 [0x5458]) n90_cfg n90_l2 n90_len2 rfl (by decide +kernel)
def n90_d3 : List (List Nat) := n90_d3_0
theorem n90_l3 : LevelN true n90_T 3 n90_d3 := n90_l3_0
def n90_x3 := toC16 n90_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_len3 : 1 = n90_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_L : LowN true n90_R n90_T 4 :=
  lowSearch n90_B n90_l3 (by decide +kernel)

def n91_T : Nat := 0x3eee3eee3eee3eee
def n91_R : List Nat := [0,1,2,3]
def n91_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_B : baseOK n91_T n91_R n91_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_s0 : SliceProp true n91_R n91_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n91_B n19_B n19_L (by decide +kernel)
def n91_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n91_Z_ok : ∀ s ∈ n91_Z, SliceProp true n91_R n91_T s := by
  simp only [n91_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n91_s0
def n91_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n91_t : Tabs := (n91_C.map (mkCut true n91_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_tp : TabsP true n91_R n91_T n91_t :=
  mkTabsP (cutsGood n91_Z_ok (by decide +kernel)) (by decide +kernel)
def n91_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n91_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n91_C16 := toC16 n91_t.cuts
def n91_K16 := toC16 (n91_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_cfg : DagCfg true n91_R n91_T n91_E n91_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n91_PM n91_QM n91_C16 n91_K16 := mkDagCfg n91_B n91_tp (by decide +kernel)
def n91_d4_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_l4_0 : LevelN true n91_T 4 n91_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [9]) n91_cfg (LevelN_nil true n91_T 3) rfl rfl (by decide +kernel)
def n91_d4 : List (List Nat) := n91_d4_0
theorem n91_l4 : LevelN true n91_T 4 n91_d4 := n91_l4_0
def n91_x4 := toC16 n91_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_len4 : 1 = n91_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91_L : LowN true n91_R n91_T 5 :=
  lowSearch n91_B n91_l4 (by decide +kernel)

def n94_T : Nat := 0x6aaa6aaa6aaa6aaa
def n94_R : List Nat := [0,1,2,3]
def n94_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_B : baseOK n94_T n94_R n94_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_s0 : SliceProp true n94_R n94_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n94_B n90_B n90_L (by decide +kernel)
def n94_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n94_Z_ok : ∀ s ∈ n94_Z, SliceProp true n94_R n94_T s := by
  simp only [n94_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n94_s0
def n94_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n94_t : Tabs := (n94_C.map (mkCut true n94_Z),[],[],[1,3,5,7,9,11,13,14],[0,2,4,6,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_tp : TabsP true n94_R n94_T n94_t :=
  mkTabsP (cutsGood n94_Z_ok (by decide +kernel)) (by decide +kernel)
def n94_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x2000,0x4000]
def n94_QM : List Nat := [1,4,16,64,0x100,0x400,0x1000,0x8000]
def n94_C16 := toC16 n94_t.cuts
def n94_K16 := toC16 (n94_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_cfg : DagCfg true n94_R n94_T n94_E n94_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n94_PM n94_QM n94_C16 n94_K16 := mkDagCfg n94_B n94_tp (by decide +kernel)
def n94_d4_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_l4_0 : LevelN true n94_T 4 n94_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x39500000]) n94_cfg (LevelN_nil true n94_T 3) rfl rfl (by decide +kernel)
def n94_d4 : List (List Nat) := n94_d4_0
theorem n94_l4 : LevelN true n94_T 4 n94_d4 := n94_l4_0
def n94_x4 := toC16 n94_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_len4 : 1 = n94_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n94_L : LowN true n94_R n94_T 5 :=
  lowSearch n94_B n94_l4 (by decide +kernel)

def n95_T : Nat := 0x6e6e6e6e6e6e6e6e
def n95_R : List Nat := [0,1,2]
def n95_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_B : baseOK n95_T n95_R n95_E = true := by decide +kernel
def n95_Z : List SliceD := []
theorem n95_Z_ok : ∀ s ∈ n95_Z, SliceProp true n95_R n95_T s := by simp [n95_Z]
def n95_C : List (Nat × List (Nat × Nat × Nat)) := []
def n95_t : Tabs := (n95_C.map (mkCut true n95_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_tp : TabsP true n95_R n95_T n95_t :=
  mkTabsP (cutsGood n95_Z_ok (by decide +kernel)) (by decide +kernel)
def n95_PM : List Nat := [2,4,8,32,64]
def n95_QM : List Nat := [1,16,0x80]
def n95_C16 := toC16 n95_t.cuts
def n95_K16 := toC16 (n95_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_cfg : DagCfg true n95_R n95_T n95_E n95_t 0 0 7 5 3 8 0x1249 0x7fff n95_PM n95_QM n95_C16 n95_K16 := mkDagCfg n95_B n95_tp (by decide +kernel)
def n95_d1_0 : List (List Nat) := [[w84,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_l1_0 : LevelN true n95_T 1 n95_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n95_cfg (LevelN_nil true n95_T 0) rfl rfl (by decide +kernel)
def n95_d1 : List (List Nat) := n95_d1_0
theorem n95_l1 : LevelN true n95_T 1 n95_d1 := n95_l1_0
def n95_x1 := toC16 n95_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_len1 : 1 = n95_d1.length := by decide +kernel
def n95_d2_0 : List (List Nat) := [[w81,w94,w126],[w33,w94,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_l2_0 : LevelN true n95_T 2 n95_d2_0 :=
  levelStep_fast (nl := 1) (nx := n95_x1) (hintWords 2 64 [1]) n95_cfg n95_l1 n95_len1 rfl (by decide +kernel)
def n95_d2 : List (List Nat) := n95_d2_0
theorem n95_l2 : LevelN true n95_T 2 n95_d2 := n95_l2_0
def n95_x2 := toC16 n95_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_len2 : 2 = n95_d2.length := by decide +kernel
def n95_d3_0 : List (List Nat) := [[w94,w126,w155]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_l3_0 : LevelN true n95_T 3 n95_d3_0 :=
  levelStep_fast (nl := 2) (nx := n95_x2) (hintWords 4 32 [0xe4]) n95_cfg n95_l2 n95_len2 rfl (by decide +kernel)
def n95_d3 : List (List Nat) := n95_d3_0
theorem n95_l3 : LevelN true n95_T 3 n95_d3 := n95_l3_0
def n95_x3 := toC16 n95_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_len3 : 1 = n95_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n95_L : LowN true n95_R n95_T 4 :=
  lowSearch n95_B n95_l3 (by decide +kernel)

def n96_T : Nat := 0x6eee6eee6eee6eee
def n96_R : List Nat := [0,1,2,3]
def n96_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_B : baseOK n96_T n96_R n96_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_s0 : SliceProp true n96_R n96_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n96_B n95_B n95_L (by decide +kernel)
def n96_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n96_Z_ok : ∀ s ∈ n96_Z, SliceProp true n96_R n96_T s := by
  simp only [n96_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n96_s0
def n96_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n96_t : Tabs := (n96_C.map (mkCut true n96_Z),[],[],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_tp : TabsP true n96_R n96_T n96_t :=
  mkTabsP (cutsGood n96_Z_ok (by decide +kernel)) (by decide +kernel)
def n96_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def n96_QM : List Nat := [1,16,0x100,0x1000,0x8000]
def n96_C16 := toC16 n96_t.cuts
def n96_K16 := toC16 (n96_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_cfg : DagCfg true n96_R n96_T n96_E n96_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n96_PM n96_QM n96_C16 n96_K16 := mkDagCfg n96_B n96_tp (by decide +kernel)
def n96_d4_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_l4_0 : LevelN true n96_T 4 n96_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x8c0440]) n96_cfg (LevelN_nil true n96_T 3) rfl rfl (by decide +kernel)
def n96_d4 : List (List Nat) := n96_d4_0
theorem n96_l4 : LevelN true n96_T 4 n96_d4 := n96_l4_0
def n96_x4 := toC16 n96_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_len4 : 1 = n96_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n96_L : LowN true n96_R n96_T 5 :=
  lowSearch n96_B n96_l4 (by decide +kernel)

def n97_T : Nat := 0x3cec3cec3cec3cec
def n97_R : List Nat := [0,1,2,3]
def n97_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_B : baseOK n97_T n97_R n97_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s0 : SliceProp true n97_R n97_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n97_B n90_B n90_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s1 : SliceProp true n97_R n97_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n97_B n95_B n95_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_s2 : SliceProp true n97_R n97_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n97_B n19_B n19_L (by decide +kernel)
def n97_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n97_Z_ok : ∀ s ∈ n97_Z, SliceProp true n97_R n97_T s := by
  simp only [n97_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n97_s0
  · exact n97_s1
  · exact n97_s2
def n97_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2)])]
def n97_t : Tabs := (n97_C.map (mkCut true n97_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_tp : TabsP true n97_R n97_T n97_t :=
  mkTabsP (cutsGood n97_Z_ok (by decide +kernel)) (by decide +kernel)
def n97_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n97_QM : List Nat := [1,2,16,0x100,0x200,0x4000,0x8000]
def n97_C16 := toC16 n97_t.cuts
def n97_K16 := toC16 (n97_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_cfg : DagCfg true n97_R n97_T n97_E n97_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n97_PM n97_QM n97_C16 n97_K16 := mkDagCfg n97_B n97_tp (by decide +kernel)
def n97_d3_0 : List (List Nat) := [[w94,w126,w152,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_l3_0 : LevelN true n97_T 3 n97_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n97_cfg (LevelN_nil true n97_T 2) rfl rfl (by decide +kernel)
def n97_d3 : List (List Nat) := n97_d3_0
theorem n97_l3 : LevelN true n97_T 3 n97_d3 := n97_l3_0
def n97_x3 := toC16 n97_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_len3 : 1 = n97_d3.length := by decide +kernel
def n97_d4_0 : List (List Nat) := [[w94,w111,w126,w155,w170],[w94,w126,w155,w170,w189],[w22,w94,w126,w155,w170],[w45,w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_l4_0 : LevelN true n97_T 4 n97_d4_0 :=
  levelStep_fast (nl := 1) (nx := n97_x3) (hintWords 8 21 [0x22e4410c8]) n97_cfg n97_l3 n97_len3 rfl (by decide +kernel)
def n97_d4 : List (List Nat) := n97_d4_0
theorem n97_l4 : LevelN true n97_T 4 n97_d4 := n97_l4_0
def n97_x4 := toC16 n97_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_len4 : 4 = n97_d4.length := by decide +kernel
def n97_d5_0 : List (List Nat) := [[w94,w126,w155,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_l5_0 : LevelN true n97_T 5 n97_d5_0 :=
  levelStep_fast (nl := 4) (nx := n97_x4) (hintWords 16 16 [0x20010000,0x2222229876222201]) n97_cfg n97_l4 n97_len4 rfl (by decide +kernel)
def n97_d5 : List (List Nat) := n97_d5_0
theorem n97_l5 : LevelN true n97_T 5 n97_d5 := n97_l5_0
def n97_x5 := toC16 n97_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_len5 : 1 = n97_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n97_L : LowN true n97_R n97_T 6 :=
  lowSearch n97_B n97_l5 (by decide +kernel)

def n98_T : Nat := 0x3cececec3cececec
def n98_R : List Nat := [0,1,2,3,4]
def n98_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,20,28),(4,12,28)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_B : baseOK n98_T n98_R n98_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s0 : SliceProp true n98_R n98_T (0x55555555,5,[1,2,3,4],false) :=
  mkSlice (w := 0) n98_B n94_B n94_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s1 : SliceProp true n98_R n98_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n98_B n96_B n96_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s2 : SliceProp true n98_R n98_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n98_B n91_B n91_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_s3 : SliceProp true n98_R n98_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n98_B n97_B n97_L (by decide +kernel)
def n98_Z : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff00,6,[0,1,2,4],false)]
theorem n98_Z_ok : ∀ s ∈ n98_Z, SliceProp true n98_R n98_T s := by
  simp only [n98_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n98_s0
  · exact n98_s1
  · exact n98_s2
  · exact n98_s3
def n98_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(3,[(0,1,3)]),(3,[(1,1,3)]),(3,[(2,1,3)]),(3,[(3,1,3)])]
def n98_t : Tabs := (n98_C.map (mkCut true n98_Z),[],[],[2,3,5,6,7,10,11,13,14,15,18,19,21,22,23,26,27,28,29],[0,1,4,8,9,12,16,17,20,24,25,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_tp : TabsP true n98_R n98_T n98_t :=
  mkTabsP (cutsGood n98_Z_ok (by decide +kernel)) (by decide +kernel)
def n98_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x400000,0x800000,0x4000000,0x8000000,0x10000000,0x20000000]
def n98_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x10000,0x20000,0x100000,0x1000000,0x2000000,0x40000000,0x80000000]
def n98_C16 := toC16 n98_t.cuts
def n98_K16 := toC16 (n98_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_cfg : DagCfg true n98_R n98_T n98_E n98_t 8 8 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n98_PM n98_QM n98_C16 n98_K16 := mkDagCfg n98_B n98_tp (by decide +kernel)
def n98_d6_0 : List (List Nat) := [[w94,w126,w155,w170,w198]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_l6_0 : LevelN true n98_T 6 n98_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x2000000000401000,0x24924925f58db692,0xdb6db6d2]) n98_cfg (LevelN_nil true n98_T 5) rfl rfl (by decide +kernel)
def n98_d6 : List (List Nat) := n98_d6_0
theorem n98_l6 : LevelN true n98_T 6 n98_d6 := n98_l6_0
def n98_x6 := toC16 n98_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_len6 : 1 = n98_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n98_L : LowN true n98_R n98_T 7 :=
  lowSearch n98_B n98_l6 (by decide +kernel)

def n119_T : Nat := 0x4c4cffec3b280808
def n119_R : List Nat := [0,1,2,3,4,5]
def n119_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,3,7),(3,16,24),(4,5,21),(5,2,34)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_B : baseOK n119_T n119_R n119_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s0 : SliceProp true n119_R n119_T (0x505050505050505,6,[5,1,3,4],false) :=
  mkSlice (w := 0) n119_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s1 : SliceProp true n119_R n119_T (0x3333333333333333,6,[3,0,2,4,5],false) :=
  mkSlice (w := 0) n119_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s2 : SliceProp true n119_R n119_T (0xf0f0f0f0f0f0f0f,8,[1,0,3,5,4],false) :=
  mkSlice (w := 0) n119_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s3 : SliceProp true n119_R n119_T (0xffffffff,7,[4,0,3,1,2],false) :=
  mkSlice (w := 0) n119_B n63_B n63_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s4 : SliceProp true n119_R n119_T (0x101010101010101,4,[3,4,5],false) :=
  mkSlice (w := 0) n119_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s5 : SliceProp true n119_R n119_T (0x2222222222222222,5,[2,3,4,5],false) :=
  mkSlice (w := 1) n119_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s6 : SliceProp true n119_R n119_T (0xa0a0a0a0a0a0a0a,5,[1,3,4,5],false) :=
  mkSlice (w := 1) n119_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s7 : SliceProp true n119_R n119_T (0x5050505050505050,6,[5,1,3,4],false) :=
  mkSlice (w := 4) n119_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s8 : SliceProp true n119_R n119_T (0xa000a000a000a0,4,[5,1,4],false) :=
  mkSlice (w := 5) n119_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s9 : SliceProp true n119_R n119_T (0xaa00aa00aa00aa,7,[1,5,2,4],false) :=
  mkSlice (w := 1) n119_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s10 : SliceProp true n119_R n119_T (0x500050005000500,4,[5,1,4],false) :=
  mkSlice (w := 8) n119_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s11 : SliceProp true n119_R n119_T (0xaa00aa00aa00aa00,6,[5,1,4,2],false) :=
  mkSlice (w := 9) n119_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s12 : SliceProp true n119_R n119_T (0xaaaa0000aaaa,4,[5,1,3,2],false) :=
  mkSlice (w := 1) n119_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s13 : SliceProp true n119_R n119_T (0x505000005050000,4,[1,5,3],false) :=
  mkSlice (w := 16) n119_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s14 : SliceProp true n119_R n119_T (0xaaaa0000aaaa0000,5,[3,1,5,2],false) :=
  mkSlice (w := 17) n119_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s15 : SliceProp true n119_R n119_T (0xaaaaaaaa,5,[4,3,1,2],false) :=
  mkSlice (w := 1) n119_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s16 : SliceProp true n119_R n119_T (0xaaaaaaaa00000000,4,[1,3,2,4],false) :=
  mkSlice (w := 33) n119_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s17 : SliceProp true n119_R n119_T (0x3030303030303030,5,[0,3,4,5],false) :=
  mkSlice (w := 4) n119_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s18 : SliceProp true n119_R n119_T (0x33003300330033,5,[0,2,4,5],false) :=
  mkSlice (w := 0) n119_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s19 : SliceProp true n119_R n119_T (0xcc00cc00cc00cc00,4,[5,0,4,2],false) :=
  mkSlice (w := 10) n119_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s20 : SliceProp true n119_R n119_T (0xcc000000cc0000,3,[5,0,2],false) :=
  mkSlice (w := 18) n119_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s21 : SliceProp true n119_R n119_T (0xcccccccc33333333,7,[3,1,4,0,2],false) :=
  mkEqSlice (src := 1) (dst := 5) n119_B n98_B n98_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s22 : SliceProp true n119_R n119_T (0xf000f000f000f00,6,[1,0,5,4],false) :=
  mkSlice (w := 8) n119_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s23 : SliceProp true n119_R n119_T (0xf000f000f000f000,6,[5,1,0,4],false) :=
  mkSlice (w := 12) n119_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s24 : SliceProp true n119_R n119_T (0xf0f00000f0f,4,[1,5,3,0],false) :=
  mkSlice (w := 0) n119_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s25 : SliceProp true n119_R n119_T (0xf0f00000f0f0000,5,[1,0,3,5],false) :=
  mkSlice (w := 16) n119_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s26 : SliceProp true n119_R n119_T (0xf0f00000f0f00000,6,[3,1,5,0],false) :=
  mkSlice (w := 20) n119_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s27 : SliceProp true n119_R n119_T (0xf0f0f0f,4,[0,3,4,1],false) :=
  mkSlice (w := 0) n119_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s28 : SliceProp true n119_R n119_T (0xf0f0f0f000000000,4,[1,3,0,4],false) :=
  mkSlice (w := 36) n119_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s29 : SliceProp true n119_R n119_T (0xff000000ff,5,[5,1,0,2],false) :=
  mkSlice (w := 0) n119_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s30 : SliceProp true n119_R n119_T (0xff000000ff000000,6,[2,0,5,1],true) :=
  mkSlice (w := 24) n119_B n57_B n57_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s31 : SliceProp true n119_R n119_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n119_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s32 : SliceProp true n119_R n119_T (0xff00ff00,4,[4,0,1,2],false) :=
  mkSlice (w := 8) n119_B n54_B n54_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s33 : SliceProp true n119_R n119_T (0xff00ff00000000,4,[1,0,2,4],false) :=
  mkSlice (w := 32) n119_B n51_B n51_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_s34 : SliceProp true n119_R n119_T (0xffff0000,6,[0,3,2,1],false) :=
  mkSlice (w := 16) n119_B n61_B n61_L (by decide +kernel)
def n119_Z : List SliceD := [(0x505050505050505,6,[5,1,3,4],false),(0x3333333333333333,6,[3,0,2,4,5],false),(0xf0f0f0f0f0f0f0f,8,[1,0,3,5,4],false),(0xffffffff,7,[4,0,3,1,2],false),(0x101010101010101,4,[3,4,5],false),(0x2222222222222222,5,[2,3,4,5],false),(0xa0a0a0a0a0a0a0a,5,[1,3,4,5],false),(0x5050505050505050,6,[5,1,3,4],false),(0xa000a000a000a0,4,[5,1,4],false),(0xaa00aa00aa00aa,7,[1,5,2,4],false),(0x500050005000500,4,[5,1,4],false),(0xaa00aa00aa00aa00,6,[5,1,4,2],false),(0xaaaa0000aaaa,4,[5,1,3,2],false),(0x505000005050000,4,[1,5,3],false),(0xaaaa0000aaaa0000,5,[3,1,5,2],false),(0xaaaaaaaa,5,[4,3,1,2],false),(0xaaaaaaaa00000000,4,[1,3,2,4],false),(0x3030303030303030,5,[0,3,4,5],false),(0x33003300330033,5,[0,2,4,5],false),(0xcc00cc00cc00cc00,4,[5,0,4,2],false),(0xcc000000cc0000,3,[5,0,2],false),(0xcccccccc33333333,7,[3,1,4,0,2],false),(0xf000f000f000f00,6,[1,0,5,4],false),(0xf000f000f000f000,6,[5,1,0,4],false),(0xf0f00000f0f,4,[1,5,3,0],false),(0xf0f00000f0f0000,5,[1,0,3,5],false),(0xf0f00000f0f00000,6,[3,1,5,0],false),(0xf0f0f0f,4,[0,3,4,1],false),(0xf0f0f0f000000000,4,[1,3,0,4],false),(0xff000000ff,5,[5,1,0,2],false),(0xff000000ff000000,6,[2,0,5,1],true),(0xff00ff,5,[0,4,1,2],false),(0xff00ff00,4,[4,0,1,2],false),(0xff00ff00000000,4,[1,0,2,4],false),(0xffff0000,6,[0,3,2,1],false)]
theorem n119_Z_ok : ∀ s ∈ n119_Z, SliceProp true n119_R n119_T s := by
  simp only [n119_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n119_s0
  · exact n119_s1
  · exact n119_s2
  · exact n119_s3
  · exact n119_s4
  · exact n119_s5
  · exact n119_s6
  · exact n119_s7
  · exact n119_s8
  · exact n119_s9
  · exact n119_s10
  · exact n119_s11
  · exact n119_s12
  · exact n119_s13
  · exact n119_s14
  · exact n119_s15
  · exact n119_s16
  · exact n119_s17
  · exact n119_s18
  · exact n119_s19
  · exact n119_s20
  · exact n119_s21
  · exact n119_s22
  · exact n119_s23
  · exact n119_s24
  · exact n119_s25
  · exact n119_s26
  · exact n119_s27
  · exact n119_s28
  · exact n119_s29
  · exact n119_s30
  · exact n119_s31
  · exact n119_s32
  · exact n119_s33
  · exact n119_s34
def n119_C : List (Nat × List (Nat × Nat × Nat)) := [(24,[]),(6,[]),(32,[]),(33,[]),(20,[]),(27,[]),(30,[]),(31,[]),(13,[]),(11,[]),(14,[]),(25,[]),(15,[]),(8,[]),(9,[]),(3,[]),(22,[]),(26,[]),(3,[(1,2,3)]),(1,[]),(17,[]),(11,[(1,0,1)]),(13,[(1,0,2)]),(6,[(1,0,1)]),(30,[(3,2,3)]),(12,[]),(5,[]),(34,[]),(3,[(0,0,3)]),(3,[(2,0,3)]),(9,[(3,0,3)]),(19,[]),(4,[]),(29,[]),(22,[(3,0,3)]),(16,[]),(22,[(1,0,2)]),(9,[(1,0,1)]),(28,[]),(31,[(2,1,2)]),(0,[]),(30,[(1,2,3)]),(14,[(1,0,1)]),(15,[(1,1,2)]),(30,[(2,2,3)]),(18,[]),(30,[(0,1,3)]),(13,[(3,0,2)]),(34,[(0,0,3)]),(1,[(0,1,2)]),(33,[(0,1,2)]),(22,[(0,0,1),(1,2,4)]),(18,[(0,0,1)]),(22,[(0,0,1)]),(30,[(0,1,3),(0,0,1)]),(30,[(0,0,1),(0,1,3)]),(15,[(2,1,2)]),(9,[(3,1,3)]),(25,[(0,0,1)]),(34,[(0,0,2),(3,0,3)]),(34,[(0,0,3),(0,0,2)]),(15,[(1,0,2)]),(31,[(0,0,2),(0,0,3)]),(9,[(3,0,1)]),(9,[(0,1,3),(1,0,4)]),(25,[(0,0,1),(1,3,4)]),(9,[(0,1,3)]),(34,[(1,1,3)]),(34,[(3,0,3)]),(31,[(0,0,2)]),(14,[(1,1,2)]),(30,[(2,1,3)]),(11,[(3,0,1)]),(10,[]),(2,[]),(11,[(0,0,1)]),(22,[(2,1,2)]),(30,[(2,1,2),(0,0,1)]),(34,[(0,0,2),(1,1,3)]),(15,[(2,0,2)]),(25,[(2,1,3)]),(34,[(0,0,2)]),(30,[(0,0,1)]),(11,[(3,1,2)]),(25,[(1,0,2)]),(31,[(0,0,3)]),(11,[(3,0,1),(2,2,4)]),(30,[(3,0,1)]),(11,[(2,0,1)]),(22,[(3,0,2)]),(22,[(0,2,3)]),(22,[(3,2,3)]),(11,[(3,0,2)]),(34,[(0,0,2),(2,1,3)]),(9,[(1,0,3)]),(29,[(0,2,3)]),(2,[(3,0,4),(1,3,5)]),(9,[(3,0,3),(1,1,4)]),(2,[(3,0,4)]),(9,[(2,1,3),(3,0,3)]),(2,[(1,0,3)]),(22,[(2,0,2)]),(2,[(3,0,3)]),(2,[(0,3,4)]),(26,[(1,1,2)]),(2,[(0,3,4),(1,0,5)]),(9,[(1,1,3)]),(9,[(1,1,3),(3,0,4)]),(2,[(3,3,4)]),(9,[(2,1,3),(1,0,4)]),(9,[(2,1,3)]),(2,[(2,0,1)]),(2,[(2,0,1),(1,3,5)]),(11,[(0,1,3)]),(23,[]),(2,[(1,1,3)]),(11,[(3,0,3)]),(9,[(3,1,2)]),(6,[(1,0,3)]),(2,[(1,1,3),(1,0,3)]),(6,[(3,0,3)]),(2,[(3,0,3),(1,1,3)]),(26,[(3,1,2)]),(31,[(2,0,3)]),(11,[(3,1,3)]),(1,[(2,1,2)]),(11,[(0,0,3)]),(9,[(0,1,2)]),(26,[(1,0,1)]),(18,[(2,0,1)]),(34,[(2,0,2),(1,1,3)]),(32,[(2,1,3)]),(26,[(2,0,1)]),(29,[(2,2,3)]),(34,[(2,0,2)]),(6,[(3,0,2)]),(23,[(1,0,1)]),(30,[(3,1,3)]),(30,[(1,1,2)]),(30,[(0,1,2)]),(30,[(2,1,2)]),(7,[]),(8,[(1,0,1)]),(3,[(1,3,4),(0,1,5)]),(3,[(1,3,4)]),(3,[(2,3,4)]),(14,[(2,0,1)]),(25,[(3,0,2)]),(3,[(2,3,4),(2,0,5)]),(30,[(3,0,3)]),(6,[(3,0,1)]),(11,[(0,1,2)]),(11,[(0,1,2),(1,0,4)]),(34,[(2,1,3)]),(3,[(1,2,3),(2,0,3)]),(3,[(2,0,3),(1,2,3)]),(22,[(3,0,3),(1,0,2)]),(30,[(0,2,3)]),(26,[(1,0,1),(3,2,4)]),(2,[(3,0,2)]),(31,[(1,1,2)]),(26,[(2,0,1),(1,2,4)]),(26,[(1,0,1),(1,2,4)]),(2,[(3,0,2),(0,3,4)]),(2,[(3,3,4),(3,0,2)]),(3,[(1,0,3)]),(26,[(2,1,2)]),(21,[]),(6,[(0,1,2)]),(31,[(0,1,3)]),(7,[(1,0,1)]),(3,[(2,0,4)]),(3,[(2,0,2)]),(9,[(0,2,3)]),(9,[(2,2,3)]),(30,[(0,0,3)]),(30,[(2,0,2)]),(3,[(2,0,2),(1,3,5)])]
def n119_t : Tabs := (n119_C.map (mkCut true n119_Z),[],[[]],[3,11,19,21,24,25,27,28,29,34,35,37,38,39,40,41,42,43,44,45,46,47,50,51,54,58,59,62],[0,1,2,4,5,6,7,8,9,10,12,13,14,15,16,17,18,20,22,23,26,30,31,32,33,36,48,49,52,53,55,56,57,60,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_tp : TabsP true n119_R n119_T n119_t :=
  mkTabsP (cutsGood n119_Z_ok (by decide +kernel)) (by decide +kernel)
def n119_PM : List Nat := [8,0x800,0x80000,0x200000,0x1000000,0x2000000,0x8000000,0x10000000,0x20000000,0x400000000,0x800000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x400000000000000,0x800000000000000,0x4000000000000000]
def n119_QM : List Nat := [1,2,4,16,32,64,0x80,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x100000,0x400000,0x800000,0x4000000,0x40000000,0x80000000,0x100000000,0x200000000,0x1000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x1000000000000000,0x2000000000000000,0x8000000000000000]
def n119_C16 := toC16 n119_t.cuts
def n119_K16 := toC16 (n119_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_cfg : DagCfg true n119_R n119_T n119_E n119_t 178 178 68719476735 28 36 68719476736 0x1000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001000000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n119_PM n119_QM n119_C16 n119_K16 := mkDagCfg n119_B n119_tp (by decide +kernel)
def n119_d5_0 : List (List Nat) := [[w51,w81,w189,w198,w212,w221],[w51,w78,w81,w189,w193,w212],[w81,w126,w189,w198,w202,w212],[w78,w81,w126,w170,w193,w219],[w81,w126,w198,w202,w210,w212],[w81,w94,w126,w189,w193,w219],[w33,w94,w126,w189,w193,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l5_0 : LevelN true n119_T 5 n119_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0xe16]) n119_cfg (LevelN_nil true n119_T 4) rfl rfl (by decide +kernel)
def n119_d5 : List (List Nat) := n119_d5_0
theorem n119_l5 : LevelN true n119_T 5 n119_d5 := n119_l5_0
def n119_x5 := toC16 n119_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_len5 : 7 = n119_d5.length := by decide +kernel
def n119_d6_0 : List (List Nat) := [[w81,w126,w189,w198,w212,w221],[w51,w81,w126,w170,w198,w212,w221],[w81,w126,w170,w196,w198,w212,w221],[w51,w94,w155,w189,w198,w212,w221],[w51,w78,w81,w189,w198,w212],[w78,w81,w126,w189,w193,w198,w212],[w10,w78,w81,w126,w189,w198,w212],[w78,w81,w126,w170,w198,w212,w219],[w2,w78,w81,w126,w170,w198,w212],[w51,w78,w81,w126,w170,w193,w212],[w78,w81,w126,w170,w197,w198,w212],[w81,w126,w170,w198,w202,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l6_0 : LevelN true n119_T 6 n119_d6_0 :=
  levelStep_fast (nl := 7) (nx := n119_x5) (hintWords 256 8 [0xd0d161634153133,0x17093131b2313232,0x161616160d151515,0x150819b20c320c32,0x2a2a16b2320c3232,0x16161631160d1616,0x161616b216163716,0xb43816b316361616,0x323232393436b316,0x313d3b31b5360d3a,0x808080d36b308b5,0xb6010140b4080808,0x32320c4140]) n119_cfg n119_l5 n119_len5 rfl (by decide +kernel)
def n119_d6_1 : List (List Nat) := [[w78,w81,w126,w170,w198,w204,w212],[w51,w78,w94,w155,w189,w193,w212],[w94,w126,w155,w189,w198,w202,w212],[w78,w94,w126,w155,w170,w193,w219],[w94,w126,w155,w198,w202,w210,w212],[w39,w51,w94,w155,w189,w193,w212],[w39,w94,w126,w155,w170,w193,w219],[w51,w52,w81,w126,w170,w198,w212],[w81,w94,w126,w189,w198,w212,w219],[w2,w81,w94,w126,w189,w198,w212],[w51,w81,w94,w189,w198,w212,w228],[w51,w81,w94,w126,w189,w193,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l6_1 : LevelN true n119_T 6 n119_d6_1 :=
  levelStep_fast (nl := 7) (nx := n119_x5) (hintWords 256 8 [0x3802b416b30d360c,0x16173203b6b50318,0x162b161756b75455,0x3420b3b756]) n119_cfg n119_l5 n119_len5 rfl (by decide +kernel)
def n119_d6_2 : List (List Nat) := [[w81,w94,w126,w189,w197,w198,w212],[w81,w94,w126,w189,w198,w204,w212],[w16,w81,w94,w126,w198,w212],[w79,w81,w126,w170,w198,w212,w219],[w81,w94,w126,w170,w193,w219],[w51,w65,w81,w94,w126,w170,w212],[w81,w92,w126,w170,w197,w198,w212],[w81,w90,w126,w170,w198,w204,w212],[w81,w94,w126,w198,w204,w211,w212],[w33,w94,w126,w189,w198,w212,w219],[w2,w33,w94,w126,w189,w198,w212],[w33,w51,w94,w189,w198,w212,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l6_2 : LevelN true n119_T 6 n119_d6_2 :=
  levelStep_fast (nl := 7) (nx := n119_x5) (hintWords 256 8 [0xd0d552b1716342b,0x2b342b5a552b2b34,0x5f32323234522b2b,0x2300000036,0xb73232000023b500,0x82300232300005f,0x552b494049012515,0x2b56b82a7b171655]) n119_cfg n119_l5 n119_len5 rfl (by decide +kernel)
def n119_d6_3 : List (List Nat) := [[w33,w51,w94,w126,w189,w193,w212],[w33,w94,w126,w189,w197,w198,w212],[w33,w94,w126,w189,w198,w204,w212],[w16,w33,w94,w126,w198,w212],[w33,w94,w126,w170,w193,w219],[w33,w94,w126,w198,w204,w211,w212],[w94,w126,w155,w189,w193,w219],[w94,w126,w155,w189,w194,w212,w219],[w94,w106,w126,w155,w198,w201,w212],[w41,w94,w126,w155,w198,w201,w212],[w30,w94,w126,w155,w193,w219],[w30,w94,w126,w155,w194,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l6_3 : LevelN true n119_T 6 n119_d6_3 :=
  levelStep_fast (nl := 7) (nx := n119_x5) (hintWords 256 8 [0x837b2b812b81b856,0x81572b5a7b2b83,0x234f4f85b8232300,0x3b8b77b7b234f23,0x27040418279b1803,0x180307a221181818,0x329232303031803,0x23231803]) n119_cfg n119_l5 n119_len5 rfl (by decide +kernel)
def n119_d6_4 : List (List Nat) := [[w19,w94,w126,w155,w170,w219],[w11,w94,w126,w154,w155,w198,w212],[w80,w126,w134,w155,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l6_4 : LevelN true n119_T 6 n119_d6_4 :=
  levelStep_fast (nl := 7) (nx := n119_x5) (hintWords 256 8 [0x2303232300000403,0x92a2030303040304,0x30303042f2f03]) n119_cfg n119_l5 n119_len5 rfl (by decide +kernel)
def n119_d6 : List (List Nat) := ((n119_d6_0 ++ n119_d6_1) ++ (n119_d6_2 ++ (n119_d6_3 ++ n119_d6_4)))
theorem n119_l6 : LevelN true n119_T 6 n119_d6 := (LevelN_append (LevelN_append n119_l6_0 n119_l6_1) (LevelN_append n119_l6_2 (LevelN_append n119_l6_3 n119_l6_4)))
def n119_x6 := toC16 n119_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_len6 : 51 = n119_d6.length := by decide +kernel
def n119_d7_0 : List (List Nat) := [[w94,w126,w155,w189,w198,w212,w228],[w94,w126,w155,w170,w194,w212],[w94,w126,w155,w182,w198,w212,w228],[w56,w94,w126,w155,w182,w198,w212],[w77,w94,w126,w155,w189,w198,w212],[w77,w94,w126,w155,w170,w198,w212,w228],[w81,w126,w170,w198,w212,w221],[w94,w126,w155,w189,w198,w212,w221],[w51,w94,w126,w155,w170,w198,w212,w221],[w94,w126,w155,w170,w196,w198,w212,w221],[w78,w81,w126,w189,w198,w212],[w51,w78,w81,w126,w170,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_0 : LevelN true n119_T 7 n119_d7_0 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0x303170404161515,0x202020402040404,0x20404040d040417,0x418040404040204,0x26231a0023132313,0x230003182303001a,0x2600270303270019,0x1303181318030026,0x27030327001d1800,0x3002600,0x3180027000300,0x2700030003030303,0x304171f17081515,0x1f170202021f021f,0x1f29021f021f0d17,0x2b0217021f182a1f,0x20217020d021f02,0x2022c022a020202,0x202020402022b2b,0x41716170404021f,0x20d171616171604,0x221160216161602,0x16132e2f16161616,0x3001621162e1616,0x82820080a000c00,0x2532082815322831,0x3232080c08080808,0xd28320d32080c08,0x831253215b21532,0xc313232310cb308,0x8320c0132320931,0x3232323232321532,0x80c3208320c3232,0x15080832083232b4,0x171616161515b214,0x1313b51303030204,0xd17161602170409,0x20d021515150d17,0x1616042104211616,0xb5b30c0003000c03,0x30315b404000819,0x351616000303040c,0x3109090909163116,0x3116161616160e09,0x16353116313116b2,0x3409160936163131,0x3516351616161616,0x3116163131093109,0x16163631313131b6,0xb816b73609360936,0x10808010a0a0a16,0x8310d36360d3a3a,0x191908080cbab90c,0x80808b308080808,0x36b6363108080808,0xbb3c313a083a3131,8]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_1 : List (List Nat) := [[w78,w81,w126,w170,w198,w212,w228],[w56,w78,w81,w126,w170,w198,w212],[w78,w81,w126,w170,w193,w198,w212],[w10,w78,w81,w126,w170,w198,w212],[w51,w78,w94,w155,w189,w198,w212],[w78,w94,w126,w155,w189,w193,w198,w212],[w10,w78,w94,w126,w155,w189,w198,w212],[w78,w94,w126,w155,w170,w198,w212,w219],[w2,w78,w94,w126,w155,w170,w198,w212],[w51,w78,w94,w126,w155,w170,w193,w212],[w78,w94,w126,w155,w170,w197,w198,w212],[w94,w126,w155,w170,w198,w202,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_1 : LevelN true n119_T 7 n119_d7_1 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0x3232313123232620,0x1342031200c0c0c,0x310c3131310d010d,0xbc360d360d0c0c0c,0x25310c31313aba3a,0x360c310c010c0d01,0xc0c3c0c3a0c0d0c,0xc0c31310c0c3120,0x3e31313e34203120,0x80c310c0c3c313f,0xc080c08080c0c08,0xc08080c080c08bd,0x10801080808080c,0x80c31be0c42b70c,0x340c0d090c360cbb,0xc0c3a0c0c080c0c,0x80801080808080c,0x36360d31ba3c3101,0x2326083a3a0c0c0d,0x808083232080823,0x2a0c3a3a0c39b808,0x41613160d17172a,0x1604162e16161604,0x1616b6161616b504,0x162e161616160404,0x60216c0023816bf,0x162d2ebf1609b721,0x30318b839162143,0x108b90a0303051d,0x31f4413c12e0d0a,0x8002706c1133dba,0x404000429bf08bb,0xd2e0404bc000400,0x4010c0c0cbd080c,0x1040140c000,0x306c20203260026,0x4604000400020740,0x50303050c]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_2 : List (List Nat) := [[w78,w94,w126,w155,w170,w198,w204,w212],[w39,w51,w94,w155,w189,w198,w212],[w39,w94,w126,w155,w189,w193,w198,w212],[w10,w39,w94,w126,w155,w189,w198,w212],[w39,w94,w126,w155,w170,w198,w212,w219],[w39,w51,w94,w126,w155,w170,w193,w212],[w81,w122,w126,w170,w198,w212],[w3,w81,w126,w189,w198,w212],[w3,w51,w81,w126,w170,w198,w212],[w3,w81,w126,w170,w198,w212,w228],[w51,w81,w94,w126,w189,w198,w212],[w81,w94,w126,w189,w198,w212,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_2 : LevelN true n119_T 7 n119_d7_2 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0xd2e0404be0c041f,0x1616040404060404,0x1a04040404040404,0x404040404170404,0x1604160404161604,0x41a0204c3040404,0x41a1a042d04c302,0xc41f04040c030304,0xc0cc3c413001a13,0x310831080c0c0c0d,0x808343408204b08,0xc0c0c0c0c0c0808,0xc0c0c0c0c0c0c08,0x10c0c0c0c0c0c0c,0x3131314b314b310c,0xc0c0c0c0c310808,0xc0c0c4b0808340c,0x4c2b160c0c0c0c0c,0x2b162b31162b1416,0x16092b162b091631,0x4c1609092b2b162b,0x4c0916094d161a16,0x164c4c2b16161616,0x16161a0920094c2b,0x16164d2b1a202b20,0x2b2b09094d092b4d,0x320cc50c322b4e16,0x4f310808080c0808,0x500508080519194f,0x5081a324d4d3250,0x808080808053232,0x8501a2020080808,0x323232320c4f4f50,0x3208323232320c0c,0x322020200c323232,0x32200d0532050c32,0x323205050532050c,0x3232503232513232,0x9175316170d0d17,0x540d545420162017,0x2bc7c62b52315252,0x522222521a225714,0x5352525316b63116,0x525431521a205352,0x1452c952521ac854,0x170d1724151a2415,0x162015151515310d,0x1a09151716172020,0x2b2b312b31c81a15,0xca2b0d521515152b,0x314854c754]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_3 : List (List Nat) := [[w56,w81,w94,w126,w189,w198,w212],[w81,w94,w126,w189,w193,w198,w212],[w10,w81,w94,w126,w189,w198,w212],[w81,w94,w126,w170,w198,w212,w227],[w51,w79,w81,w126,w170,w198,w212],[w51,w81,w94,w126,w170,w198,w212,w219],[w81,w94,w126,w170,w198,w212,w219],[w2,w81,w94,w126,w170,w198,w212],[w51,w81,w94,w126,w170,w198,w212,w228],[w51,w81,w94,w126,w170,w193,w212],[w18,w51,w81,w94,w126,w170,w212],[w81,w92,w126,w170,w198,w212,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_3 : LevelN true n119_T 7 n119_d7_3 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0x9172b2b172b0d17,0x522b152b202b2b17,0x2b2b4e2b542b582b,0x2b582b3159582b14,0x2b312b2b55552b2b,0xd175a522b5a582b,0x172b2b522bb72b17,0x2b2b17202b2b092b,0xc9522b31cb2b5555,0x2bcc2b52522b522b,0x2b2b2b542b2b522b,0x16171716170d0d17,0x5252525231c74e31,0x5b52575b54542b2b,0x525d4e5c52525cb8,0x1a2023262b54542b,0xd00230020232020,0x2323321a32232331,0xb23311a1a012301,0x52552355052323,0x500230000,0x3a00000000000119,0xcd0000005f003600,0x1900190800003c00,0x819,0x800000800002020,0x5f0819050000cd23,0x606023264f000052,0x23b90d0023006160,0x3223013201233232,0x2305512361c60108,0x5255230d23550b23,0x2300ce23005223,0x230500231a23,0x101000000000000,0x5200510008230000,0x2300230000005500,0x323223ba00000000,0xc23202323005fc7,0xc819080c002300,0x1a00003d0000000b,0xce23000000,0xbb0000000000004f,0x4f4f20004f00004f,0x3100005fc9,0x4f4f0000cf4f4f00,0x4f0000314f204f4f,0xb4f0b23233d0b08,0x524f4f4f080b0b0b,0x820202020262363,0x2332322331202323,0x2323231a20200123,0x23d015232325230c,0x23230823]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_4 : List (List Nat) := [[w81,w94,w126,w170,w197,w198,w212,w228],[w81,w94,w126,w170,w197,w198,w212],[w81,w94,w126,w170,w199,w212],[w81,w94,w126,w170,w194,w198,w212],[w81,w94,w126,w170,w194,w212],[w81,w94,w126,w170,w198,w204,w212],[w63,w81,w94,w126,w170,w198,w212],[w81,w94,w126,w130,w170,w198,w212],[w94,w126,w155,w170,w198,w212,w224],[w94,w126,w155,w170,w198,w215,w228],[w56,w94,w126,w155,w170,w198,w215],[w58,w94,w126,w155,w170,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_4 : LevelN true n119_T 7 n119_d7_4 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0x230b251519d0,25,0x190019010019bc00,0x51000b0c005fca51,0xd00555200520000,0x2305002300000000,0xb0b0b0b0a0b0b00,0xb0b0b0b0b0b0b0b,0x80a3d23233d0b0b,0x230a230a0a230a23,0x23230b230b230b0b,0x525252522308230a,0x233d0b3d0b0b1a52,0x233d0b0b0b0b3d23,0x19003d23233d3d23,0,0x100193100000000,0x2300000800190100,0xb001a1a20190019,0x520000311a00000c,0x3456000055,0x4f00230005002300,0x3100201a001a141a,0x2034002056001a,0x314f002300000000,0x56235631231a2331,0x230020191a230023,0x1a56312320231a23,0x4f00311a001a1a56,0x4f003456004f2323,0x684f0023004f2323,0xd00406969690c,0xc0108d10c0cbe0d,0x40cb0c0c010c01,0xd252550505000000,0xb00520d405552,0xb0b00052323050b,0xa080101010a0a00,0x52520d556b232308,0x500050c00555252,0xb0b0b0a0b050023,0x80a0a0a08080a0b,0x4f4f23230b0b6b52,0xb000b000b0b0c0b,0x108080c0c080b0b,0x5050c0c010c010c,0x50b0b6d52525252,0xb23005552525505,0x7001010023230500,0x313010303050101,0x300050303080313,0x300020302030100,0x7677767603030400,0x303130314037676,0x7603030303037803,0x303080303030303,0x303787803037878,0x140578790578780c,0x501047878781314,0x300040100030301,0x500040400030202,0x404040101050303,0x30304]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_5 : List (List Nat) := [[w33,w94,w126,w170,w198,w212,w224],[w33,w94,w126,w170,w198,w215,w228],[w33,w56,w94,w126,w170,w198,w215],[w33,w58,w94,w126,w170,w198,w212],[w33,w94,w126,w166,w170,w198,w212],[w33,w94,w126,w159,w170,w198,w228],[w33,w51,w94,w126,w189,w198,w212],[w33,w94,w126,w189,w198,w212,w228],[w33,w56,w94,w126,w189,w198,w212],[w33,w94,w126,w189,w193,w198,w212],[w10,w33,w94,w126,w189,w198,w212],[w33,w94,w126,w170,w198,w212,w227]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_5 : LevelN true n119_T 7 n119_d7_5 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0x101010101700101,0x7d1a1a0101010101,0x7b237b7b23230823,0x7601010b23231957,0x7676237676767776,0x7676767d14147676,0x76082376230d2378,0x7878797878787876,0x780c0d0c76237878,0x1010101787d1414,0x101010101010101,0xb197b57577b0101,0x14147b23237b190b,0x101010123237a14,0x101010101010101,0x7b7b141401010101,0x260b26197b57267b,0x767676767b23237b,0x1414267676767676,0x17167b7b26767b78,0x1457161652141716,0x2a0d2a2a16171716,0x2bd4d32b577d5757,0x2a7d571a57531616,0x57d657571ad52a57,0x1716171614141514,0xd51a151a17161716,0x15152b2b2b7d2b7d,0x2ad42ad72b0d5715,0x2b141716172b7d48,0x152b2b17172b2b14,0x822b2a2b582b572b,0x2b7d2b2b7b7b2b2b,0x1716172b2b5a582b,0xd82b7b7b172b172b,0x572b572bd6572b7d,0x2b2b572b2bd92b57,0x161717162b2b2b2a,0x7dd4827d16171716,0x2a2a2b2b57575757,0x2b2a2a2b5784525b,0x123012626232326,0x1a1a012301232323,0x237b7b23230a237d,0x7b2323192319577b,0x2323]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_6 : List (List Nat) := [[w33,w51,w94,w126,w170,w198,w212,w219],[w33,w94,w126,w170,w198,w212,w219],[w2,w33,w94,w126,w170,w198,w212],[w33,w51,w94,w126,w170,w198,w212,w228],[w33,w51,w94,w126,w170,w193,w212],[w33,w94,w126,w170,w197,w198,w212,w228],[w33,w94,w126,w170,w197,w198,w212],[w33,w94,w126,w170,w194,w198,w212],[w33,w94,w126,w170,w194,w212],[w33,w94,w126,w170,w198,w204,w212],[w94,w126,w155,w170,w198,w212,w220],[w94,w126,w155,w189,w198,w212,w222]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_6 : LevelN true n119_T 7 n119_d7_6 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0x19578519087b2319,0x123012623264f19,0x123012301082323,0xa23237b862361d3,0x5723577b230d237b,0x1a23192323da2319,0x1232323237b2323,0x7a23230101232601,0x232319237b23577b,0xc23232385d40000,0xa19d50c23237b,0x1a4f193d19878700,0x4f4f23da23194f23,0x4f4f7d4f4f85d64f,0x23230b25154f4f4f,0x119012601260000,0x7b0b0c1985d70119,0x197b5719577b1968,0x7b23237b2323190d,0x126012600002323,0x119011919261426,0xb7b1a1a23192319,0x577b197d1a19190c,0x232319815619197b,0x4f23234f7b23237b,0x267d261a261a141a,0x2619261426142656,0x56231a237d262323,0x2323192319235623,0x1a561a567d232323,0x23234f197d1a4f1a,0x23234f198156194f,0x260c684f23234f4f,0xd8010c010c012601,0x7b7b7b7b7b191940,0x19570d407b57db57,0x237b23237b0b230b,0x1303130103032323,0x3000500030803,0x3000203020326,0x2a2a2a2a2a030304,0x1320200303020417,0x8a0d172a17042a04,0x17042a2a2a022a02,0x2a1602]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_7 : List (List Nat) := [[w94,w126,w155,w170,w198,w222,w228],[w60,w94,w126,w155,w170,w198,w212],[w76,w94,w126,w155,w170,w198,w212,w228],[w94,w105,w126,w155,w170,w212],[w94,w126,w155,w189,w195,w198,w212],[w51,w52,w94,w126,w155,w170,w198,w212],[w45,w85,w126,w155,w198,w212],[w85,w126,w155,w170,w198,w212,w228],[w56,w85,w126,w155,w170,w198,w212],[w94,w126,w155,w174,w198,w212,w228],[w56,w94,w126,w155,w174,w198,w212],[w45,w94,w126,w155,w200,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_7 : LevelN true n119_T 7 n119_d7_7 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0x320030303232323,0x30c03030313,0x501040300080303,0x30004260003030a,0x500050400030202,0x304040a0a050003,0x19230000030703,0x8231a0023082308,0x232727082327001a,0x1d0008002723,0x2300270056000000,0x5627001313002700,0x2723232713275613,0x2700230027005600,0x4022b2b27272727,0x42b8c382b2b172b,0x2b17161720160416,0x2b02162b0216022b,0xc50004032b2b0217,0x2f0d04090d0d0d04,0x40d0d04140d040d,0xd04040404040d2f,0xd2f0d04042f0d04,0x2f04042f2f0d2f2f,0xd04312f0d2f0d2f,0x43104040404040d,0xd2f2f04042f0431,0x8e04048404840d2f,0xd040408041f2620,0x404260404040404,0x2604040804010404,0x404040404040d04,0x8040d0404260404,0x4040d2604040404,0x404040404040801,0x41f31208f040404,0x404040404040404,0x171f171626152604,0x202021f021f0304,0x21f021f26171f17,0x17021f26541f1f29,0x170226021f021602,0x2c02540202020202,0x202040258580202,0xd2f040d9204021f,0x93040d0d04060d04,0x40d04040404040d,0x920d939204042f0d,0x2f92040492930d2f,0x4040d0493922f92,0x9304130413040404,0x60d930d93930404,0x40604]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_8 : List (List Nat) := [[w45,w94,w126,w155,w157,w212],[w94,w126,w155,w157,w170,w212,w228],[w56,w94,w126,w155,w157,w170,w212],[w45,w94,w126,w155,w198,w212,w216],[w48,w94,w126,w155,w198,w212],[w94,w126,w155,w189,w198,w212,w227],[w94,w116,w155,w189,w198,w212,w228],[w51,w94,w126,w155,w189,w198,w212,w219],[w94,w126,w155,w189,w198,w212,w219],[w2,w94,w126,w155,w189,w198,w212],[w51,w94,w155,w189,w198,w212,w228],[w5,w51,w94,w155,w189,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_8 : LevelN true n119_T 7 n119_d7_8 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0xd0d0d0d0d0d0d0d,0xd0d0d0d0d0d0d13,0xd0d0d0d0d0d0d0d,0xd0d0d0d0d0d0d0d,0xd0d0d0d0d0d0d0d,0x1313130d0d0d0d0d,0xd0d0d1313131313,0x8484840d0d0d0d0d,0x1387268708261a84,0x26942626261313,0xd11002600260026,0x8787082626952626,0x262600262608,0x940d95950d000b11,0x13269413131a1a94,0x303031303030326,0x30d0d0303030303,0x1303139603032f0d,0x303960d03040303,0x40303040303840d,0x7040604042f0492,0x404049304140404,0x4042f2d042d0404,0x92931a2f921a9392,0x93922f922f920404,0x404060404041304,0x404930413041313,0x604061493149393,0x4041698981a1a04,0x404040404030317,0x404040d04041702,0x404040404020402,0x404161a1a041802,0x404040202040404,0x1804040404040414,0x2d18040402040404,0x1716d3c604132104,0x402040403031716,0x99070d170d170418,0x9a18061802180207,0x180413dd181818dc,0x1604170404041802,0x20417040d040404,0xd4c7180404040402,0x4040403049b0303,0x404040202040402,0x9c04160420d5c806,0x404040404140404,0x1804040404049b04,0x13131416169d1304,0x404130406041818,0x1a1a020218131803,0x189b18181814181a]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_9 : List (List Nat) := [[w51,w94,w126,w155,w189,w193,w212],[w46,w94,w126,w155,w198,w212],[w94,w126,w155,w189,w197,w198,w212],[w94,w126,w155,w187,w198,w212],[w94,w126,w155,w189,w194,w198,w212],[w94,w126,w155,w189,w194,w212],[w94,w126,w155,w189,w198,w204,w212],[w16,w94,w126,w155,w198,w212],[w45,w94,w126,w155,w198,w212,w227],[w45,w94,w126,w155,w198,w212,w219],[w18,w45,w51,w94,w126,w155,w212],[w45,w94,w126,w155,w199,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_9 : LevelN true n119_T 7 n119_d7_9 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0x219a9a139a130606,0xd6c9c3bf9a9adc9a,0x9b9b27278080209b,0x606229b9b9b9b13,0x3020304042d9b06,0x302070306020302,0x202030203020302,0x1a2b132b13020202,0x9d2b1a2b1a1a2b1a,0x131313020303022b,0x130302139d9d1313,0x2149d9d14120203,0xca02030302020303,0x4040417040416d7,0x404170404020404,0x2d0404060402040d,0x402180402040402,0x381a1a3813381343,0x1a07070707381a1a,0x1307070707381838,0x707060707131313,0x1307071318181307,0x1407070707070707,0x707070707141818,0x707070707070707,0x1617161a1a070707,0x218135618181a17,0x1713181813041804,0x7141818140d170d,0x1318181818021802,0x43189a0204180218,0x561a1a5613561318,0x1a56181856561a1a,0x139a1a569a561a56,0x189a2d1313131313,0x18149a13139a1313,0x149a141414141418,0x189b182d182d9a14,0xd8cb1821dd9a182d,0x404040417040416,0xd04041702020202,0x207040406040204,0x218040204040404,0x7120212022b022d,0x206022d022d0207,0x2b2d020202020206,0x2bd99e2bcc5a2b2d,0x22b2b022b062b06,0x60606062d2d2d2d,0x606021212022d06,0x602021212020606,0x303040303030206,0x1a1a030303030303,0x3049603032f1a03,0xd03039604030304,0x303040303040304,0x303030318030303,0x6161430303030307,0x30704039603032f,0x3990d0303960403,0x303130313030321,0x404040403030304,0x2704220404042004,0x404040404040404,0x31a920384630303,0x1414030606042d2f,0x3040304032d9303,0x939204042f030303,0x40492931a2f921a,0x130493a00303a092,0x303a00404040404,0x303a09304049304,0x40303a0a0]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_10 : List (List Nat) := [[w45,w94,w126,w155,w194,w212],[w45,w94,w126,w155,w198,w212,w217],[w45,w82,w126,w155,w198,w212],[w94,w126,w155,w198,w201,w212],[w45,w94,w126,w155,w198,w204,w212],[w94,w126,w133,w155,w198,w212],[w45,w63,w94,w126,w155,w198,w212],[w45,w94,w126,w130,w155,w198,w212],[w94,w126,w155,w185,w198,w212,w227],[w94,w126,w155,w185,w198,w212,w228],[w47,w94,w126,w155,w198,w212,w227],[w64,w94,w126,w155,w170,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_10 : LevelN true n119_T 7 n119_d7_10 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0x2d132d1a031a1a03,0x32d140314140313,0x13030303032d032d,0x1a1a1a1a1a131313,0x303271a1a1a1a1a,0x1313271313131327,0x1414142703032713,0x303272703032714,0x303035403030327,0x3032f2f93030303,0x9693030403031396,0x303930393930303,0x707070707030304,0x707070712070707,0x707070707070707,0xd2f382f382f0707,0x382f382f380d2f38,0x2f0d0d2f07070707,0x7070707142f2f14,0x70707072f2f2f2f,0x3842070707070707,0x3842a13842423842,0x707070738183899,0xdfa1a1de07070707,0x707219918991899,0x707070707070706,0x7070707a11818a1,0x707070707070707,0x707070707070707,0x403040404040404,0x4040040704030604,0x40404049604042f,0x4040d0404960407,0x42f040303070403,0x6a939203032f9204,0x9204049293842f92,0x306030407030307,0x404048404930604,0x393040303070404,0x303030403040384,0x307930404930303,0x403040303070703,0x404060404030407,0x2f04960404040404,0x40496040d040303,0x42f070303040404,0x30304048404846b,0x306040404040427,0x4042f0404040304,0x704040404846d96,0x40304040d049604,0x191a1a0403030704,0x403041904041619,0x4000204040404,0x2040204040414,0x1500000200040000,0x403041904041615,0x4000202020402,0x4000204020414,0x303030304041804,0x2f19031a1a030303,0x303040304190303,0xd00030004,0x40a040000040003,0x414040404040408,0x41b04040404040b,0xa1a0b0a0404081b,0x8041f1f040b1a08,0x40413040b0a080a,0x1304131304040604,0xb140b041f1f0404,0x1f041f0414]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_11 : List (List Nat) := [[w51,w64,w94,w126,w155,w170,w212],[w79,w94,w126,w155,w170,w198,w212,w219],[w30,w51,w94,w126,w155,w198,w212,w219],[w94,w126,w155,w170,w198,w219,w228],[w94,w126,w155,w168,w198,w212,w219],[w30,w94,w126,w155,w198,w212,w219],[w94,w126,w155,w170,w193,w219],[w94,w126,w155,w170,w194,w212,w219],[w51,w65,w94,w126,w155,w170,w212],[w92,w94,w126,w155,w170,w197,w198,w212],[w94,w126,w155,w171,w198,w212,w228],[w94,w126,w155,w170,w194,w212,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_11 : LevelN true n119_T 7 n119_d7_11 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0x40408040a040404,0x40404040b041404,0x40408041b041b04,0x1a1a270400000000,0x1903030519030404,0x419192e211908cd,0x232306212102031f,0x304030303040304,0x21030003030303,0x2323030001030303,0x403031823030323,0x2603032604030307,0x303210399060303,0x3030403032d032d,0x2323070303180303,0x3021f0323030323,0x318260303261f03,0x303e103180303e0,0x23c423c103030302,0x230300da2623ce00,0x323004f23000318,0x1803002626002303,0x1d1d00210318dc,0x30026001d030327,0x2600030000000000,0x2103001d031d2700,0x23e21d1de0030303,0x303dd2303032323,0x3001d0303271d,0x30303032d030326,0x32703001d0300e1,0x2704040404040000,0x404000004040804,0x400040411cf0004,0x150404d000040004,0x423030323232325,0x2602020203021f03,0x302030303260303,0x2303030603032902,0x1d03132303032323,0x3000327030303,0x4030303030326,0x3031d0003]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_12 : List (List Nat) := [[w94,w126,w155,w170,w190,w212,w228],[w94,w126,w155,w170,w191,w198,w212],[w1,w94,w126,w155,w170,w198,w212],[w94,w123,w155,w170,w198,w212,w228],[w61,w94,w155,w170,w198,w212,w228],[w93,w126,w155,w170,w198,w212,w228],[w94,w126,w155,w170,w198,w212,w229],[w94,w126,w155,w170,w173,w198,w212],[w94,w126,w155,w198,w208,w212,w228],[w94,w126,w155,w171,w194,w198,w212],[w94,w126,w155,w171,w194,w212],[w94,w126,w155,w169,w199,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_12 : LevelN true n119_T 7 n119_d7_12 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0x1f1fa81fa8082615,0x1f000202021f021f,0x2a90d1f26001f10,0x1f2606001f0002a9,0x1f1f011f01082615,0x7001f1f0502041f,0x400000302030300,0x103050303050004,0x707030002022303,0x3000203000303,0x423230303000304,0x505052305030403,0x503050505030505,0x103050505050505,0x305030505052305,0x304230303232323,0x326030403030304,0x3030d0326030308,0x303040303040303,0x103030803232323,0x300020203040103,0x3040d0326000301,0x302030203030303,0x150303040003000b,0x40404041f010415,0x304001f00050004,0x500040300020302,0x404151515000303,0x202040204040419,0x4002400040002,0x1a04180204020404,0x18231a231a231a1a,0x131f181f02131823,0x1426142614131818,0x302030203261826,0x303020303180318,0x1323131803039a02,0x3231a26231a1a23,0x23231a231a031823,0x313262613230303,0x13189a1303181318,0x1826039a03039a13,0x303262614261403,0x303031803180326,0x404131803039a03,0x3231a26231a1a23,0xa02304041a031a23,0x304260413a00303,0x404040603040604,0x142603040303a004,0x303a02604041403,0x3030304030403a0,0x40303a003]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_13 : List (List Nat) := [[w94,w126,w155,w169,w194,w212],[w94,w126,w155,w170,w194,w212,w232],[w28,w94,w126,w155,w170,w198,w212],[w94,w115,w126,w155,w170,w198,w212],[w56,w94,w126,w155,w170,w190,w212],[w94,w126,w155,w170,w198,w212,w226],[w94,w126,w128,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w212,w223],[w59,w94,w126,w155,w170,w198,w212],[w6,w94,w126,w131,w155,w170,w198,w212],[w6,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w212,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_13 : LevelN true n119_T 7 n119_d7_13 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0x26231a1a23132313,0x231a031a2303231a,0x261327030327231a,0x1303131313031326,0x2703032713131327,0x2614261403142603,0x2d032d0327030327,0x2703032703030303,0x318270303272323,0x2700030027030327,0x303030303030318,0x408030327000300,0x400050004040401,0x304020204030026,0x3030b04040007,0x404484805030300,0x208180404030403,0x203021f58580102,0x500020200030200,0x502020500040200,0x802a8021f020702,0x202000226001f02,0x202000206000202,0x21f0202a9025858,0x31f010303232323,0x3000502031f031f,0x300050302030700,0x102020803030400,0x202040202035858,0x202002602000204,0x502000402000502,0x232323050d020202,0xd03130313010303,0x326000300050003,0x304000300020302,0x3030804010403,0x3020203000426,0xb05000305000504,0x41f050303040408,0x30403031818a004,0x5000403230301,0x302020303000326,0x3030b0403000703,0x303182323030300,0x2323230303031804,0x1f031f031f010303,0x326000300050003,0x304000300020302,3]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7_14 : List (List Nat) := [[w57,w94,w126,w155,w170,w198,w212],[w90,w94,w126,w155,w170,w198,w204,w212],[w94,w126,w155,w198,w204,w211,w212],[w11,w94,w126,w155,w198,w204,w212],[w54,w94,w126,w155,w198,w212],[w44,w63,w94,w126,w155,w198,w212],[w94,w126,w134,w155,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l7_14 : LevelN true n119_T 7 n119_d7_14 :=
  levelStep_fast (nl := 51) (nx := n119_x6) (hintWords 256 8 [0x2600030208020102,0x602020205020002,0x2050005040002,0x202020402585805,0x4d101041f020204,0x40449dbd2404904,0x70404020204042b,0x404a20404100202,0x1804020704040404,0x404120404040402,0x404404040060404,0xe304070404040438,0x7040304040d0404,0x704070704040303,0x407070406070407,0x704040404040707,0x909380404090704,0x3804040638090938,0x410041007070707,0x407040704040404,0x707070706040406,0x406040404070407,0x9204040406040404,0x93040d0403032f04,0x703030404040404,0x4048404846b042f,0x9204042f04270303,0x99309920303e42f,0x9204049293092f92,0x930606049203032f,0xb104040404041004,0x8410031093040303,0x303030304030403,0x303939304049303,0x4030306b1]) n119_cfg n119_l6 n119_len6 rfl (by decide +kernel)
def n119_d7 : List (List Nat) := (((n119_d7_0 ++ (n119_d7_1 ++ n119_d7_2)) ++ ((n119_d7_3 ++ n119_d7_4) ++ (n119_d7_5 ++ n119_d7_6))) ++ (((n119_d7_7 ++ n119_d7_8) ++ (n119_d7_9 ++ n119_d7_10)) ++ ((n119_d7_11 ++ n119_d7_12) ++ (n119_d7_13 ++ n119_d7_14))))
theorem n119_l7 : LevelN true n119_T 7 n119_d7 := (LevelN_append (LevelN_append (LevelN_append n119_l7_0 (LevelN_append n119_l7_1 n119_l7_2)) (LevelN_append (LevelN_append n119_l7_3 n119_l7_4) (LevelN_append n119_l7_5 n119_l7_6))) (LevelN_append (LevelN_append (LevelN_append n119_l7_7 n119_l7_8) (LevelN_append n119_l7_9 n119_l7_10)) (LevelN_append (LevelN_append n119_l7_11 n119_l7_12) (LevelN_append n119_l7_13 n119_l7_14))))
def n119_x7 := toC16 n119_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_len7 : 175 = n119_d7.length := by decide +kernel
def n119_d8_0 : List (List Nat) := [[w94,w126,w155,w189,w198,w212],[w94,w116,w126,w155,w170,w198,w212],[w51,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w212,w228],[w5,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w182,w198,w212],[w77,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w212,w221],[w78,w81,w126,w170,w198,w212],[w78,w94,w126,w155,w189,w198,w212],[w51,w78,w94,w126,w155,w170,w198,w212],[w78,w94,w126,w155,w170,w198,w212,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_0 : LevelN true n119_T 8 n119_d8_0 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 256 8 [0x909090909090909,0x606060606060909,0x1413120909120606,0x60606060e061413,0x606061213b21206,0x1014120606060606,0x606060606060612,0x408000606060606,0x404080100080401,0x4001a08191a0019,0x800040400040819,0x1000b0b04190819,0x70001000d000d00,0x1304060006060604,0x407000613000e07,0x130400070413001b,0x413040406040400,0x41c13000b040b06,0x40006000413,0x4001c0014000000,0x400060406040004,0x100011908000400,0x1000b0b040819,0x4070001000d000d,0x613000704060006,0x71d1b001b1b0700,0x8191e0019040408,0x2000041f1f040011,0x1908190800060404,0x406040400130400,0x6040b0413002104,0x1f000413041d0b,0x60000220004,0x4000404001d0014,0x400041d001f041f,0x2325242304041306,0x20031f1f03232526,0x2307030307230404,0x1301230803010308,0x304b20403042604,0x70f070404040425,0x307070407041303,0x726040424031f1f,0x30d030126070303,0x3040304030d2601,0x306030703030303,0x404030307060307,0x30b041b030b031b,0x10301230803130f,0x2601030707070823,0x3070301260d030d,0x713030603060613,0x3060b131813030e,0xf1303b31b13130b,0x26231a1a23132313,0x231a03182303231a,0x2613070303072318,0x1303181318031326,0x1303070713181813,0x1403182603070f07,0x307030307261826,0x703030303180318,0x809080908070303,0x806080809080809,0x809080808080806,0x606060813140809,0x13060808060e0606,0x806080608b513b4,0x614081408080808,0x606060606060808,0x1190800080608,0xb0a0100081901,0x8000100080806,0x8080700010008,0x700080800070806,0x1908070821000808,0x8081908001908,0x1919080019081908,0x800190819080008,0x212d2eb62e130008,0xb71300080a0a1300,0x800080008003013,0x800080000080000,0x2e2d2e2d000a0a00,0x2308080a000a2100,0x2623b82825082308,0x803082303252325,0x803030823230823,0x2308030103082323,0xb915030826260801,0xcba080813250315,0x309130c13030313,0x82603070c01030f,0x308262608260803,0x30d030126260803,0x3150308030d2601,0x306030703030303,0xc0308030c060307,0x821030b0321bb08,0x82808080808030b,0x2809080909090811,0x8080808080e3408,0x282008282808b828,0x3408280908283108,0x82808080808080e,0x310e3409bc093128,0x34bf31be31bd0808,0xc009340934090808,0x90909131608c108,0x1613161416131609,0x1613160e09130914,0x131216b616061606,0x9090912131316b9,0xbc14091609091316,0x2e2e160916091616,0x1616161616092e16,0x916131316091609,0xc213161613130913,0x9162e1613131313,0x1416141616161616,0x2e092e092e16162e,0x80a0a0a16c416c3,0x808010a0a080101,0xc08130d2e2e0d01,0x191904040cc6c5,0x1f061f0804000808,0x804130008210408,0x191d08ba08000604,0x808bd0808190404,0x2ec22e1308081f1f,0x830130a080a1313,0x132323040408c708,0x1fb41f1303142626,0x7b7040413250313,0x4230c0c0c070303,0x1f1a1abe141a2304,0x131313010801081f,0x10d010c0c0c130c,0xc60ac82e0d2e0d0d,0x13130a]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_1 : List (List Nat) := [[w56,w78,w94,w126,w155,w170,w198,w212],[w78,w94,w126,w155,w170,w193,w198,w212],[w10,w78,w94,w126,w155,w170,w198,w212],[w94,w126,w142,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w212,w218],[w39,w94,w126,w155,w189,w198,w212],[w39,w51,w94,w126,w155,w170,w198,w212],[w39,w94,w126,w155,w170,w198,w212,w228],[w39,w56,w94,w126,w155,w170,w198,w212],[w39,w94,w126,w155,w170,w193,w198,w212],[w10,w39,w94,w126,w155,w170,w198,w212],[w3,w81,w126,w170,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_1 : LevelN true n119_T 8 n119_d8_1 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 256 8 [0xc0c01010c25130c,0xc2e0c010c0d0113,0x40c0c300c0a0c0d,0x4051314050c0c04,0x1307041302b50213,0xc050c0c05300404,0xc0cbf140c0c0404,0x133f451313451f1f,0xc0c080c130c0c30,0x20807000808000c,0x7000c0707080206,0xc080c08c90c08,0x80b060b080007,0x80c0c050c0c0521,0x80c0c0cc0080c0c,0x1080c0c090c010c,0xc7080c13ca0c42c3,0x90c2e0c0c010801,0xc0c080c0c2d0c0d,0x1b0808000c0c0c0a,0x808082108001b08,0x13c6301308010108,0xd2e2e0d01080801,0x232308080a0a0c0c,0x606080300262600,0xb0b0021030808,0x2308392307030307,0xc4082e0808c10808,0x404080c0a0a0c39,0x8040104080019,0x400080819080001,0x804040800040819,0x406001908190800,0x8040001000b0408,0x1a04041a040400,0x1a041a1a00040804,0x8000800010004,0x406000804070001,0x804070008080007,0x400080007041a00,0x800080000000000,0x4704470400040400,0x2308230804000400,0x2303231a26231a08,0x823230823080308,0x103082323080303,0x826260801230803,0x81a1a03481a4803,0x1a0c031a030c1a08,0x91a0f030103070c,0x2608260803082603,0xd03012626030326,0x480308030d260103,0x603070303030303,0xc03030c06030703,0xb081a030b03211a,0x904091316080803,0x1614041a16100409,0x40604060409041a,0x406040604200409,0x1a20041a1a12041a,0x909090904131612,0x916160916160916,0x1604041609090404,0x413041609160916,0x404041a04091a04,0x4041604130413cb,0x1614161604041609,0x904090404040414,0x8000404cd04cc04,0x40b0404060404,0x408000404080401,0x404000404040400,0x41a041a00040406,0x80404090104041d,0x401040804040408,0x4ce040404040404,0x80808041904040c,0x4040404cb040404,0x4cf0408041a0404,0x1a04260404041304,0x404040403040403,0xf0704031a030404,0x304010304070404,0x42304040f040408,0x104040804081a1a,0x4040c0404040904,0x4040d0404010404,0x413040404040404,0x404090404070504,0x4040c0401050408,0x402020405041a05,0x1a0c040504040404,0x901040407050404,0xd040404080c0404,0x404040404040104,0x40c04040c040404,0x43f040404040c0c,0xc0c080c04040404,0x20207000808000c,0x41a0c0807000407,0xb0b0007000c080c,0xc0c08050c0c0500,0xcc010c010c0c0c0c,0x1cf080413040c42,0x4090c1f040c0108,0x40404080c1f0e0c,0x81b080400040c0c,0x80804081a08001a,0x113040413080101,0xc041f1f04010808,0x2323080804040c,0x3080603002626,0x807030307000b0b,0xc39cd0808392323,0x1108280c080c0404,0x8d00c080c28080c,0xc0c080c080c080c,0x908200820080909,0x80808080e4c0828,0x920280c0828280c,0xd20808200e0e09d1,0x908080e0c20d30c,0xc51080c0c0e090c]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_2 : List (List Nat) := [[w81,w94,w126,w189,w198,w212],[w81,w94,w116,w126,w170,w198,w212],[w81,w94,w126,w170,w198,w205,w212],[w14,w81,w94,w126,w170,w198,w212],[w51,w81,w94,w126,w170,w198,w212],[w81,w94,w121,w126,w170,w198,w212],[w81,w94,w126,w170,w198,w212,w228],[w5,w81,w94,w126,w170,w198,w212],[w56,w81,w94,w126,w170,w198,w212],[w81,w94,w126,w170,w193,w198,w212],[w81,w94,w126,w170,w198,w212,w234],[w10,w81,w94,w126,w170,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_2 : LevelN true n119_T 8 n119_d8_2 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 256 8 [0x91a10101a091009,0x5252101009520952,0x9bc091010101010,0x952520909090909,0x909090952520909,0x521a090e0909d109,0x5252d61ad51ad452,0x52d7520952095252,0x1001a140852d8,0x201a000d0001000d,0x34002052001a3100,0x20000000000020,0x8190119080020,0x831190819310801,0x8000b0b00190819,0xb0b0b1920081a19,0x520009521a520d00,0x1e1a000e0d1a1a,0x310c1a1a00d91a0c,0xb1a0b1a1a521a52,0x1a311a311a000b0b,0x52345234000b0b00,0xb0a0b0b0b000b00,0xb0b0b0b0b0b0b0b,0xb0b0b0b0b0b0b0b,0xb0b0b010b0b0b01,0xa0a0a080a0b0b0b,0xb0a0b0a0a0a0a0a,0xb280b0a0b0b0b0b,0xa090b010b0b0b01,0x5252520a080a0a0a,0xb0b0b1a0b5e5252,0x1a511a0b1e0b0b0b,0xb0d0b0b0b0b0b51,0x525252520b0b0b0b,0xb0b510b0b0b0b52,0x510b0b0b0c0b0b0b,0xb0b0b0b010b0c0b,0x10b010b0b0b010b,0xb0b0b1a0b0b0a0b,0xd0b0b0b0b09520b,0x510b0c0b0b0b0b0e,0xb0a0b0b0c0b0b0b,0xb0b0b0b0b0b0b0b,0xb0b0b0b0b0b0b0b,0xa0a0a0a0a080a0b,0xa0b0b0b0b0a0a0a,0x5252520a080a0a0a,0xb0b0b0b0b1a5252,0xb0b1a311a310b1a,0xb0b525252520b0b,0xd000d0001000b0b,0x9011e1908000100,0xb0b2808da190100,0x5f520052520d000b,0xdcdb0c001a1a000d,0x1111080c51dd00,0x625200621a006220,0x22000022001e2200,0x19bd085100620000,0x190819081e1908,0x1e190800200b0b20,0x5f52d4521a19d208,0xb1a0b0b0b1a001e,0xb0b00511ade1a,0xbdf00525f5251,0x501050c140ce00b,0x51a050c0501050d,0x5205505204b0531,0x505050505200520,0xc0c0c090c010c0c,0xc0c0c310c010528,0xc0c0c550c0c550c,0xc050c0c0c0c050c,0x9520c550c051a0c,0xc050e0d0c550c05,0xc05510c0c050b0c,0x311a554b1a4b550c,0xc0c0c1a0c1a311a,0x55054b554b550c05,0x6420050c0c050555,0x24641a2464201a25,0x2451242524156415,0x2301240c23230c64,0x23be1a0d6401230d,0x202315231525231a,0xd323252323232023,0x23012328e1082323,0xd5151a0925012308,0xcde1a511a252515,0xc0c0c0c1a230c1a,0x23230c155115250c,0x150d2352230d250c,0x23e3e20c23230c52,0x1a1a230b51dd230b,0x11a0d230d1a0123,0x3123012328083123,0x230c0c0c08230901,0x1a522309521a480d,0xb1a1a1a230e0d1a,0x23e6e51a1a0b23e4,0x201a311a141a251a,0x34482048341a311a,0x23230c2065206520,0x4831231a2331310c,0x23231a231a234823,0x1a48312320231a23,0xc1a311a311a1a48,0x48340c1a0c1a230c,0x230c0c23230c4834,0xc050d0501050c23,0x9010c0c0c050105,0xc0c280c0c0c0105,0x550c0552550c0525,0xc0c050b0c0c050d,0x50c660c0c0c0551,0x55056658051a0520,0x50505510551053f,0x550c0c0c0cbf0c05,0x50c0c0c0c550c0c,0xd65855050c0c0c0c,0x5511a511a3f5558,0x58550c1a0c0c0c0c,0xc05055555055855,0x67000c110c050c,0x42550067520067,0xc0001000d0001,0xc05000500000000,0xc0c550c0c0c0cc0,0xc090c010c0c0055,0xc0c000100280c0c,0x55050c0c0c0c0500,0xc0c00425552d752,0x510b000c001a0ce7,0x50c0c05df000b,0xc0d55090c52550c,0x500550b000c000e,0xc05510c00055555,0xc050c000c0b0c0c,0xb0b0b0b0b0a0b0b,0xb0b0b0b0b0b0b0b,0x23010b0c23230c0b,0x23080a0b0b01230b,0xb230a230a0a230a,0x8230a2323230b23,0x230b2301230a2323,0xb6a525252525201,0xb0c23230c0b0b0b,0xbe80b0b230b231a,0xb0c23230c0b0b0b,0xb0b230b230e0b0d,0xb230c0b0c090b52,0xb51230c0c0c0c0c,0x1000d000d000100,0x823010001230800,0x1a51dd0051511a00,0xd51520052520d00,0x11080b0b230c0c00,0x6c52006c006c0011,0x395b00,0x230823c1080c0023,0xb23002308230839,0x5f23512351232300,0xb0b00395f52d852,0xb0b000c23230c00,0x230c000c23230c00,0xc0b0c0b]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_3 : List (List Nat) := [[w18,w81,w94,w126,w170,w198,w212],[w94,w126,w135,w155,w170,w198,w212],[w94,w110,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w212,w215],[w33,w94,w126,w155,w170,w198,w212,w228],[w33,w56,w94,w126,w155,w170,w198,w212],[w33,w94,w126,w135,w170,w198,w212],[w33,w94,w110,w126,w170,w198,w212],[w33,w94,w126,w170,w198,w212,w215],[w33,w94,w126,w159,w170,w198,w212],[w33,w94,w126,w189,w198,w212],[w33,w94,w116,w126,w170,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_3 : LevelN true n119_T 8 n119_d8_3 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 256 8 [0x1050c050b050105,0x10509010c0c0c05,0xe90c0c05280c0c0c,0x52550c051a0c0c05,0x50b0c0c0d550c05,0x50b050c0b0c0c0c,0x50b55050b0b050b,0xc050505050b050b,0xc0c550c0c0c0c08,0xc0c050c0c0c0c55,0x5552525255050c0c,0x5e00b0b0b0b0b6e,0x50b550b55050c0c,0xc0c0c0c05055555,0x101040401010c0b,0x101010401040101,0x104010101010101,0x101010404010401,0x401010108040101,0x14040404011a0101,0x1a04040404140404,0x104010101041a04,0x704010409010101,0x1404010406040104,0x70101040b040104,0x104010414010104,0x101010404010401,0x1f04040404040101,0x101041104111f04,0x101010101010101,0x6f01010101010101,0x101010101010101,0x101010101010101,0x101010108010101,0x101010101010901,0x101010606010101,0x10b0101010e0701,0x1ea010101110101,0x101130101070101,0xd7113710d010101,0x1313131308081313,0x101010171010113,0xd01010101010101,0x11710d710d710808,0x101010101081108,0x101010101730101,0x101010103010103,0x101010103030101,0x101010101030103,0x7503747274030101,0x3eb030c11080814,0x10301031301ec0c,0x10103010103ed01,0x103010301010101,0x301030101010c01,0x308030901010101,0x3030d03030d0374,0xc06030103010307,0x3010311010c0303,0x24260108030b0101,0x1f03232313040426,0x760768040426031f,0x26260f077603eb03,0x108032601030108,0x2623236426200126,0x1426261a01260108,0x260c2626261a1414,0x2620262026152620,0x2601260126232326,0xd26260123010d23,0xb2626685726260d,0x10c010705262626,0x505010501080c26,0x2040c0c13040413,0x78057a0404140402,0x10c0705780cec0c,0xc01017b26260c01,0x1010c0c267b0d26,0x7a0c0b0c0d0c570c,0x50c0c66050c0c0c,0x260c1414141a141a,0x14207b58587b261a,0x1017b0c0c7b1420,0x10101011a010101,0x101010101010101,0x101010101010101,0x101010101010101,0x101010101010101,0x101010101010101,0x7c147c0d01080101,0x141a1408081a140d,0x570101010d01141a,0xa01010114010101,0x140101010c010101,0x7c0d7c08080d0101,0x101081108117c0d,0x101010101016f01,0x10101011a010101,0x101010101010171,0x101010101010101,0x101010101010101,0x101010101010101,0x108010101010101,0x101010957010101,0x10a0101010e0d01,0x1ee010101110101,0xd711a710d0c0101,0x7d1a7d1a08087d1a,0xd710d7108080d1a,0x101010811081171,0x101010101010173,0xc01010101010101,0x101010101010101,0x101010101010101,0x101010101010101,0x101010101010101,0x14750d7472740d01,0xc23ef230c110808,0x1010101011a01f0,0x230d0c7408080df1,0x101010d010c0d23,0x10c23230c570101,0x10a010101010111,0x101010101010108,0x101010101010101,0x101010101010101,0x1010101010c0101,0x101010101010101,0x101010101010101,0x101010101010101,0x727e7b01011a01f2,0x7b110808147f7b7e,0x101010c7b26f326,0x101010d01010157,0xc0101110101010a,0x7b7b0c7b7e7b087b,0x10097b26267b7b0d,0x5757091a14141a09,0x1472148057571409,0x5757090909090972,0x909090957570909,0xf457571a090e0909,0x57575757f61af51a,0x57f857f757095709,0x8011a08191a1408,0x87d081a08011908,0x8190a0a19140857,0x1901190819140814,0x819081908011908,0x819191919190819,0xd190a0a0a190819,0x1a1a571909571a57,0x1a0c19111a190e0d,0x1a577d0c1a1a19f9,0xa0a0a1a0a1a1a57,0xa191a7d1a7d1a19,0xa1957815781190a,0xa19]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_4 : List (List Nat) := [[w33,w51,w94,w126,w170,w198,w212],[w33,w94,w121,w126,w170,w198,w212],[w33,w94,w126,w170,w198,w212,w228],[w5,w33,w94,w126,w170,w198,w212],[w33,w56,w94,w126,w170,w198,w212],[w33,w94,w126,w170,w193,w198,w212],[w10,w33,w94,w126,w170,w198,w212],[w94,w126,w148,w155,w170,w198,w212],[w68,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w212,w222],[w89,w94,w126,w155,w189,w198,w212],[w89,w94,w126,w155,w170,w205,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_4 : LevelN true n119_T 8 n119_d8_4 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 512 7 [0x641008008441019,0x2028080f0441001,0x2832110415c101a,0x202208088641411,0x432010c8203211,0x34320a050281019,0x641a852b864ae57,0x65f6fa06064341a,0x641019040310cfc,0x6440190c8203208,0x641019040644019,0x643c852bbd0ae1a,0x68141a05028141a,0x64140a0ca1834fd,0x29fc192ba14ae86,0x1ec1814060441419,0x4f60806004180c,0x12c967b3e868347d,0x30f6140a050287b,0x30020c061ecf60c,0x30180c06004f60c,0x30180c3d830187b,0x30187b06030f60c,0x24ae0c3d830f61a,0x1ec1c0d061ec187b,0x218180c3d828180c,0x12c344b3d830187b,0x30347d0d1f4347b,0x1ec187b06030181a,0x1ecf67b3d92cf64b,0x94c8203d830187b,0x982a260d0982826,0x8c4c68131a04c88,0x8c10267989846ef,0x8c3401130204601,0x80461511854461a,0x8c46231188c4023,0x8c10230088c1023,0x944a157a8543401,0x30340c7e868d01a,0x30180c060303423,0x8c460c0a9a02a25,0x344657118344a0c,0x3fc182311830ae15,0x28d0fc118284700,0x44c08118683423,0x8c1023040980223,0x68460111824021a,0x34460c060305008,0x68ae230495c3448,0x68341a118381a1a,0x404341a0508c220a,0x68281a128684702,0x9890263e8983426,0x8c4c14130504c14,0x120461a119f44c23,0x8c34230d08c9023,0x68907d1188c4623,0x68fa1a3e8683448,0x30340c0d08c180c,0x8c460c242049081,0x30f60c1188c180c,0x30027b04030020c,0x1ec34140a0681866,0x1e8287a0a1ecb058,0x1ec187b063c0187b,0x3018013d804180c,0x15cf60c3d894180c,0x30187b069ec187b,0x30f68606030f60a,0x30f60c06030180c,0x1ec180c06030f60c,0x161ec583d9ec180c,0x1ed0c1a3d0687e7b,0x1ec181a06030180c,0x1ecf67b3d960f658,0x30220c3d830187b,0x20ae7b088202208,0x20180106030f67b,0x1ec320a05064027b,0x30180c061ec180c,0x30187b3d830187b,0x3018013d8301801,0x1ecf60c061ec180c,0x30f6423d95dee57,0x64187b0d032060c,0x30f6fe0c828220a,0x30ae7b061ecf60c,0x30f60e06034f609,0x1ecf67b0c9ec147b,0x30187b08830187b,0x30f60c06030140c,0x980223008981023,0x44601118204608,0x8d0c860d08c1023,0x15cae0d118690cfc,0x30180c06a18ae23,0x98a211040281423,0x444c57130444c11,0x8c46260c8981426,0x8c10230408c1026,0x8c4619118644608,0x15df0574288c4623,0x30320a050647285,0x64140a0c8304623,0x8c180c0608c460c,0x10140a06028180a,0x4080a050281404,0x28140a008281604,0x103e1f02028140a,0x28140a05010080a,0x68080805020080a,0x800804100100804,0x681404020101404,0x280801050103404,0x100e04008101a0a,0x28080702018080a,0x280204058101604,0x1c0820050280807,0x10080a0207c3e04,0x10082004080100a,0x283e040f8100804,0x4140b050101404,0x20140a05028020a,0x28140a06828020a,0x180c0a0501c1401,0x281c0705028140a,0x28160a058281401,0x410140705024140a,0x28140a03828140a,0x28140a05028140a,0x28140a05028140a,0x28140a05028140a,0x4d12130404c2608,0x28140a0504c2689,0x4c26130504c140a,0x281414042241013,0x2828080a020140a,0x2245a8916828140a,0x28460a05028140a,0x8c1426118281423,0x28460a018284603,0x8c1403018284623,0x8c16030080c1423,0x2280608130981001,0x28140a3500d1505,0x6c18038300c180a,0x2814030500c260a,0x981403040980707,0x984c03018984c0a,0x344c01018280601,0xc06030500c1403,0x1c060a0181c0603,0x280603050300c03,0x4060b01828140c,0x18540a0400c0e0c,0x802c201504c2c06,0x58282a08058262a,0x1854060b0405414,0x18122a030a80c16,0xa84016828a82416,0x242c2a0b0a82c12,0x585416150242c2a,0xa80c2a03018542a,0x802c2a0b0a82c09,0xa80c06100182c1a,0x68401a100185406,0xa82c060b0182c20,0x184016100582c2a,0x180c06030a85406,0x2c5406150180c06,0x28140a04028160b,0x2c160a0502c160a,0x28140a05028140a,0x28140a05028100a,0x28140a05828140a,0x28140a05028160a,0x2814010502c020b,0x1816080402c140a,0x801420030180c06,0x2016200d080340a,0x2c160b0582c100b,0x2c160d050201608,0x280c0603018140a,0x2c140b]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_5 : List (List Nat) := [[w51,w89,w94,w126,w155,w170,w212],[w89,w94,w126,w155,w170,w198,w212,w228],[w94,w126,w129,w155,w170,w198,w212],[w94,w118,w126,w155,w170,w198,w212],[w13,w51,w94,w126,w155,w170,w212],[w94,w126,w149,w155,w170,w198,w212],[w67,w94,w126,w155,w170,w198,w212],[w91,w94,w126,w155,w189,w198,w212],[w94,w126,w127,w155,w170,w198,w212],[w94,w122,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w195,w198,w212],[w3,w94,w126,w155,w189,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_5 : LevelN true n119_T 8 n119_d8_5 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 512 7 [0x40009050840000,0x2210c8002600,0x140a050803201,0xc0d000000000,0x643600108001a21,0x140a098000c06,0x220004c140a,0x1400050004400,0x64101d05000141d,0x801019100003208,0x641019040641000,0x68001a100003208,0x803420100184006,0x400003000401a,0x1842060d8800020,0x9026040204c0804,0xc3e1f018904c26,0xe0c032301c4623,0x2810200003c0e46,0x4201408018001403,0x8c080411880400a,0x940208008204008,0x30342010080400a,0x1a0006030181a,0x181a060686c4a0d,0x20341a058001600,0x203219040100808,0x2c0219040100204,0x7c080b100203220,0x20320402064081f,0x2c160b020641019,0x100804100684004,0x2c0804100100806,0x1034040d0101604,0x101a2006810020b,0x1808060201c0801,0x100204030100e04,0x6c080710018080b,0x7c3e04038104020,0x80160b020101604,0x10080402010400b,0x1032040c87c081f,0x641004008101019,0x641004020201001,0x10161a04064340b,0x6408040c8101019,0x2c16040c8203208,0x101a1906810020b,0x180c060201c0801,0x101c07098100c04,0x40806058180806,0x6c08070c8182604,0x50080b038102619,0x100c04020102613,0x101606020102604,0x1026040984c080b,0x10080b0202c0c04,0x10081405850160b,0x640c04030100804,0x643406020103204,0x100804030104006,0x881604058180813,0x640c04020100804,0x100219020743204,0x80080b058103201,0x100804068101604,0x10101b0206c080d,0x8010191002c3204,0x64100404064080b,0x10081a0202c3208,0x103420020100c04,0x2c080b03010081a,0x180806020801620,0x8c4608020101008,0x44608020040808,0x1046200408c4008,0x8c0804040103e1f,0x1c0e040388c4607,0x1008200d0800808,0x100820020104004,0x1046040381c0804,0x34400d020041007,0x100c04038100204,0x2c08200201c0806,0x100e070d8101604,0x7c08010203c460f,0x1c100402020081f,0x1008040201c4623,0x8c0807038100e04,0x44601118204604,0x446070381c1023,0x1c02080688c1a13,0x1846060304c9007,0x2026230701c2607,0x4c260b118181613,0x8c1e230081e121b,0x2046080401c0e0f,0x6810230d0204608,0x8c10070408c0e23,0x200e231181c4608,0x1200e080984c2813,0x2010130981c9013,0x1c0e231181c0e13,0x201008038209007,0x200e071188c0e08,0x1c0e070381c9007,0x812121581c4623,0x4c2412010802412,0x5824020a0582402,0x180406010480410,0x80c16090081202,0x5824120110c2c06,0x5856090b0ac2c2b,0x585602010585609,0xac2409158ac2c2b,0x5834200b0480412,0x802c160d01c0e07,0x80416010482402,0x4804160b0582c09,0x804160122c0416,0x580402048080412,0x300804060300412,0x1c080102030180c,0x30180c06030020c,0x1018040f87c080c,0x10180c060301804,0x10081a020201808,0x100820020104004,0x30180c020300804,0x34180c020041804,0x101804038100204,0x3008200201c0806,0x100e0c060101604,0x7c0807020301801,0x30100402020081f,0x10080402030180c,0x30080c0f8103e04,0x3018010601c1804,0x30180c06030020c,0x3018d00a030180c,0x30180c06030180c,0x30180c06030180c,0x30020c04030180c,0x1c180106030180d,0x30180c03018180c,0x2c180c060380e0c,0x300e0c10830180c,0x4c100706004180c,0x4c96132584c1013,0x301813040202613,0x20960806030180c,0x301808040201014,0x309608040b4180c,0x30180c06030180c,0x30180006030180c,0x30180c06000180c,0x180c008300e00,0x180c060300001,0x20100006030180c,0x84428c852304000,0x100c040301800,0x84000a04028000c,0x100006030180c,0x40008000040008,0x1800,0x20180700030000c,0x281400060000e0c,0x30000c060301800,0x4000c0601c0008,0x30000c060000e0c,0xac261609048560c,0x402c13158802c20,0x58202b0a058282b,0x2456060b0185609,0xac0c16030ac4016,0x58561604824570a,0x5856d1260242c2b,0xac2c2b0b0245609,0xac242b158585616,0x684016090245609,0x582c1a048801216,0x2302c2b0d0805620,0xac2c160b0581216,0x2302c16460ac2c20,0xac560904a30122b,0xac8616]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_6 : List (List Nat) := [[w3,w51,w94,w126,w155,w170,w198,w212],[w3,w94,w126,w155,w170,w198,w212,w228],[w85,w126,w155,w170,w198,w212],[w45,w94,w126,w155,w165,w198,w212],[w94,w126,w155,w165,w170,w198,w212,w228],[w56,w94,w126,w155,w165,w170,w198,w212],[w7,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w174,w198,w212],[w94,w126,w155,w170,w200,w212],[w94,w126,w155,w157,w170,w212],[w94,w126,w155,w170,w198,w212,w216],[w34,w45,w94,w126,w155,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_6 : LevelN true n119_T 8 n119_d8_6 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 512 7 [0xc190b060200003,0x20100c000301008,0x201000098100808,0x13c00040f87c0800,0x644200278100c04,0x20020c008781019,0x984c01050281008,0x203403462300601,0x34810080380c0607,0x643208040201008,0x28100a0d080401d,0xc0e032793c1008,0x301803018300803,0xc06031300c4c03,0xc060c018100603,0xc0203018200603,0x98460c0180c1003,0xc46030188c46d3,0xc0203018200623,0xc06030600c400c,0xc4c03018040607,0x2806030d80c0603,0x201a08068200603,0x341008088201028,0x201008140341072,0xa0100d040341008,0x1c86a0d040441a0d,0x4410080a4301a14,0x201a08870521a14,0x34100804020100d,0x346a08040341a08,0x202208088d41a35,0x101a0d020341a04,0x34080d06810280d,0x1c080d0201c080d,0x100804020101a04,0x34080406834080d,0x341a0d068341a0d,0x34080d024301a0d,0x10080d070341a0d,0x4c1a0d068341a0d,0x50080d020341a0d,0x10260402010080d,0x101a0d068340813,0x101a0d068341a04,0x340806020340820,0x10400d068100e0d,0x2380804420110807,0x10090d020804c20,0x40804040940823,0x100804020104c04,0x100804020980804,0x100810020040826,0xc0804018340826,0x3c0e04020100804,0x1008041000c0803,0x406040680c080f,0x1008040201c0804,0x100826020100804,0x100804020200801,0x142001020101a26,0x100a0d020100204,0x100804080100807,0x2400804020100804,0x10090e020802820,0x14080502030080c,0x100804020100a05,0x80804488980804,0x100804020100802,0x144090020100e05,0x8c02030088c1003,0x406101003c0608,0xc1a260080c0e90,0x180607018044c0d,0x8040030380c0c03,0x3406111002c060b,0x801a231008c280d,0x344603118804c23,0xc46231008c4003,0xc2826130504603,0x802820018504065,0x240062001a404014,0x98ca03068980620,0x98060d018984c65,0x34066501994060d,0xc0690018340603,0x241a0d048341290,0x341a0d068241a0d,0x34120d030340c0d,0x34280d0684c1a09,0x180c0e068180c06,0x3620138784c0c06,0x340c0d030341a0d,0x340c0d068401a10,0x180c06068181a06,0x2c1408050200c06,0x28100b08820148d,0x20140b058281408,0x2c1a0d05828100a,0x1a220d030180c0d,0x6c261b09818160b,0x2c160b0682c1a0b,0x2c1a0d05834160b,0x180c0d030340c0b,0x34340d0982c0c0b,0x801a11068351a0d,0x341a0d06834400d,0x341a13068801a20,0xb41a11098442614,0x4e2613890342672,0x341a0d110344514,0x341a22068881a0d,0x442211088344422,0x68461311034440d,0x8c222611a341a23,0x804620018344603,0x3446030680c4623,0x8c10030080c1023,0xb40614130982601,0x4c22138a80c2672,0x24426030184d2211,0x24402030780c2613,0x984803068980607,0x98060d018984c24,0x4060d018044c0d,0xc48031200c1a26,0x1806070180c0603,0xc06910300c0e03,0x44060b018442291,0x341a0d0680c1611,0x341a0d06834200d,0x34260d068341a0d,0x181a0d068341a0d,0x449080d068341b11,0x341a0d8a8340e0d,0x341a0d068341a07,0x341a0d0684c1a0d,0x341a0d068341a0d,0x341a0d068341a0d,0x341a0d068341a0d,0x341a0d068341a0d,0x34260d068341a0d,0x4c26130984c2613,0x341a0d068341a13,0x10884422101a0d]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_7 : List (List Nat) := [[w34,w94,w126,w155,w170,w198,w212,w228],[w34,w56,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w189,w198,w212,w228],[w56,w94,w126,w155,w170,w189,w198,w212],[w8,w94,w126,w155,w170,w198,w212],[w94,w116,w126,w155,w189,w198,w212],[w51,w94,w126,w155,w189,w198,w212],[w94,w121,w126,w155,w189,w198,w212],[w94,w126,w155,w189,w198,w212,w228],[w5,w94,w126,w155,w189,w198,w212],[w56,w94,w126,w155,w189,w198,w212],[w94,w126,w155,w186,w189,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_7 : LevelN true n119_T 8 n119_d8_7 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 512 7 [0x1026260d08c4626,0x983f0f0f8980604,0x103604130984a03,0x1c060303c4cd026,0x98348e471984c26,0x100826008980208,0x984c260984c2626,0x44c010f87c4c91,0x98d095130981a26,0x1912213130981626,0x100a050d0301813,0x4c05100104c0804,0x1036040984c0e04,0x15229102c50f413,0x44c26040040208,0x352a95068044c26,0x6922913d02c1691,0x4c2605020100a1a,0x7c4c1313244f413,0x103e1f020542a1f,0x100815118100815,0x9406040200c080d,0x100404020100603,0x103e1f020080402,0x10081013010082d,0x10080402010080d,0xb408040f8103e04,0x85a04020180802,0x100804020100c04,0x105a030200c1e07,0x100c030103c0804,0x100807020080e03,0x81a02020600804,0x40040d010100458,0x80c02010480402,0x80a2d010080c02,0x1c0405030080407,0x100404010b40402,0x804042c1600402,0x8080c01008b004,0x80404038080802,0x100402020080802,0x1004020a0140405,0x80402010080802,0x1c0a02010100404,0x200605168080402,0xc10020080c0202,0x1c0407018b4040f,0x81a03068080203,0x180c060101c0401,0x180607090080c02,0x80c020580c1602,0x244609118240c06,0x80623048984609,0x84606118180602,0x985a020480c0609,0xc04060100c5a26,0xc0406030180c2d,0x8040316808062d,0x400426030980c03,0x180403010400603,0x180412010080c03,0xc0602030180402,0x6808090204c2602,0x6808040984c1297,0x25c341a4b8683497,0x100806030100806,0x1808970d25c3406,0x4c26140204c2606,0x122c06098102804,0x4e2e040904c0c13,0x4c2804098480813,0x180806098100813,0x102613020180806,0x1008060204c2718,0x502806020100c06,0x180804020102814,0x100c04030100c04,0x8012040494c4004,0x502004030180820,0x180810110500814,0x100c04030100c04,0x123519090100c13,0x1008c209848871b,0x3d028536a088a6cb,0x800c06020100c53,0x80a620030180804,0x110013400102653,0x180813020184204,0x4e3804098180c04,0x180c0402018091d,0x504406030100822,0x180804030102822,0x4780c04030100c04,0xac2402030100c04,0xac2612010685609,0x68342b0d0685613,0xac342b01008962b,0x48042b15808569d,0x82812090082612,0x47c5a12010502412,0x480c02032742402,0x4c2613090480443,0x2753a130381c0e13,0x824120904c2413,0x2742814010082812,0x274041209008289d,0x80402010093a02,0x100813010493a02,0x55ea140ab544815,0x1008200a8100815,0x804012100542415,0x4c1215100101204,0x104a25020102604,0x4c251c020100918,0x4808120204c2612,0x104814020105a12,0x9024240a0482804,0x502810020500810,0x105a12020100804,0x18082d020105a2d,0x10c0812030105a04,0x46c0806024800804,0x4c26130984c0c04,0x483413049201248,0x4c28130984c2412,0x4845a13098502613,0x600c06098602613,0x4c27239104c2606,0x6834480992026b2,0x603048240683448,0x12024480c0603448,0x4c26130984c241a,0x4c30180984c5a13,0x4c241309848251d,0x6028140c0602812,0x6024140a0482818,0x605a18090603018,0xac24020c10c3012,0x480820158480409,0x4804140904804b2,0x80c02090082012,0x180812010b40406,0x482402218100c02,0xadac59158100813,0xac04022c0adec14,0xac5602158100820,0x1c0804098102602,0x480404020100807,0x85a12098482404,0x82804021642802,0x80802020082412,0x8042d010082402,0xac122b048082404,0x85609048ac1209,0x480409158245612,0x185606158080406,0x8122b15848042b,0x482402168b45a2d,0x1c0e120104c242d,0x480406030180c07,0x48240209008242d,0x80c12010402414,0x80c06030180c02,0x480402080482412,0x180406030180406,0x180c06030080c06,0x180c02030080c02,0x180c02030082402,2]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_8 : List (List Nat) := [[w8,w94,w126,w155,w189,w198,w212],[w94,w126,w155,w189,w193,w198,w212],[w10,w94,w126,w155,w189,w198,w212],[w94,w126,w155,w170,w198,w212,w213],[w22,w94,w126,w155,w170,w198,w212,w228],[w22,w56,w94,w126,w155,w170,w198,w212],[w45,w94,w116,w126,w155,w198,w212],[w45,w94,w126,w155,w198,w205,w212],[w14,w45,w94,w126,w155,w198,w212],[w45,w51,w94,w126,w155,w198,w212],[w45,w94,w121,w126,w155,w198,w212],[w45,w94,w126,w155,w198,w212,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_8 : LevelN true n119_T 8 n119_d8_8 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 512 7 [0x81209048081209,0xb45a2d0104c5a09,0xb42802168b42402,0x180c12010400414,0x180406030180406,0x241209048180c02,0x181209048241209,0x180c06030180402,0xb40409048241202,0x180c2d030b45a2d,0xb45a2d010180c06,0x180c02010185a02,0x402010010180c06,0x180c06010180410,0x180406010480402,0xad8602030180406,0x3dd002b6b96856cc,0x48042b010080c2b,0x182402100ac122b,0x8562b010ac0c2b,0x1c0e072d201005a,0x82612920482402,0x4780c06030180c12,0x80406010482402,0x402414090480406,0x80c06030182402,0x180406010082412,0xa4a12030080c06,0x80402030080c06,0x180406090180402,0x82406030180c06,0x24b8092e0808606,0x10c86430990c4043,0x5100102d84c871b,0x180c060816c2880,0x480c06030180c06,0x334b8c4030180c06,0x171f0802e360b65c,0x180c06030180c06,0x200b612219702406,0x180c064c818b680,0x182443218480c06,0x180c06030180c06,0x180c060916d0012,0x480c06030180c06,0x101206030180c06,0x244c23048244604,0x100c03010080623,0x80403018084604,0x40408018040608,0x180403020980813,0x100804020940602,0x804130180c2602,0x1c04070183c0613,0x100806018080403,0x404020180c0426,0xc1a020080c1a03,0x80c02010080602,0x80c02038080c02,0x80603010180407,0x80c030580c0c02,0x7c081f03018040b,0x103e040f80c0604,0x100804022c80804,0x1c08040200c0607,0xc1a04020542a15,0x808040200c0804,0x100814010080404,0x10080202008080d,0x940402020600804,0x140802020080802,0x82402010140404,0x140402028100404,0x808022c0081a02,0x8040201050040d,0x1600402020080802,0x80402020080458,0x68081a0d0100404,0x18080603018082d,0xb428040a0500806,0x105a04020100804,0x68080d0204c262d,0x6826040204c1a13,0x10341a0d068341a,0x10341a0d0683404,0x4c1a040984c0c06,0x4c421302050080d,0x1c081309c980807,0x1826040204c0813,0x4c0813098100c04,0x502814020102804,0x100899022642814,0x18085e17810bc92,0x1792604420500806,0x10bc04020180804,0x1780807020180807,0x10082f4c8113204,0x24d082f491792692,0x2492406020104092,0x352406020340820,0x4c0893490bd242f,0x100c040304c0804,0x4c0813030840806,0x24c0c04020812604,0x24c0c04068102093,0x18081449851260d,0x180806022640c06,0x113206030100e06,0x180916168180807,0x103492068101a92,0x101a93030102606,0x100c0602051260d,0x1c0c06022640c07,0x105a2f020692404,0x24c08140a0100c06,0xb4080402010082d,0x24d2404020bc5a04,0x1124930d0bd241a,0x24d242f490bd2404,0x180806020102604,0x102604098182604,0x24c2893498100893,0x1c0804030100c14,0x100c04038104204,0x18082110010421a,0x844004108500806,0x104204020840804,0x343420022640821,0x180c04100801a04,0x801a04068502004,0x840e040984c0810,0x1026074c8840927,0x78281a0f0802604,0x68400402080401a,0x4c08130d0803420,0x4c08060204c0804,0x804004098102606,0x8028200a0800804,0x4a00899020853214,0x1c0e070381c0e07,0x1c240703c840e07,0x1c0e070381c0e07,0x1c0e070381c0e07,0x1c0e1a038340e07,0x68701a098e02613,0xe034380d068701a,0x1c0e070381c701a,0x1c1a070381c2607,0x180e07038500e07,0x1c0e074c81c0e07,0x4c26130984c2613,0x1c0e070384c0e13,0x1c0e140a0502807,0xc0e070381c0e07,0x9408251000c4a1a,0x9440031285006b2,0x9406030200c0803,0x180607018940603,0x1008131280c0e03,0x684a140d0944013,0xc06070d0100820,0x80060d018804007,0x1008130204c1a1a,0xc0e13038100804,0x800e070201c0813,0x1c0603038500804,0x5020030680c2020,0x8408040180c0e0d,0xc0c041080c0c03,0x2613]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_9 : List (List Nat) := [[w5,w45,w94,w126,w155,w198,w212],[w45,w56,w94,w126,w155,w198,w212],[w45,w94,w126,w155,w198,w206,w212],[w36,w45,w94,w126,w155,w198,w212],[w45,w94,w126,w155,w198,w212,w230],[w37,w45,w94,w126,w155,w198,w212],[w45,w94,w126,w155,w193,w198,w212],[w45,w94,w126,w155,w198,w212,w234],[w10,w45,w94,w126,w155,w198,w212],[w18,w45,w94,w126,w155,w198,w212],[w94,w116,w126,w155,w185,w198,w212],[w94,w126,w155,w185,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_9 : LevelN true n119_T 8 n119_d8_9 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 512 7 [0x4c26038f8b42603,0x1c0e1a09834060d,0x34060d0984c0607,0x1826130980c2813,0x4a84213098180729,0xc341a018942603,0x5006131684c5a1a,0xc5a03168500614,0x4c26030180c062d,0x68341a0d0682613,0xc0e1a0d068341a,0x4c26130984c0e03,0x4c06070384c2613,0x5028140a01c2607,0xc06070380c0607,0x1c08070201c0807,0x1c0807038100e04,0x1c0e040901c0807,0x1008040201c0e04,0x100e070201c0e04,0x800e07020340e07,0x340e07020940e04,0x100e040801c0e04,0x1c0e990201c0806,0xe07e04020fc2607,0x80703f0a0e07e20,0x1c0e07038e00804,0x1008040204c0813,0x4c0e070201c0e04,0x1c0e14020104007,0x1008070201c0e07,0x34080d178101a92,0x352604068340806,0x100e04020100804,0x34080d0201c080d,0x24d2404020bc1a04,0x112493068bd240d,0x101a0406a492404,0x2485e9217835240d,0x100804020340893,0x34080d0204c0804,0x24c0814020502804,0x24c1a93068100c0d,0x101a9306a4c1a0d,0x340806020181a06,0x1c0899068340807,0x24c1a0d06a4c0e0d,0x345e0d498345e07,0x342893068341a93,0x24c1a0d4984d260d,0x36569303834200d,0x341a0d1781d260d,0x352606068341a2f,0x24d260d06a4c1a0d,0x345e0d068341a0d,0x345e2f06a4c1a2f,0x345e2f49a4c5e93,0x51260d06a4c1a2f,0x5028140a0512693,0x181a9306a4c1a93,0x211268406a4c1a93,0x341a03068340693,0xc1a0d018501a0d,0xc1a030680c1a0d,0x3406070180c0603,0x341a0d0680c0e03,0x341a0d068341a0d,0xc0607068341a0d,0x34060d018341a07,0x501a0d068341a0d,0x1c0603038502814,0x341a030680c260d,0x340e0d068341a14,0x1c0e07038340607,0x2101a070180c0e07,0xc0c0d0680c1a03,0x1c0e070381c1a10,0x1c0e070381c0e07,0x340e070381c1c0d,0x1c0e140381c0f2c,0x1c0e0d0381c2607,0x1d08070381c0c07,0x1c0e070381c0e07,0x1c0e070901c0e07,0x1c0e070381c0e07,0x34700d0381c0e07,0xe01a0d1c0341a38,0x1c0e071c034700d,0x50280d068341a07,0x340e070381c2814,0x1c0e07038341a0d,0x1c0e070381c1a07,0x1c0e070381c0e07,0x1c0e070381c0c07,0x4b40e070381c0e07,0x1c0e070701c0e07,0x1c0e070381c0e07,0xe084421c1087042,0x340e07038e08484,0x1870990381c4007,0x21146070381c0e38,0x1e5c070381d4684,0x1932064c81c0e13,0x1c0e070381c4299,0x1c0e10038340e07,0x1c0e07420180c84,0x1c0e074c81c0e07,0x1c0e070381c0c07,0x10d42f019a92403,0x24c06844200c0c06,0xc060401810066a,0xc1c060380c0603,0x4bc0c6a0181c0606,0x248d49349010082f,0x24808044924d082f,0xc40920380c0607,0x11260d49018060d,0x1c0804020100884,0x180613020100603,0x100893980100c03,0x4126070180c0e93,0x1c1a930300c1a03,0x100e040300c0e06,0x1c06064c80c0e07,0xc0e031080d3203,0x81320d018353220,0x26442034ca642603,0x34060d420400613,0x1806070381c2099,0x844203108840606,0xc4284018180c06,0xd32030300c4221,0xe472391c80c0603,0x2647239422107239,0x1c060303a640c06,0x180c995221108a4,0x1908070180c0e99,0x1c0e030181d0806,0x100e06038180607,0x1c08070201c0807,0x1c0e040681c0e04,0x1c09310201c0820,0x101a07038102604,0x1c0c07020400e07,0x1c0807038100e07,0x1c0e040301c0807,0x1008040201c0e04,0x10082f038100e04,0xe1082f1c1b92638,0x1c0e071c0100892,0x100804420112607,0x1c0807940100806,0x1c0e93020112604,0x1c0e040381c0e07,0x101204098000e06,0x64080409824001a,0x18001a0d0643400,0x804000640804,0x180c040c868321a,0x26000a0002600,0x4c000e0304c0814,0x4c01320204c0006,0x100013020008604,0x180813020100c04,0x102613000180806,0xc00020000813,0x500014000000000,0x180806000100800,0x241204000100004,0x241209048241209,0x180c06030180c09,0x4c1209048240c06,0x180c06030502614,0x4c0c06030181c06,0x180c060310c2733,0x402810030180c06,0x180c06030180c14,0xc06030180c06]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_10 : List (List Nat) := [[w47,w94,w116,w126,w155,w198,w212],[w51,w94,w116,w126,w155,w170,w212],[w94,w116,w126,w155,w170,w198,w212,w227],[w94,w126,w155,w170,w198,w212,w227],[w4,w94,w126,w155,w170,w198,w212],[w94,w116,w126,w155,w170,w205,w212],[w94,w116,w126,w155,w170,w198,w212,w228],[w94,w126,w155,w172,w198,w212],[w14,w51,w94,w126,w155,w170,w212],[w51,w79,w94,w126,w155,w170,w198,w212],[w51,w94,w126,w155,w170,w198,w212,w219],[w94,w126,w155,w170,w198,w212,w219]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_10 : LevelN true n119_T 8 n119_d8_10 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 512 7 [0x180c040d0103204,0x102604030100806,0x100800000102800,0x4c002d020b40800,0x4c1a000d0101a04,0x68321a000640804,0x68000402000001a,0xc06020643419,0x50000d000340013,0x4d00807000842600,0x4c0800038102600,0xc040304c0800,0x4098102613,0x28000a0000000,0x640019000100004,0x180c04030180c00,0x800000000000,0x4c001b000840004,0x100813000680804,0x341a0c8680019,0x68321a0207c3e04,0x2600030180819,0x2604000500000,0x1000040e8002604,0x10080009810001d,0x4c0813098100813,0x5000040007c0004,0x4c3e040f8102800,0x64321a0d08c0804,0x4c08040c8100808,0x4c80804018104c04,0x8049a00c0804,0x10081301800261c,0x100804020100e04,0x100804020100804,0x1008040a0000800,0x100004000000004,0x8046040204c0000,0x8c06237c89846d9,0x8c4604020800629,0x20461a1180c3403,0x4c02230400c0203,0x122e04018104c04,0x700804020124c03,0x1808040980c0613,0xc0e040580c1e03,0x9808041000c5226,0xc02261300c0626,0x10060d13004060d,0xc06030180c0803,0x180607018180607,0x10081b0180c361c,0x1c081b0182c061b,0x446080004c2603,0x4c26130408c0200,0x1a00068000200,0x180c130181c0001,0x1c070980c0c00,0x4c361301acc3613,0x98461a0008c2623,0x6181180c001a,0x8c0603118003223,0x4c3003000984c00,0x30180004c0618,0x4c000e00c061c,0xc0000000000003,0xc00030c0004c00,0x6000030000c0603,0x201408020101008,0x20141a058280804,0x28081f0f810161a,0x28100a040280804,0x4c080b0582c1604,0x100806020101604,0x29427350304c0813,0x4c080b528102604,0x4c0804030100804,0x102604098182604,0x10080b0207c3e04,0x10081405850160b,0x183e040f8100804,0x8c0804098100c04,0x10320402020341a,0x100604130102604,0x104a03020126604,0x1008040180c0e04,0x1008048c010081b,0x10081c020100804,0x102800020000804,0x100004000100804,0x2c1408050200813,0x28100b048201409,0x20140b058281408,0x2c261405828100a,0x181c06030180c06,0x6c261b09818160b,0x2c160b0302c0c0b,0x2c0c1405850160b,0x180c06030180c0b,0x4d66c060202c0c0b,0x10340a020280c04,0x2c080b030102606,0x180804030100814,0x103a06020180c04,0x10160b02020080a,0x1008040202c0814,0x1008080d8103604,0x2c340805068160a,0x2014080207c3e04,0x10080409810160a,0x4c0813098100806,0x5016040f87c0804,0x643e040f810280b,0x32080c8000219,0x641019050644219,0x6432210c8b83208,0x200000180666e19,0x1019000640804,0x4c00190207c3e04,0x641000030103204,0x3680019020103208,0x8000190f87c0019,0x644020040640019,0x2032080c8641019,0x8430189b88c4621,0xc3018019804c26,0xc001b0e8003621,0x3e9b6070e8743a21,0x46432080c8203621,0x1008180d8604221,0x36210204c081d,0x7c4221020500014,0x843a00034e03e04,0x821108003a00,0x8d8a00000183a04,0x3ec4c236e18046ce,0x8c36030c08c0623,0x8c46030188c4618,0x44608018040608,0x4683003300984c60,0x6c30180dc9c0618,0x74361d01ce4061d,0x18360f0182c0607,0x604ca6018604c03,0x44c260180c4c26,0xc1a260080c1a03,0xc0603018600618,0xc0c03074e80e03,0x6c3a069d8180607,0x74301b0180e781d,0xc160359cf4361b,0x8436030e81c3013]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_11 : List (List Nat) := [[w2,w94,w126,w155,w170,w198,w212],[w51,w94,w126,w155,w170,w198,w212,w228],[w5,w51,w94,w126,w155,w170,w198,w212],[w51,w94,w126,w155,w170,w193,w212],[w18,w51,w94,w126,w155,w170,w212],[w94,w126,w155,w188,w198,w212],[w94,w121,w126,w155,w170,w198,w228],[w92,w94,w126,w155,w170,w198,w212,w228],[w0,w94,w126,w155,w170,w198,w212,w228],[w5,w94,w126,w155,w170,w198,w212,w228],[w5,w94,w126,w155,w170,w198,w228],[w94,w126,w155,w170,w192,w198,w212,w228]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_11 : LevelN true n119_T 8 n119_d8_11 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 512 7 [0x8c02000088c1000,0x2000d86c0808,0x1c000100034000d,0xe03030000c03,0x118c1b1080c3621,0x3f04c236e8004604,0x1000030f87c0600,0x46030188c0004,0x123604018004c04,0x740004020004203,0xc001f000100603,0x600000000000,0xc0600018100026,0x1000030e8000603,0x1008200208c081d,0x100803120104c04,0x4e40604020100803,0x1c08000781c0803,0x1036030002c0604,0x2008207eb780c04,0x123804020640804,0x740804020100804,0x820020100804,0x100804020500004,0x82102000081d,0x6c2604098180804,0x743a080c864101b,0x7c26040004c2800,0x4c00210204c3e06,0x104200098100c04,0x60301a1188c3404,0x6030030a0984c14,0x1c06030384c2603,0x47430130d068341a,0x7430130c04c2618,0x743a140a0740804,0x180c060c8009e00,0xc00000000000,0x1661d108000027,0x74421d00074001d,0x13d8e1d13874013c,0x3f8224f6f8009ecf,0x7400270313c4e00,0x13c9e27000809e4f,0x184e00088440027,0x743a001089c0d1e,0x744e000e84c3a1d,0x4e00030004e1d,0x74000011000001d,0x744e1d138004e00,0x184e271389c4e00,0x13c0c049f0180806,0x100806020809e04,0x2c080b030102604,0x184e04020100822,0x2c08080213c081d,0x10080b02044080b,0x74081d0e8100804,0x380164f020101027,0x209e0427844104f,0x1016272793c4e04,0x100806020100811,0x1808040e8104f28,0x104e0b0e89c080b,0x30120c0489c0827,0x1c1809048301209,0x300c0c0301c0c0c,0x4c2813038301807,0x380e06030180e14,0x3c1e07030180c06,0x180c07030180e07,0x1c0e0f0781c0c06,0x1c0e07038180e06,0x301807038180c07,0x68340c020102607,0x7c3e0406068340c,0x10340c020103404,0x3c0e130783c1804,0x100e0f038101e07,0x3c1e0f020100e0f,0x1008130204d4ea7,0x100813020102604,0x7c0807038100804,0x50280402050081f,0x100804020500804,0x100804020100804,0x8c08040980c0604,0x7c3e03118984624,0xc0e23020104003,0x1008011188c0e03,0x7c3e2311b844023,0x9406230180c4620,0x684020118200623,0x8c10230608c4623,0x4fc2a23118944023,0x8c0623118204623,0x980626018300803,0xc08030180c0603,0x406030d00c0604,0x8c06080188c4623,0xc0604018104a03,0x9806031300c0803,0xc06040180c0603,0x8c06230180c0604,0x9806260181c0e03,0xc0603a000c0603,0xc061b0200c0625,0xc06231188e821b,0xc26230180c4623,0x1c1e030203c060f,0x984c03018980e03,0xc0603018980603,0xc060f0180c0603,0x8c06180180c3604,0x98060f0783c4603,0xc06130180c4c03,0x4c2603098100613,0x1008130303c1e03,0x8c3426118683423,0x10081a0187c3e03,0x1026230180c4623,0xc08130200c0826,0x3c0804020100813,0x1028030f87c060f,0xc4c03018984c04,0xc0603018100604,0x7c4c150200c0604,0x410230f87c2a15,0x7c3e1f0f87c021f,0x83e020f8103e04,0xc061f018980402,0x98021f0807c0203,0x1c04070f87c1a1f,0x103e04a10a43e02,0x7c0e030181c3e1b,0xc3e0d0180a861f,0x7c3e290687c0544,0x7c4c0b]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_12 : List (List Nat) := [[w36,w94,w126,w155,w170,w198,w212,w228],[w94,w126,w155,w170,w198,w212,w228,w230],[w94,w126,w155,w170,w198,w212,w228,w231],[w38,w94,w126,w155,w170,w198,w212,w228],[w27,w94,w126,w155,w170,w198,w212,w228],[w94,w126,w155,w170,w198,w212,w228,w232],[w94,w126,w155,w170,w198,w212,w228,w233],[w31,w94,w126,w155,w170,w198,w212,w228],[w94,w126,w155,w170,w197,w198,w212,w228],[w94,w126,w155,w170,w197,w198,w212],[w2,w94,w126,w155,w170,w198,w212,w228],[w5,w94,w126,w155,w171,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_12 : LevelN true n119_T 8 n119_d8_12 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 512 7 [0x1008261008c4626,0xc3e1f018100813,0xe030181c4826,0xc000b018981a26,0x204caa058984c0d,0x9828140a0044c01,0x980826132ac4c26,0x980026058980004,0xc26130341a26,0x8c46261302c0026,0xc06230080c0623,0x1406050780c2823,0xc07450284c0a05,0xc0603135180a04,0xc4c05018400605,0xc06030180c0e0d,0xc06680180c0603,0xc06040180cd00b,0xc06100280c0603,0x40a030680c060d,0x8c46030188c4623,0x9406230180e8e03,0x100603018100604,0x1900626a300c0803,0xc06260680c4c03,0xc06030180c0603,0xc06040200c0604,0xc40030180c0604,0x984023118980203,0x7c06030184c0804,0x1cd00402098061f,0x2a802261301c0603,0x10080d130984026,0x2444c26130502814,0xc06263407c3e26,0x19006260680c4c26,0x984c68120984c0d,0x103e040f8984c11,0x7c081f020100804,0xc0e03018100804,0xc0806020000803,0x52408040300c0148,0x103204020202a15,0x80402020080804,0xc0803068000800,0x842040207c0804,0x800030100404,0xc4623118103004,0x7c0e030181c4603,0x80402018080e03,0xc08030181c0607,0xc0e260180c4c07,0xc06030187c0e03,0x806020380c0603,0xc06290180c0c03,0xc06040180c0e06,0x806070180c0603,0x1c0603030080606,0x8c46030188c4623,0x808030208c0603,0x1c0604010080403,0xc06261300c0626,0xc06030180c0826,0xc0606018080625,0xc06040200c0604,0xc5a030180c0604,0x10061f0187c0e03,0xc3e030f80c0803,0xc0604018100603,0x540e030180c0603,0xc08090180c2a15,0x4004020100c0404,0xc0604018900603,0x9406030300c0403,0x38806030200c0604,0x127e230201040ff,0x100804020103204,0x10081c020100804,0x4c04020900804,0x5280804019a00004,0x100804020940803,0x1006030380c0604,0xc08030182c0804,0x1036041080c001b,0x65c6000c81008c8,0x105219020020068,0x1004008101000,0x643800020100001,0x10006802000321b,0x180021020124004,0xe00058101e04,0x103821000103604,0x80014800081b,0x340001000340001,0xd000000000000,0x1842060201c001c,0xc00070840e04,0xa40829020000804,0x6c08070006c4200,0x6c0800038102600,0x8c0623018103600,0x9806260186c0803,0xc08030180c0603,0x8c460b0180e7203,0x1006041180c0623,0xc00030200c0603,0xc06030180c4c00,0xc08031080c0003,0x2446130180c061b,0x4824120d08c1203,0x9826030a0982603,0x4c060e1684c0614,0x4c0c03030182618,0x4e801301d329613,0x98461a0d08c2623,0x6806181180c461a,0x8c06031188c3023,0x4c3003098984c13,0x4c30180984c0618,0x4826120980c2412,0x604c14018604c03,0x6006260180c4c26,0x4806030180c3003,0x600603]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_13 : List (List Nat) := [[w94,w126,w155,w171,w198,w212],[w5,w94,w126,w155,w169,w198,w212],[w5,w94,w126,w155,w170,w199,w212],[w94,w126,w155,w170,w199,w212],[w5,w94,w126,w155,w170,w194,w198,w212],[w5,w94,w126,w155,w170,w194,w212],[w94,w126,w155,w170,w194,w198,w212],[w94,w126,w155,w170,w194,w212],[w5,w27,w94,w126,w155,w170,w198,w212],[w5,w94,w126,w155,w170,w198,w212,w232],[w56,w94,w126,w155,w170,w192,w198,w212],[w94,w114,w126,w155,w170,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_13 : LevelN true n119_T 8 n119_d8_13 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 512 7 [0x241209048241209,0x180c06030241209,0x241212030180c06,0x180c14098502612,0x180c06070180c06,0x180c1209d002406,0x480c06030180c06,0x180c06030482014,0x180c06030180c06,0x34060d1184c0606,0x4c06070381c3423,0xc28260680c1a26,0x4c2613018185a13,0x8426130980e9a99,0x4c46131284c074e,0x8c3426118683423,0x68461a018684603,0x9826070180c0e23,0xc26130980c2626,0x1c0e130984c2613,0x9806070981c2603,0x1c4c14130500614,0xb4062d0181c0603,0xc06070180c0603,0x28060a118200607,0x2c06a552a941023,0xc16260980c2826,0x1806060304c0613,0x6c2613a68b42603,0x4c46130d84c06b3,0x8c3426118683423,0x60461a018604603,0x9826230180c4623,0xc30130c00c2626,0x2954a130c0602613,0x9806a509a942603,0x984c18130500618,0x600618018980603,0xc06a50180c0603,0x390160a040281018,0x20140805844100a,0x28100a0582c140a,0x1816130a02c1408,0x2c0d29030180c06,0x2d4a130da940c0b,0x2c160b058181606,0x2c16065282c280b,0x2c0c06030180c06,0x7434190c84c1606,0x4c260009850001d,0x60422d098629618,0x6026130000c1618,0x68361309860061b,0x8c34230d08c341a,0x3c30070984c461a,0x4c3a130984c2613,0x504c14130503a13,0x600618018982826,0x1c06031680c5a03,0x7406030e81c0603,0x8c26030d08c2603,0x9826030e8743a1a,0x4c06141304c0614,0xc2603a60b42603,0x18361309d385a13,0x8c262309d042603,0xc461a1308c341a,0x8c34230d00c3423,0x984c131180c0623,0x4c06130984c0613,0xc3a1d0984c261d,0x504c030e84c3a13,0xc4c260a0982803,0xc5a031680c4c03,0x7406030e80c0603,0x65ca000c8683213,0x643019168020214,0x1019008641000,0x80321a0c8800001,0x32200c8743400,0x624418098002614,0x4c161803800422d,0x6c301300018000f,0x4c361d108002618,0x4001400060001d,0x1a00008001a00,0x500020000500020,0x600e000e8002800,0xb400060001c5a06,0x744200168603618,0x2613000605a18,0x1c301b0006c3607,0x6036000d8603a00,0x39840130d068261d,0x80342d0d408281a,0x683a1a10068401a,0x4c28130a04c3a20,0x6c3b2a1684e462d,0xb43a13a08744213,0x504014100504014,0xb4422d0e880281d,0x4f43a1d16d3c3a21,0x105a060000c3a21,0x180018098100750,0x402040643208,0x180418020001a0d,0x103000108105a02,0x100821000b40806,0x605a182408c4618,0x603065130983013,0x1200e030181c0603,0x80804010b43048,0xc30ac0c00c3003,0x9806020108c0623,0x80c020180c4c03,0x180c030181c0603,0xc0603a78600603,0x806060100c0e03,0x1c46230380c0606,0xc04030c01c0603,0xc06070181c0407,0x1c06030381c0607,0xc06030180c0618,0xc06070180c0e03,0x83e02040080202,0x400202010344c02,0x1c0405010080402,0x80e02028340402,0x858020580aa202,0x8b00701160b002,0x7c0e020f87c1802,0x83e02010100402,0x140404010140405,0x100402a90b00405,0x240a0201014041b,0x41a080f8043e08,0x34120d0687c3e09,0x343e1f06834120d,0x241a09068181a06,0x7c0213068343e0d,0x1c3e010f81c1a0d,0x7c021f030180c1f,0x2c3e06030380e13,0x7c0e130307c1606,0x7c26070f84c2753,0x183e1f0f8341a0d,0x7c0c130f8183e06,0x343e130f84c3e06,0x340c0d030343e1f,0x343e0d068501a14,0x180c1f0687c1a1f,0xc06]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_14 : List (List Nat) := [[w50,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w190,w212],[w17,w94,w126,w155,w170,w212],[w9,w94,w126,w155,w170,w198,w212],[w94,w119,w126,w155,w170,w198,w212],[w53,w94,w126,w155,w170,w198,w212],[w94,w126,w138,w155,w170,w198,w212],[w94,w108,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w212,w217],[w94,w123,w126,w155,w170,w198,w212],[w61,w94,w126,w155,w170,w198,w212],[w82,w126,w155,w170,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_14 : LevelN true n119_T 8 n119_d8_14 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 512 7 [0x240204008341004,0x340204068340808,0x502807020441a14,0x18080e038500801,0x180807020040c04,0x100c04058101604,0x1c2944020502807,0x34120d068100809,0x7c0c1f02034120d,0x241a04020181204,0x3408140a034120d,0x18080402034280d,0x102804030100c06,0x1028040a0100804,0x1808060f87c2804,0x34280d0a0340804,0x103e04020100804,0x341204030100c1f,0x241a0d048341a09,0x340c0d068341a0d,0x501a09068241a06,0x180c06068501a0d,0x500c06030195a0d,0x341a0d06d482942,0x401a10068181a06,0x181a06068181a0d,0x2c0c06030180c0d,0x18160605828160a,0x2c0c0b0582c160b,0x28100605818160d,0x24100a0482c1408,0x28100a04028100b,0x34160d0682c1408,0x6c28ae068180c06,0x2c1a0b0682c3614,0x181a0606834160d,0x80203008081003,0x51007540104c0608,0xc1a020080c2602,0x180407010040407,0x80c03038080202,0x3404060102c060b,0x241a230488c120d,0x80403118244c23,0xc04230308c0c03,0x984c1406808060d,0x1d40602030080614,0xc2802030180c06,0xc0402018082803,0x340602130184c06,0x80602018340403,0x80c02010180402,0x40808000080603,0x100808008001004,0x340805068000a,0x100800020201404,0x2c080a040281000,0x34000d00004000b,0x180c04038000200,0x380e13020180006,0x200058000c00,0x4c001b0201c0006,0x341a0d020000e04,0x4c0804030100800,0x4c000b0202c0800,0x10000d000102604,0x1a00000000000,0x18080002010000d,0x800020000c04,0x201001000041408,0x3400010002c1604,0x100e00008001a00,0x180007020180006,0xc00008001600,0x1c281b000502807,0x291a00050100808,0x103e1f020002808,0x201408000100800,0x1a0d06810000a,0x2804020180804,0x102800058101604,0x8000f8000814,0x340000030000014,0x100004020001a00,0x1000040007c081f,0x10100b040100808,0x2c16010582c0801,0x7c3e0405820160b,0x20100b020101604,0x10160b068101008,0x5008040202c160b,0x10080b020500804,0x2c0814020501604,0x4080b0582c0801,0x100c04058100e04,0x2c080b0202c0807,0x2c16040382c0204,0x103e1f0201c0814,0x2c160b02010160b,0x1008040202c160b,0x2c080b0f8103e04,0x2016010582c1604,0x2c100804020020b,0x20100b0402c160b,0x20160b0582c1008,0x2c1a0b058201008,0x4160b0582c1601,0x2c0c060582c0e0b,0x4160e0382c160b,0x2c160b0582c160b,0x1c160b05d541607,0x34160b0582c160b,0x2c161306abc26af,0x4c26130582c160b,0x2c160b0582c1613,0x2c160b0582c160b,0x2bc1aaf0682c160b,0x2046080582c160b,0x8c10261182c1623,0x2c460b018204603,0x2046230180c4623,0x2c02230580c0203,0x2c0e4b00182c4c26,0x2ac160b0582e5603,0x2c061305aac0603,0x2c4c03ab02c1603,0xc4c26058981603,0xc022605898060b,0x2c060b13004060b,0xc06030180c1603,0x1806070182c0607,0x2c160b0180c160b,0x1c16010182c060b,0x41a080282c1a03,0x4c1a13008141013,0x14340d068680a0d,0x681a1a068341a0d,0x341a050d0340a0d,0x1c0a0d028040a0d,0x182613038140205,0x380e13068180a06,0x4c16050584c2605,0x40a100281c0a11,0x341a0d068140e05,0x4c1a130984c1a05,0x51426050984c2613,0x340a0d028142613,0x140a05068141a05,0xb40a2d068b41a05,0x140a11088140a0d,0x202801028041a08,0x340a01028341a04,0x100e05008140e05,0x440a07020180a06,0x142804058141604,0x1c0a01028500a07,0x351a05068100814,0x103e1f02014280d,0x801a05068100820,0x141a0d068100a05,0x102804020500804,0x528c04028100804,0x1408050f8140a14,0x140a05028340a04,0x103e05020100804,0x301005088100a05,0x44100c140201808,0x301007040300e0c,0x200e0c0601c1808,0x50e44c038201a0d,0x1c2208040525807,0x1c100d0381c1e0f,0x3c1a07040201008,0x1300e080381c1e08,0x3c10070381c0e07,7]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_15 : List (List Nat) := [[w94,w126,w139,w155,w170,w198,w212],[w94,w107,w126,w155,w170,w198,w212],[w94,w120,w126,w155,w170,w198,w212],[w55,w94,w126,w155,w170,w198,w212],[w94,w126,w131,w155,w170,w198,w212],[w94,w113,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w212,w214],[w94,w124,w126,w155,w170,w198,w212],[w62,w94,w126,w155,w170,w198,w212],[w94,w126,w132,w155,w170,w198,w212],[w94,w112,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w204,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_15 : LevelN true n119_T 8 n119_d8_15 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 512 7 [0x101014060100814,0x2341a01060200801,0x7c3e04060501a0c,0x300e0c020104004,0x102807038100e0c,0x500804020341a0d,0x100804020500804,0x500e04078100e07,0x4080d068340801,0x100c04030100e04,0x2c080b020500807,0x3c1e040381c2204,0x103e1f02004080f,0x3c1a07068100814,0x1c0804020100807,0x4c080f0201c0e04,0x41808098041808,0x30340d0604c1813,0x1c1a0c03830340d,0x30180706068181a,0x3402130381c0e07,0x1c0e01098341a0d,0x1c0c13030182613,0x2c2613098380e13,0x3c02070884c1613,0x3426070383c1e0f,0x4c2607098341a0d,0x4c26130984c0e13,0x1c0e070783c0e07,0x34280d0a01c1a0d,0x1c5a070383c1a07,0x3c0e070381c0e2d,0x100204040200e0f,0x280804040041408,0x10160904028120b,0x280804050103e1f,0x2c1604050201408,0x101a1306810020b,0x180c060201c0801,0x101c07098100c04,0x1808070202c0806,0x1026130d8100e13,0x100804098101607,0x102604030100c06,0x102604058101604,0x2c081f0f8100813,0x5016140582c0804,0x103e04020100804,0x200804030100c1f,0x10100800810020a,0x101a1000810160b,0x380e2102004160d,0x1c0806030100c04,0x100e04058100c04,0x6c081b0d81c0806,0x2c1404020200e1b,0x7c080b048201409,0x20140402028081f,0x105a0405828100a,0x180806030180804,0x2c080b020104204,0x7c0804168105a04,0x2c16040202c081f,0x100806020401610,0x6c08060f8100c04,0x101204030100c1f,0x100204040241204,0x241209048041208,0x18081f0f8101209,0x241209048180804,0x105a04168180c04,0x180806030180804,0x10080403010bc04,0x42004168105a06,0x100204068401a04,0x100c04058180807,0x2c0806020380e5e,0x100e99038101604,0x7c080702562af48,0x400c0402018081f,0x100c04020402010,0x7c081f4c8100806,0x200804030100c06,0x2402040407c021f,0x241209048240804,0x18081f0f8101209,0x241209048180804,0x343e01020180c04,0x100e040087c1a04,0x4c080b020180c06,0x101604038101c07,0x5643e0702018080b,0x4c08130387c2604,0x180806030100804,0x100804030102604,0x7c0804098102606,0x500c0402018081f,0x100804020502814,0x1808060f8103e04,0x241223020101204,0x80403118244c23,0xc0423020100c03,0xc0203040080403,0x104c04080040408,0x10d403010180403,0x80603010100804,0x82603a400c2602,0x100c0301008075a,0x80403018084c04,0x340401018340601,0x80406018180403,0x180c020101804ac,0x1c040b012b00e02,0xc0c02030180c02,0x2c0606010080c03,0x180c02038080e03,0x1c10070081c0e07,0x24121f0f8241201,0x1c1209048241209,0x180c060301c0e07,0x180e070381c0e07,0x1c0e070681c0207,0x180e070381c0e01,0x1c1c070381c0e07,0x180e070382c0e07,0x1c0e070381c0e07,0x1c0e1f0987c2607,0x180e070381c0e06,0x1c0e070387c0c1f,0x180e070381c0e07,0x1c0e07038180c06,0x1c0e070381c0e07,0x1c08070381c0e07,0x101007008100207,0x101a07008100c07,0x380e07020040e07,0x1c0807038100e04,0x100e04058100e04,0x1c08070381c0806,0x240804048240e07,0x241209048241209,0x1008060201c0e04,0x105a070381c0e06,0x180e0602010082d,0x100804038100e04,0x100e07038100e04,0x1008060201c0e04,0x1008070381c0e06,0x1c0e040201c0806,0x100e040381c0e04,0xc1009060100809,0x241201060200601,0x7c3e0306024120c,0xc0e0c020100c03,0x105a07038100e03,0x180c060200c082d,0x1008041280c0c04,0x1c08030181c0e04,0xc1a100680c0210,0xc0c060181c0601,0x18080e038940606,0xc0c03058101603,0x1c060f0183c0607,0x1008060187c3e03,0x1806070180c0e06,0x180603030100604,0x1006030380c1e03,0xc101f0087c1003,0x24120c0f87c1201,0x7c3e0306024120c,0xc0e0c030300c03,0x406070381c0e03,0xc021f0680c1a1f,0x180606030180607,0x7c0c030701c2603,0x1c06060f82c060b,0x4c0e030780c1e03,0x180c1f0187c261f,0x183e060980c0c1f,0x1c0e030181c0e1f,0x180c060187c3e03,0x7c06070180c0e06,0x1c06030180c3e03,0x3008046501c0603,0x10190334031ce69,0x3008040d8103e1f,0x30100400810115b,0x10d207060300e01,0x100924020100868,0x6c08040206c092e,0x3c08070381c0e04,0x1a0081f0f8100e04,0x340801349a00804,0x3c1e07069a00204,0x1c0804020100807,0x5740e04035700c04,0x1c080702018080e,0x103604058103604,0x1c0e04078100e0b,0xe040783c1e04]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8_16 : List (List Nat) := [[w15,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w198,w207,w212],[w94,w125,w126,w155,w170,w198,w212],[w63,w94,w126,w155,w170,w198,w212],[w32,w94,w126,w155,w198,w212],[w94,w126,w130,w155,w170,w198,w212],[w94,w117,w126,w155,w170,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l8_16 : LevelN true n119_T 8 n119_d8_16 :=
  levelStep_fast (nl := 175) (nx := n119_x7) (hintWords 512 7 [0x4c020c008301013,0x4c02130381c0e08,0x1c0e0109834260d,0x1c0c18030182618,0x4c3013098380e13,0x2cc36130982c300b,0x1c1e0f0783c0e07,0x68340c098302607,0x60180706068340c,0x300e0c0c0303407,0x1c26130984c0e0c,0x4c2613038602618,0x1c3613098602618,0x600e070383c1e07,0x1c28180c0500e18,0x600e180381c1e0f,0x3c30070381c0e07,0x24120c048301207,0x18180606024120c,0x300e07030300e0c,0x182010080400e0c,0x180c06038180c06,0x180e0f0781ebc07,0x1c0c06038180c06,0x180c070383c1e07,0x1c0e07030180e07,0x100204040200e07,0x100808040041408,0x68100a0d02c1408,0x10140404028080b,0x101408050201404,0x4c1a040082c160b,0x18080702004080d,0x1c2604030100c06,0x1c080b02018080e,0x4c3604038700c04,0x4c28040581c0813,0x100806020100813,0x101604058100813,0x1008130986c081c,0x2c0804058101606,0x1008040e02c280b,0x100c06020180804,0x10020a040100806,0x10160b020201001,0x4160d020342201,0x100c040701ebe04,0x180807020180c06,0x100c04038101604,0x1c3a1b0206c3607,0x2c1408020101008,0x7c080b0882014e8,0x20140402028081f,0x44220405828100a,0x100806020100811,0x101604058100930,0x10081b0d86c081d,0x2c0804058103e1f,0x1008040e82c220b,0x740c1f0207c0804,0x281408030100c04,0x180c06b00180c08,0x2c1606058180c0b,0x281006030180c06,0x24100a0482c1408,0x28100a0582c140b,0x1816100802c1408,0x2b0361b56018160b,0x2c200b0582c160b,0x10100b0302c0cac,0x100204040201804,0x2018e9058041808,0x28081f0f8101811,0x1c180c038300804,0x1022040581c0e04,0x180806030180804,0x2c080b020126204,0x1c080f0201c0e04,0x101a1106810020b,0x1808060201c0801,0x101604030100e04,0x3c080703818080b,0x7c3e04038101e0f,0x3c0e0b020101604,0x100804020100e0b,0x100c040381c0807,0x301004008101008,0x68160c020101001,0x20180406068100c,0x300e0c020101404,0x41607038100e0c,0x1002040684c1a04,0x180806030180807,0x100c040701c2604,0x4c080b020181606,0x3c1e0f0201c0e06,0x1008130202c0e04,0x100c04030180c04,0x2c080b030100813,0x101e040381c2604,0x101604058180807,0x100e0b0781c1604,0x1c0807020100804,0x20180807]) n119_cfg n119_l7 n119_len7 rfl (by decide +kernel)
def n119_d8 : List (List Nat) := ((((n119_d8_0 ++ n119_d8_1) ++ (n119_d8_2 ++ n119_d8_3)) ++ ((n119_d8_4 ++ n119_d8_5) ++ (n119_d8_6 ++ n119_d8_7))) ++ (((n119_d8_8 ++ n119_d8_9) ++ (n119_d8_10 ++ n119_d8_11)) ++ ((n119_d8_12 ++ n119_d8_13) ++ (n119_d8_14 ++ (n119_d8_15 ++ n119_d8_16)))))
theorem n119_l8 : LevelN true n119_T 8 n119_d8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n119_l8_0 n119_l8_1) (LevelN_append n119_l8_2 n119_l8_3)) (LevelN_append (LevelN_append n119_l8_4 n119_l8_5) (LevelN_append n119_l8_6 n119_l8_7))) (LevelN_append (LevelN_append (LevelN_append n119_l8_8 n119_l8_9) (LevelN_append n119_l8_10 n119_l8_11)) (LevelN_append (LevelN_append n119_l8_12 n119_l8_13) (LevelN_append n119_l8_14 (LevelN_append n119_l8_15 n119_l8_16)))))
def n119_x8 := toC16 n119_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_len8 : 199 = n119_d8.length := by decide +kernel
def n119_d9_0 : List (List Nat) := [[w78,w94,w126,w155,w170,w198,w212],[w39,w94,w126,w155,w170,w198,w212],[w81,w94,w126,w170,w198,w212],[w33,w94,w126,w155,w170,w198,w212],[w33,w94,w126,w170,w198,w212],[w89,w94,w126,w155,w170,w198,w212],[w13,w94,w126,w155,w170,w198,w212],[w91,w94,w126,w155,w170,w198,w212],[w3,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w165,w170,w198,w212],[w34,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w189,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l9_0 : LevelN true n119_T 9 n119_d9_0 :=
  levelStep_fast (nl := 199) (nx := n119_x8) (hintWords 512 7 [0x201209048385008,0x401011040441010,0x216e06140241c08,0xa0100e070385a06,0x217008030200c08,0x3c5028042e4500f,0x241228040381209,0x3810085d0a01c08,0x38100e048201c08,0x241008040201009,0x4c10130a0201208,0x20260e168257609,0x217c135e84d7808,0x201008040501009,0x20102d0a0202808,0x217e09168245a09,0x24120e1402010c0,0x441011040401009,0x200c09070202008,0x181028040383406,0x681e08608200c08,0xa0100f0d0a010c2,0x38100e048241209,0x201208040381008,0x241008040201009,0x68101a100201208,0x20340e070258609,0x218c1a628698808,0x201008041241009,0x20100e140205008,0x218e09070241c09,0x128200e2503810c8,0x40124a048409410,0x128204a08128200e,0x241c095d0389410,0x241c0904824120e,0x3241c0e04838120e,0x381c09650241c09,0x345a0cf6733598cb,0x241c09070241cd2,0x5acd56a34c120e,0x21ae01088202010,0x20120900b600211,0x1c80206040180211,0x40c08030042208,0x4410d90083c1011,0x40208008201e01,0x24020900928200e,0x41001040041010,0x40208008200208,0xa00211068441a28,0x501c0d049c8120d,0x36c28da0a0441008,0x34120104834e401,0x440211040440211,0x4220d140042208,0x241008068441a28,0x44101104834120d,0x45b811071281c08,0x4422720482422dd,0x39be116f0442211,0x241209048241c09,0x38120e04844120e,0x381c09700241c09,0x395c8e37104422e1,0x241c09088241ce6,0x2822e808b9c120e,0x21d20a140200c06,0x441410043a81428,0x281c08080282208,0x24140e050181006,0xa010eb0503c1009,0x201408050201e0a,0x28100a07020140e,0x181406048281408,0x20140805020120a,0x19d806100204020,0x8414ed050801c21,0x18101b103bc40ee,0x20100a050202208,0x28140e030441011,0x6c0c210306c0c0e,0x2c1c0605028360a,0x3c40c0605bc00c06,0x2c0c0b0882c0c0b,0x181606030181610,0x1816060302c0c06,0x201e060302c3606,0x20140e05828100a,0x281408050201611,0x200c09050181606,0x2c402005828100a,0x181c06030180c06,0x6c40f20302c0c0b,0x2c0c0b0302c3620,0x4416110582c160b,0x180c060582c0c06,0x2c0c0b030180c06,0x3cc1e0f038381e0c,0x201e077a03c1e07,0x3c0e100403c0e11,0x1c1c070301c0c07,0x6c100603818100f,0x30100c0403c1e07,0x1c180e040301c08,0x30100c0401c100c,0x3c0e0f0603c120c,0x3d41207040804008,0x6c1008100380e09,0x2012070383c1e07,0x3c0e08040201007,0x1c12070401c0e08,0x1c1e080381c0e07,0x3d818280403c1e0c,0x3020087b8305008,0x381010060441011,0x201c0c030200c0c,0x3e01806040181828,0x30100c04024120c,0x38100c648a01c08,0x201808060201c0c,0x24180f06030100c,0x2040200403c120c,0x801c0e04be41220,0x3040fb063e81008,0x201008248201208,0x201c0c040a01808,0x30180e048301208,0x34400d0a0303608,0x341a11068351a0d,0x441a0906bf02228,0x341a0d07044120d,0x34400d10034400d,0x441a10250501a20,0x401a10080502014,0x5022147e8342872,0x441aff0a3f82811,0x34200d068341a11,0x341a10068401a10,0x441a06068181a72,0x340c20030342220,0x40040110683c4011,0x34200d080341e0d,0x442211088401a10,0x34120d04834220d,0x44220d080402628,0x36020608834220d,0x441a0e390441a06,0x440c0d810182211,0x410220f06c0c2211,0x681a1307844220d,0x34220d06a341a0d,0x801a20068341a0d,0x40260d10034400d,0xb41a1025050220d,0x4c2213828342672,0x341b0709c182611,0x401a10069c81a11,0x401a0d08034200d,0x44200d08034200d,0x241209048442211,0x181209048241209,0x240c06030180c09,0x180c06030181206,0x241206030180c09,0x18202d080b41209,0x181c06030180c0e,0x180c06030380c0e,0x400d0916c205a06,0x182006030180c06,0x400c06030180c10,0x402010030180c06,0x180c06030180c10,0x380c06030180c06,0x180c06070180c06,0x180c06030180c06,0x1a1406030181e06,0x6030180c06]) n119_cfg n119_l8 n119_len8 rfl (by decide +kernel)
def n119_d9_1 : List (List Nat) := [[w94,w126,w155,w189,w198,w212],[w22,w94,w126,w155,w170,w198,w212],[w45,w94,w126,w155,w198,w212],[w94,w116,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w205,w212],[w14,w94,w126,w155,w170,w198,w212],[w51,w94,w126,w155,w170,w198,w212],[w94,w121,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w212,w228],[w5,w94,w126,w155,w170,w198,w212],[w56,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w192,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l9_1 : LevelN true n119_T 9 n119_d9_1 :=
  levelStep_fast (nl := 199) (nx := n119_x8) (hintWords 512 7 [0x25941004b0c12bb,0x240c0604825c072,0x3e412f5048180cec,0x381c10391c82009,0x43a1b0c0301a160e,0x40200603042210f,0x1c82072081c80c06,0x4480d11030180c06,0x180c068a01a2606,0x181206030181206,0x182006030181c06,0x2c80c06030400c06,0x180c06030180c06,0x180d15030180c06,0x241209048241e06,0x180c09048241209,0x240c06030180c06,0x502614098241209,0x181c06030180c06,0x4e2c13030180c06,0x180c06030180d17,0x1828100a0400c06,0x180c06030180c06,0x381c0e030180c06,0x39640e070381c0e,0x381c0e070381c0e,0x381c0e070381c0e,0x381c0e070381c0e,0x381c0e070381c0e,0x27e0afd4f8381c0e,0x47a3b1c8dc6a3318,0x4893f214fc813f1f,0x4e4f2692c92469f,0x2426280d0243428,0x699620098683413,0x680c0616869c214,0x8034200d0180c20,0x502013030180c1a,0x3826100a0442611,0xb40c069481a5006,0x4d692b108381d2a,0x3c372e09cb6580f,0x42c0c130a04c2813,0x180d2f034605a06,0x6c273009cac4206,0x180c200a0180c2d,0x180c14100504014,0x6c0c2d030b40c06,0x28100a040183606,0x20161104029980b,0x2c16ed05028100a,0x2c0c0b140281406,0x28100a040241406,0x180c0605844220b,0x2c0d2f034640c06,0x6c0cb4030180c06,0x1816060586c361b,0x2c16060582c220b,0x441606058181610,0x2c16060882c220b,0x181606058180c06,0x2c0c06030180c06,0x2c0c0b0d8180c06,0x6c0c060583c0c06,0x2c120a0302c0c0b,0x2d6606030a01406,0x401606058441606,0x2e6206030180c0b,0x18160e030180c06,0x18161b030181606,0x2c1408050201e06,0x28100b0882014cd,0x20140b058281408,0x2c261405828100a,0x1a3406030180c06,0x4c0d32030181606,0x1816060586c261b,0x2c280b0582c160b,0x180c060582c0c14,0x841606058180c06,0xa26609108243c28,0x442210108180c06,0x181c21081882211,0x4ac420e108180c06,0x4d843359a03c36b3,0x1883cc40f2f01e1b,0x18421e7104422ce,0x3c80c06770844206,0x44c41b7d0783621,0x840d0c03084c411,0x4c80c06034ac431b,0x18421b9c4dc3606,0x1880c06310442206,0x180c11310443611,0x6c0c210306c0c06,0x3c0f3a0306c0d39,0x4c1e0714030120c,0x5018cf10030340c,0x800e200601c18e3,0x1c180c03830400c,0x441e0f03ad81e0f,0x1c1e070803c1e07,0x3c0e0603cec0c0f,0x1c0c0f0781c1c0e,0x4c1e0f0386c1e06,0x4e1a2d038502614,0x3c36130d84e3807,0x1c1e070783c1f3c,0x5040141001c4014,0x1c36070383c1e07,0x3c0e070381c0e1b,0x1904ac512af40e0f,0x944a25723684ad0,0x3c4a1b0dbbc4a25,0x244a289e83df625,0x419fc6404894513e,0x4744b16874204a64,0x3e780f9b86c3730,0x3c1e0f0783e813f,0x6c3664129928225,0x40c80f3250c1f42,0x942345081902344,0x3c4b4707d18361b,0x5241c25035201c25,0x52e940f0d86c1e06,0x4fc0c1b9b5300c1b,0x4c121a1404e80b6,0x4c1e0f078a03409,0x402811098442810,0x4e9c06a68b41c13,0x4b8260e0753c5a06,0x5480c13a881aa01b,0x4d6b409fd56a953,0x5034d11004c341a,0x8034200d0b434e5,0x3c401a07868401a,0x43c5a130a04c2813,0x4e0261b09c785a13,0x3d4e0fa04fc1e0f,0x8028200a080282d,0x6c5a0f100501e14,0x3c1e2dab83eac2d,0x24180f0383c361b,0x2d41e0f140301e07,0x3c1e070883c1e07,0x180e060383c0e10,0x1c0c0f0781c1c07,0x2f81e0f0386c1e06,0x36c18d2330318c0c,0x6c0e3f0601c18e6,0x1c180c03830360c,0x44212073341dfe66,0x6c361b0dc7c0f17,0x3d4e0f0783c1e07,0x6c361b0399ab007,0x6c0e070783c0e1b,0x1c0e070381c3607,0x34120d0481c1e0f,0x341a0906834120d,0x241a09068340c0d,0x18120d030340c0d,0x34120d048340c0d,0x342811068342014,0x5640c0e068180c06,0x1ab406030340c0d,0x56029410a0180c06,0x181a0606818200d,0x340c0d03018200d,0x180c0d068401a10,0x340c0d030340c0d,0x181b5b030180c06,0x180c0dae0180c06,0x181b5d030181a0f,0x30180c06]) n119_cfg n119_l8 n119_len8 rfl (by decide +kernel)
def n119_d9_2 : List (List Nat) := [[w94,w126,w155,w170,w198,w206,w212],[w36,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w212,w230],[w37,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w209,w212],[w27,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w198,w212,w232],[w29,w94,w126,w155,w170,w198,w212],[w94,w126,w155,w170,w193,w198,w212],[w94,w126,w155,w170,w198,w212,w234],[w10,w94,w126,w155,w170,w198,w212],[w18,w94,w126,w155,w170,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l9_2 : LevelN true n119_T 9 n119_d9_2 :=
  levelStep_fast (nl := 199) (nx := n119_x8) (hintWords 512 7 [0x291a0b050201408,0x28100a0402c2208,0x2c500a0502c160a,0x281009050181606,0x34160d0682c1408,0x2c0d20068180c06,0x2c0c0baf0180c0b,0x6c281b0a57c0c06,0x18200b0682c1a0b,0x18220b0302c0c0b,0x2c160d0682c1a0b,0x181606058181a06,0x2c0c0d030340c0d,0x181606058180c06,0x18161b03018160f,0x2c12080482c2208,0x441b60058441a28,0x441a060302ec20b,0x2ce40b030340c0b,0x36c40b078342010,0x34100d0403c1611,0x201611040211a0b,0x20160b04034100d,0x341a0b068201a08,0x4841a06390181a0b,0x5284140882c1614,0x40160d05834161b,0x3416060802c0c0b,0x340c0b058341a0b,0x2c220b088181a06,0x351a0d068a01a14,0x341a0d06834220d,0xa01a0f068441a11,0x441a09068a01a0d,0x34280d06850120d,0x44292206850e410,0x501e14a183c2214,0x5902811068441b63,0x401a10068341a0d,0x342010078401e0d,0x34200d0783c1a0f,0x1c81a0f068401a10,0x3c0c0d088340c0d,0x181a110883c2211,0x40201003044220d,0x1c1c09078301e07,0x3c0f651403c180f,0x36ce0f0781ecc0f,0x1c0c070781c220f,0x181e0f039c80e06,0x3c1e070883c0c07,0x311a0d060a01814,0x1c1a0c03830220d,0x301807060441811,0x400e14068342807,0x5022149181c2872,0x340e070783c0e11,0x1c1a10068400e0d,0x1c1e100783c1a0f,0x1c0e07038400e10,0x2014080383c1e07,0x2c120805024160a,0x2c160a050201408,0x18160605824140a,0x2c140805020120a,0x180c060302c2010,0x180c0b058181c06,0x5a40c06058181768,0x2c0c0b0d86c361b,0x40160b0582c1606,0x2c200b0302c0c0b,0x2c0c06030401610,0x180c06030180c06,0x1816060d8180c06,0x3c0c0b0302c0c06,0x180c0b0d8180c0b,0x240c06030240c06,0x180c06b50180c06,0x180c10030180d6b,0x180c06030182006,0x180d6c030180c06,0x241209048241e06,0x180c09048241209,0x240c06030180c06,0x402010080241209,0x181c06030180c06,0x6ead460d8180c06,0x180c06030180c06,0x180c10080402006,0x6c0c06030180c06,0x180c06030180c06,0x241209048241206,0x180c07048241209,0x240e06030180c07,0x180c060481c0e09,0x402010080240e06,0x181c07030180c07,0x1eaf47038180c06,0x1c0c060301ada07,0x180c07030180f6e,0x1c0e100801c0c06,0x400e06030180c10,0x1c0c06038180c07,0x1c0c070301c1e06,0x1c0e060301c0c06,0x180e06030180c06,0x241806038181c07,0x180c07048300c07,0x180f70030180f6f,0x1c20060301c2006,0x1c0c060301c0c06,0x241e06038180c06,0x24180904830120c,0x180e060601c1809,0x1c180c038300c0c,0x180c07080402010,0x180c06030380e06,0x180c070383c1e07,0x3c0e06030180c07,0x180e060301c0e0f,0x180e06038180e06,0x317e07030180e0f,0x39c220c6999c18c7,0x3c0e07030300e0c,0x6c1e0714030120c,0x1c180c038300c0c,0x44c0c07338442267,0x5c41e0f03c900e06,0x6c0c1b0781ee40f,0x1c1e0f03ce43606,0x3c1e07038180c07,0x18220f038401e11,0x1c0e0f0781c2206,0x380f73078180e0f,0x1c0c070301c1c0f,0x3c1e070381c0e06,0x3c0c06030180e1b,0x2014080301c1e0f,0x2c220805350160a,0x2c160a050201408,0xa0140a04028100a,0x2c120a0302c0c0b,0x180c060302c2211,0x3c0c0b0581a4a06,0x1817740303c361b,0x2c0c0bba8180c0b,0x44160b0582c1606,0x2c0c0b0802c1e0b,0x18160b030441606,0x180c06030180c06,0x180c0605818160e,0x180c0f0301aec06,0x6c0c060302c0c0b,0x2436090d8a03606,0x6c361b9706c361b,0x4422100d86c3736,0x181c1b0806c2211,0x3c1e1b0d8180c06,0x32072c0030180c0f,0xe5d01108b54d839,0x180c1b108180c21,0x44d80f0d86c1e1b,0x840d1403084d811,0x6c1e1b030183726,0x442206030841e1b,0x3c3611078440c06,0x6c0c0f030180c06,0x180c060303c1e06,0x180e09060180e0f,0x1eee060301c500c,0x44160603de00c06,0x1c0c070802c0c07,0x181606038180e06,0x201808078180e06,0x30220806358160c,0x2c180a038201807,0x441607060300e0c,0x1c0c060301c1611,0x4e80c0b0302c0d27,0x2c0c070383c1e07,0x3c0e0b0582c1607,0x1c0c070581c0e0b,0x1816060381c0e07,0x3c0c06]) n119_cfg n119_l8 n119_len8 rfl (by decide +kernel)
def n119_d9 : List (List Nat) := (n119_d9_0 ++ (n119_d9_1 ++ n119_d9_2))
theorem n119_l9 : LevelN true n119_T 9 n119_d9 := (LevelN_append n119_l9_0 (LevelN_append n119_l9_1 n119_l9_2))
def n119_x9 := toC16 n119_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_len9 : 36 = n119_d9.length := by decide +kernel
def n119_d10_0 : List (List Nat) := [[w94,w126,w155,w170,w198,w212]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_l10_0 : LevelN true n119_T 10 n119_d10_0 :=
  levelStep_fast (nl := 36) (nx := n119_x9) (hintWords 256 8 [0xb50eb44a0eb30eb2,0xeb70e0e0e0e0eb6,0xbb4a0eba0eb90eb8,0xc00ebfbebd0e4abc,0xc8c7c6c5c4c3c2c1,0xcb4aca4a0e4ac90e,0xcf0ece0ecd4acc4a,0xd5d4d3d2d10ed00e]) n119_cfg n119_l9 n119_len9 rfl (by decide +kernel)
def n119_d10 : List (List Nat) := n119_d10_0
theorem n119_l10 : LevelN true n119_T 10 n119_d10 := n119_l10_0
def n119_x10 := toC16 n119_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_len10 : 1 = n119_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n119_L : LowN true n119_R n119_T 11 :=
  lowSearch n119_B n119_l10 (by decide +kernel)


def raw : Nat := 5498050635182376968
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [14, 7]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n119_T) (V := 13) (p0 := 3) (p1 := 7) (p2 := 39) (p3 := 55)
    (by decide +kernel) (by decide +kernel) n119_B n119_L h hlt

end PEqualNP.Outside.V_meta_127746__k13

theorem PEqualNP.Outside.V_meta_127746__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5498050635182376968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5498050635182376968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127746__k13.upper, PEqualNP.Outside.V_meta_127746__k13.lower⟩
