import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127881__k13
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

def A : Nat := 0xff00
def B : Nat := 0xf000f00
def C : Nat := 0xf0f0f00
def D : Nat := 0xaaaaaaaa
def E : Nat := 0xcccccccc
def F : Nat := 0xf0f0f0f0
def G : Nat := 0xfaf0faf0
def H : Nat := 0xfafaf0f0
def I : Nat := 0xff00ff00
def J : Nat := 0xfff0f0f0
def K : Nat := 0xfff0fff0
def L : Nat := 0xffff0000
def M : Nat := 0xfffff0f0
def N : Nat := 0xffffff00
def O : Nat := 0xf0000000f00
def P : Nat := 0xf000f000f00
def Q : Nat := 0xf00f0f0fff0
def R : Nat := 0xaaaa0000aaaa
def S : Nat := 0xcccc0000cccc
def T : Nat := 0xcf000000cf00
def U : Nat := 0xf0f00000f0f0
def V : Nat := 0xf0f0f0f0f0f0
def X : Nat := 0xfcfc0000fcfc
def Y : Nat := 0xff000000cc00
def Z : Nat := 0xff000000ff00
def AA : Nat := 0xff00ff00ff00
def AB : Nat := 0xffaa0000ffaa
def AC : Nat := 0xffcc0000ffcc
def AD : Nat := 0xfff00000fff0
def AE : Nat := 0xffff00000000
def AF : Nat := 0xffff00000c0c
def AG : Nat := 0xffff0000cc00
def AH : Nat := 0xffff0000cccc
def AI : Nat := 0xffff0000f0f0
def AJ : Nat := 0xffff0000ff00
def AK : Nat := 0xaa00aa00aa00aa
def AL : Nat := 0xcc00cc00cc00cc
def AM : Nat := 0xcc00ccf0fcf0fc
def AN : Nat := 0xccf0fc00ccf0fc
def AO : Nat := 0xf000f000f000f0
def AP : Nat := 0xfc00fc00fc00fc
def AQ : Nat := 0xff000000ff0000
def AR : Nat := 0xff000000ff00f0
def AS : Nat := 0xff0000f0fff0f0
def AT : Nat := 0xff00f000ff00f0
def AU : Nat := 0xff00f0fffff0f0
def AV : Nat := 0xff00ff00000000
def AW : Nat := 0xff00ff00cc00cc
def AX : Nat := 0x300030003000300
def AY : Nat := 0x5000f0005000f00
def AZ : Nat := 0xa000a000a000a00
def BA : Nat := 0xa0a0a0a0a0a0a0a
def BB : Nat := 0xa0a0f000a0a0f00
def BC : Nat := 0xc000c000f000f00
def BD : Nat := 0xc000f000c000f00
def BE : Nat := 0xc0c0c0c0c0c0c0c
def BF : Nat := 0xf0000000f000000
def BG : Nat := 0xf0000000f000f00
def BH : Nat := 0xf000000fff0f0f0
def BI : Nat := 0xf000f0000000000
def BJ : Nat := 0xf000f0000000f00
def BK : Nat := 0xf000f000c000c00
def BL : Nat := 0xf000f000f000f00
def BM : Nat := 0xf000f00ff00ff00
def BN : Nat := 0xf000f00ffff0f00
def BO : Nat := 0xf00ff000f00ff00
def BP : Nat := 0xf00ffff0f000f00
def BQ : Nat := 0xf0a0f000f0a0f00
def BR : Nat := 0xf0c0f0c0f0c0f0c
def BS : Nat := 0xf0f00000f0f0000
def BT : Nat := 0xf0f00000f0f0f00
def BU : Nat := 0xf0f0c0c0f0f0c0c
def BV : Nat := 0xf0f0f000f0f0c00
def BW : Nat := 0xf0f0f000f0f0f00
def BX : Nat := 0xf0f0f0f00000000
def BY : Nat := 0xf0f0f0f0c0c0c0c
def BZ : Nat := 0xf0f0f0f0f000f00
def CA : Nat := 0xf0f0f0f0f0f0000
def CB : Nat := 0x2222222222222222
def CC : Nat := 0x22aa000032fa30f0
def CD : Nat := 0x22aa22aa22aa22aa
def CE : Nat := 0x3030303030303030
def CF : Nat := 0x30f030f030f030f0
def CG : Nat := 0x3300330033003300
def CH : Nat := 0x3322330033223300
def CI : Nat := 0x3322332233223322
def CJ : Nat := 0x3330333033303330
def CK : Nat := 0x3333000033330000
def CL : Nat := 0x3333303033333030
def CM : Nat := 0x3333330033333300
def CN : Nat := 0x3333333300000000
def CO : Nat := 0x33ff30f033ff30f0
def CP : Nat := 0x33ff33ff00000000
def CQ : Nat := 0x3f330f003f330f00
def CR : Nat := 0x3f333f330f000f00
def CS : Nat := 0x4444444444444444
def CT : Nat := 0x4444cccc4444cccc
def CU : Nat := 0x4c4c4c4c4c4c4c4c
def CV : Nat := 0x5050505050505050
def CW : Nat := 0x5050f0f05050f0f0
def CX : Nat := 0x5454545454545454
def CY : Nat := 0x5500550055005500
def CZ : Nat := 0x55005500ff00ff00
def DA : Nat := 0x5500ff005500ff00
def DB : Nat := 0x5555000055550000
def DC : Nat := 0x55550000ff55ff00
def DD : Nat := 0x5555444455554444
def DE : Nat := 0x5555505055555050
def DF : Nat := 0x5555550055555500
def DG : Nat := 0x5555555500000000
def DH : Nat := 0x5555555504040404
def DI : Nat := 0x5555555544444444
def DJ : Nat := 0x5555555555550000
def DK : Nat := 0x5555cccc5555cccc
def DL : Nat := 0x5555ff005555ff00
def DM : Nat := 0x5555ffff00000000
def DN : Nat := 0x5555ffff04040c0c
def DO : Nat := 0x5555ffff4444cccc
def DP : Nat := 0x5555ffff5050f0f0
def DQ : Nat := 0x5f005f005f005f00
def DR : Nat := 0x88880000c8c8c0c0
def DS : Nat := 0x88880000cccccccc
def DT : Nat := 0x8888888888888888
def DU : Nat := 0x88888888cccccccc
def DV : Nat := 0xa0a0a0a0a0a0a0a0
def DW : Nat := 0xa0aaa0aaa0aaa0aa
def DX : Nat := 0xa2a2a2a2a2a2a2a2
def DY : Nat := 0xa8a8a8a8a8a8a8a8
def DZ : Nat := 0xaa000000fa00f000
def EA : Nat := 0xaa00aa00aa00aa00
def EB : Nat := 0xaa00aa00ff00ff00
def EC : Nat := 0xaa00ff00aa00ff00
def ED : Nat := 0xaaaa0000aaaa0000
def EE : Nat := 0xaaaa0000aaaa2222
def EF : Nat := 0xaaaa0000aaaaa0a0
def EG : Nat := 0xaaaa0000aaaaa2a2
def EH : Nat := 0xaaaa0000aaaaaaaa
def EI : Nat := 0xaaaa0000afaa0f00
def EJ : Nat := 0xaaaa0000fafaf0f0
def EK : Nat := 0xaaaa0000ffaa0000
def EL : Nat := 0xaaaa0000ffaaff00
def EM : Nat := 0xaaaa00aaaaaa00aa
def EN : Nat := 0xaaaa00aafafaf0fa
def EO : Nat := 0xaaaa0a00aaaa0a00
def EP : Nat := 0xaaaa0a0aaaaa0a0a
def EQ : Nat := 0xaaaa0f00aaaa0f00
def ER : Nat := 0xaaaa2222aaaa2222
def ES : Nat := 0xaaaa8888aaaa8888
def ET : Nat := 0xaaaaa0a0aaaaa0a0
def EU : Nat := 0xaaaaa0aaaaaaa0aa
def EV : Nat := 0xaaaaaa00aaaaaa00
def EW : Nat := 0xaaaaaa00fafafaf0
def EX : Nat := 0xaaaaaaaa00000000
def EY : Nat := 0xaaaaaaaa00aa00aa
def EZ : Nat := 0xaaaaaaaa08080808
def FA : Nat := 0xaaaaaaaa0a0a0a0a
def FB : Nat := 0xaaaaaaaa88888888
def FC : Nat := 0xaaaaaaaaa0aaa0aa
def FD : Nat := 0xaaaaaaaaaaaa0000
def FE : Nat := 0xaaaaaaaaaaaaaaaa
def FF : Nat := 0xaaaaaaaafafafafa
def FG : Nat := 0xaaaaaaaaffaaffaa
def FH : Nat := 0xaaaaeeeeaaaaeeee
def FI : Nat := 0xaaaaf0f0aaaaf0f0
def FJ : Nat := 0xaaaafafaaaaafafa
def FK : Nat := 0xaaaaff00aaaaff00
def FL : Nat := 0xaaaaffaaaaaaffaa
def FM : Nat := 0xaaaaffffaaaa0000
def FN : Nat := 0xaaaaffffaaaaaaaa
def FO : Nat := 0xaf000f00af000f00
def FP : Nat := 0xaf00af00af00af00
def FQ : Nat := 0xafaa0f00afaa0f00
def FR : Nat := 0xafaf0000afaf0000
def FS : Nat := 0xb0b0b0b0b0b0b0b0
def FT : Nat := 0xc0c0c0c0c0c0c0c0
def FU : Nat := 0xc0f0c0f0c0f0c0f0
def FV : Nat := 0xcc00cc00cc00cc00
def FW : Nat := 0xcc00cc00cccccccc
def FX : Nat := 0xcc00cc00fcf0fcf0
def FY : Nat := 0xcc00cc00ff00ff00
def FZ : Nat := 0xcc00cf00cc00cf00
def GA : Nat := 0xcc00fcf0cc00fcf0
def GB : Nat := 0xcc00ff00cc00ff00
def GC : Nat := 0xcc0ccc0ccc0ccc0c
def GD : Nat := 0xcc88cc00cc88cc00
def GE : Nat := 0xcc88cc88cc88cc88
def GF : Nat := 0xcccc0000cccc0000
def GG : Nat := 0xcccc0000ccccc0c0
def GH : Nat := 0xcccc0000cccccccc
def GI : Nat := 0xcccc0000fcfcf0f0
def GJ : Nat := 0xccccc0c0ccccc0c0
def GK : Nat := 0xccccc0c0fffff0f0
def GM : Nat := 0xcccccc00cccccc00
def GN : Nat := 0xcccccccc00000000
def GO : Nat := 0xcccccccccccccccc
def GP : Nat := 0xccccffffcccccccc
def GQ : Nat := 0xccfcccfcccfcccfc
def GR : Nat := 0xccffccffcccccccc
def GS : Nat := 0xcf00cf00cf00cf00
def GT : Nat := 0xcfcccfcccfcccfcc
def GU : Nat := 0xdcdcdcdcdcdcdcdc
def GV : Nat := 0xdd00dd00dd00dd00
def GW : Nat := 0xdd55cc00dd55cc00
def GX : Nat := 0xddddddddcccccccc
def GY : Nat := 0xddddffffcccccccc
def GZ : Nat := 0xe0e0e0e0e0e0e0e0
def HA : Nat := 0xeaeaeaeaeaeaeaea
def HB : Nat := 0xee00ee00ee00ee00
def HC : Nat := 0xeeaacc00eeaacc00
def HD : Nat := 0xeeaaeeaaeeaaeeaa
def HE : Nat := 0xeeeecccceeeecccc
def HF : Nat := 0xeeeeeeeeeeeeeeee
def HG : Nat := 0xf000f000f000f000
def HH : Nat := 0xf000f000f0f0f0f0
def HI : Nat := 0xf000f000ff00ff00
def HJ : Nat := 0xf000ff00f000ff00
def HK : Nat := 0xf030f030f030f030
def HL : Nat := 0xf0f00000f0f00000
def HM : Nat := 0xf0f0f0f000000000
def HN : Nat := 0xf0f0f0f0f0f0f0f0
def HO : Nat := 0xf0f0f0f0fff0fff0
def HP : Nat := 0xf0f0f0f0fffff0f0
def HQ : Nat := 0xf0f0fcfcf0f0fcfc
def HR : Nat := 0xf0f0fff0f0f0fcf0
def HS : Nat := 0xf0f0fff0f0f0fff0
def HT : Nat := 0xf0f0fffff0f0f0f0
def HU : Nat := 0xf0faf0faf0faf0fa
def HV : Nat := 0xf0fcf0fcf0fcf0fc
def HW : Nat := 0xf0ff0000f0ff0000
def HX : Nat := 0xf0fff0f0f0fff0f0
def HY : Nat := 0xf0fff0ff00000000
def HZ : Nat := 0xf0fff0ff0f000f00
def IA : Nat := 0xf0fff0ffc0ccc0cc
def IB : Nat := 0xf0fff0fff0f0f0f0
def IC : Nat := 0xf2f2f2f2f2f2f2f2
def ID : Nat := 0xf3f0f3f0f3f0f3f0
def IE : Nat := 0xf3f3f0f0f3f3f0f0
def IF : Nat := 0xf3f3f3f300000000
def IG : Nat := 0xf3f3f3f3f0f0f0f0
def IH : Nat := 0xf5f5fffff0f0f0f0
def II : Nat := 0xfa00f000fa00f000
def IJ : Nat := 0xfa00fa00fa00fa00
def IK : Nat := 0xfaaaf000faaaf000
def IL : Nat := 0xfaf0faf0faf0faf0
def IM : Nat := 0xfafaf0f0fafaf0f0
def IN : Nat := 0xfafafafaf0f0f0f0
def IO : Nat := 0xfafafafafafafafa
def IP : Nat := 0xfc00fc00fc00fc00
def IQ : Nat := 0xfc54fc54fc54fc54
def IR : Nat := 0xfca8fca8fca8fca8
def IS : Nat := 0xfcccfcccfcccfccc
def IT : Nat := 0xfcf0fcf0fcf0fcf0
def IU : Nat := 0xfcfcf0f0fcfcf0f0
def IV : Nat := 0xfcfcfcfcf0f0f0f0
def IW : Nat := 0xfcfcfcfcfcfcfcfc
def IX : Nat := 0xff000000ff000000
def IY : Nat := 0xff000000ff000f00
def IZ : Nat := 0xff000000ff00f000
def JA : Nat := 0xff000000ff00ff00
def JB : Nat := 0xff000000fff0f0f0
def JC : Nat := 0xff000f00ff000f00
def JD : Nat := 0xff00cc00ff00cc00
def JE : Nat := 0xff00f000ff00f000
def JF : Nat := 0xff00f000fffff0f0
def JG : Nat := 0xff00ff0000000000
def JH : Nat := 0xff00ff0000000f00
def JI : Nat := 0xff00ff000000ff00
def JJ : Nat := 0xff00ff000f000f00
def JK : Nat := 0xff00ff00aa00aa00
def JL : Nat := 0xff00ff00cc00cc00
def JM : Nat := 0xff00ff00f000f000
def JN : Nat := 0xff00ff00ff000000
def JO : Nat := 0xff00ff00ff00f000
def JP : Nat := 0xff00ff00ff00ff00
def JQ : Nat := 0xff30ff30ff30ff30
def JR : Nat := 0xff33f030ff33f030
def JS : Nat := 0xff33ff00ff33ff00
def JT : Nat := 0xff33ff30ff33ff30
def JU : Nat := 0xff55ff00ff55ff00
def JV : Nat := 0xffaa0000ffaa0000
def JW : Nat := 0xffaaff00ffaaff00
def JX : Nat := 0xffaaffaaffaaffaa
def JY : Nat := 0xffccf0c0ffccf0c0
def JZ : Nat := 0xffccffccffccffcc
def KA : Nat := 0xfff0f0f0fff0f0f0
def KB : Nat := 0xfff0fcf0fff0fcf0
def KC : Nat := 0xfff0fff0f0f0f0f0
def KD : Nat := 0xfff0fff0fcf0fcf0
def KE : Nat := 0xfff0fff0fff0f0f0
def KF : Nat := 0xfff0fff0fff0fff0
def KG : Nat := 0xfffcfffcfffcfffc
def KH : Nat := 0xffff000000000000
def KI : Nat := 0xffff00000c0c0000
def KJ : Nat := 0xffff00000f0f0000
def KK : Nat := 0xffff0000cccc0000
def KL : Nat := 0xffff0000ffff0000
def KM : Nat := 0xffff0000fffff0f0
def KN : Nat := 0xffff0000ffffff00
def KO : Nat := 0xffff00ccffff00cc
def KP : Nat := 0xffff00f0ffff00f0
def KQ : Nat := 0xffff00ffffff0000
def KR : Nat := 0xffff0c0cffff0c0c
def KS : Nat := 0xffff0f000f000f00
def KT : Nat := 0xffff0f00cccc0c00
def KU : Nat := 0xffff0f00ffff0f00
def KV : Nat := 0xffff0f0fffff0000
def KW : Nat := 0xffff3030ffff3030
def KX : Nat := 0xffff3333ffff0000
def KY : Nat := 0xffff5050ffff5050
def KZ : Nat := 0xffffaaaaffffaaaa
def LA : Nat := 0xffffc0c0ffffc0c0
def LB : Nat := 0xffffcc00ffffcc00
def LC : Nat := 0xffffccccffff0000
def LD : Nat := 0xffffccccffffcccc
def LE : Nat := 0xffffcf00ffffcf00
def LF : Nat := 0xfffff000fffff000
def LG : Nat := 0xfffff0f000000000
def LH : Nat := 0xfffff0f0ccccc0c0
def LI : Nat := 0xfffff0f0f0f0f0f0
def LJ : Nat := 0xfffff0f0ff00f000
def LK : Nat := 0xfffff0f0ffff0000
def LL : Nat := 0xfffff0f0fffff0f0
def LM : Nat := 0xfffff0fcfffff0fc
def LN : Nat := 0xfffff0ffccccc0cc
def LO : Nat := 0xfffff0fffffff0f0
def LP : Nat := 0xfffffcf0fffffcf0
def LQ : Nat := 0xffffff000f0f0f00
def LR : Nat := 0xffffff00ffff0000
def LS : Nat := 0xffffff00ffffcc00
def LT : Nat := 0xffffff00ffffff00
def LU : Nat := 0xffffffff00000000
def LV : Nat := 0xffffffff0000cccc
def LW : Nat := 0xffffffff0000f0f0
def LX : Nat := 0xffffffff0000ff00
def LY : Nat := 0xffffffff00aa00aa
def LZ : Nat := 0xffffffff00cc00cc
def MA : Nat := 0xffffffff00f000f0
def MB : Nat := 0xffffffff00ff0000
def MC : Nat := 0xffffffff0c0c0c0c
def MD : Nat := 0xffffffff0f000f00
def ME : Nat := 0xffffffff0f0f0000
def MF : Nat := 0xffffffff5050f0f0
def MG : Nat := 0xffffffffa0a0a0a0
def MH : Nat := 0xffffffffaa00aa00
def MI : Nat := 0xffffffffaaaa0000
def MJ : Nat := 0xffffffffaaaaaaaa
def MK : Nat := 0xffffffffc0c0c0c0
def ML : Nat := 0xffffffffcc00cc00
def MM : Nat := 0xffffffffcccc0000
def MN : Nat := 0xffffffffcccccccc
def MO : Nat := 0xfffffffff000f000
def MP : Nat := 0xfffffffff0f00000
def MQ : Nat := 0xfffffffff0f0f0f0
def MR : Nat := 0xfffffffff0fcf0fc
def MS : Nat := 0xfffffffffaf0faf0
def MT : Nat := 0xfffffffffafaf0f0
def MU : Nat := 0xfffffffffcf0fcf0
def MV : Nat := 0xfffffffffcfcf0f0
def MW : Nat := 0xffffffffff000000
def MX : Nat := 0xffffffffff00ff00
def MY : Nat := 0xffffffffffff0000
def MZ : Nat := 0xfffffffffffff0f0
def n0_T : Nat := 0x1a1a1a1a1a1a1a1a
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,8,16]
def n0_QM : List Nat := [1,4,32,64,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 31 3 5 32 0x421 0x7fff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[FE,FS],[HA,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 2 = n0_d1.length := by decide +kernel
def n0_d2 := [[FE,HF,HN],[CS,FE,HN],[FE,FT,HN],[CE,FE,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 2) (nx := n0_x1) (hintWords 2 512 [2]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 4 = n0_d2.length := by decide +kernel
def n0_d3 := [[FE,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 4) (nx := n0_x2) (hintWords 4 256 [0xe4]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0x1e1e1e1e1e1e1e1e
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4,8,16]
def n1_QM : List Nat := [1,32,64,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 15 4 4 16 0x1111 0xffff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d1 := [[HF,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 1 = n1_d1.length := by decide +kernel
def n1_d2 := [[FE,HF,HN],[HF,HN],[CB,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 1) (nx := n1_x1) (hintWords 2 512 [0]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 3 = n1_d2.length := by decide +kernel
def n1_d3 := [[FE,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3 : LevelN true n1_T 3 n1_d3 :=
  levelStep_fast (nl := 3) (nx := n1_x2) (hintWords 8 170 [0x5458]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_x3 := toC16 n1_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len3 : 1 = n1_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 :=
  lowSearch n1_B n1_l3 (by decide +kernel)
def n2_T : Nat := 0x256025602560256
def n2_R : List Nat := [0,1,2,3]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_s0 : SliceProp true n2_R n2_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n2_B n0_B n0_L (by decide +kernel)
def n2_Z : List SliceD := [(0x3333,4,[0,3,2],false)]
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n2_s0
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,16,64,0x200]
def n2_QM : List Nat := [1,8,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := [0,1,2]
def n2_d4 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4 : LevelN true n2_T 4 n2_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n2_cfg (LevelN_nil true n2_T 3) rfl rfl (by decide +kernel)
def n2_x4 := toC16 n2_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len4 : 1 = n2_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 5 :=
  lowSearch n2_B n2_l4 (by decide +kernel)
def n3_T : Nat := 0x2c2c2c2c2c2c2c2c
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [4,8,32]
def n3_QM : List Nat := [1,2,16,64,0x80]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := []
def n3_d1 := [[GO,GZ],[GU,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l1 : LevelN true n3_T 1 n3_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n3_cfg (LevelN_nil true n3_T 0) rfl rfl (by decide +kernel)
def n3_x1 := toC16 n3_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len1 : 2 = n3_d1.length := by decide +kernel
def n3_d2 := [[GO,HF,HN],[CB,GO,HN],[DV,GO,HN],[CV,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2 : LevelN true n3_T 2 n3_d2 :=
  levelStep_fast (nl := 2) (nx := n3_x1) (hintWords 2 512 [2]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 4 = n3_d2.length := by decide +kernel
def n3_d3 := [[FE,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3 : LevelN true n3_T 3 n3_d3 :=
  levelStep_fast (nl := 4) (nx := n3_x2) (hintWords 4 256 [0xe4]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 1 = n3_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 :=
  lowSearch n3_B n3_l3 (by decide +kernel)
def n4_T : Nat := 0x2cc02cc02cc02cc
def n4_R : List Nat := [0,1,2,3]
def n4_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_s0 : SliceProp true n4_R n4_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n4_B n0_B n0_L (by decide +kernel)
def n4_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by
  simp only [n4_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n4_s0
def n4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [4,8,64,0x80,0x200]
def n4_QM : List Nat := [1,2,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := [0,1,2,3,4]
def n4_d4 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l4 : LevelN true n4_T 4 n4_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n4_cfg (LevelN_nil true n4_T 3) rfl rfl (by decide +kernel)
def n4_x4 := toC16 n4_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len4 : 1 = n4_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 5 :=
  lowSearch n4_B n4_l4 (by decide +kernel)
def n5_T : Nat := 0x246024602460246
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n5_B n0_B n0_L (by decide +kernel)
def n5_Z : List SliceD := [(0xf0f,4,[0,3,1],false)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n5_s0
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4,64,0x200]
def n5_QM : List Nat := [1,8,16,32,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [0,1,2,3,4]
def n5_d4 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8c0440]) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 1 = n5_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 :=
  lowSearch n5_B n5_l4 (by decide +kernel)
def n6_T : Nat := 0x6a6a6a6a6a6a6a6a
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,8,32,64]
def n6_QM : List Nat := [1,4,16,0x80]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := []
def n6_d1 := [[FE,FT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1 : LevelN true n6_T 1 n6_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 1 = n6_d1.length := by decide +kernel
def n6_d2 := [[FE,FT,GO],[FE,FT],[BE,FE,GO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2 : LevelN true n6_T 2 n6_d2 :=
  levelStep_fast (nl := 1) (nx := n6_x1) (hintWords 2 512 [0]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 3 = n6_d2.length := by decide +kernel
def n6_d3 := [[FE,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3 : LevelN true n6_T 3 n6_d3 :=
  levelStep_fast (nl := 3) (nx := n6_x2) (hintWords 8 170 [0x5458]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)
def n7_T : Nat := 0x7a807a807a807a8
def n7_R : List Nat := [0,1,2,3]
def n7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s0 : SliceProp true n7_R n7_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n7_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s1 : SliceProp true n7_R n7_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n7_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s2 : SliceProp true n7_R n7_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n7_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_s3 : SliceProp true n7_R n7_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n7_B n6_B n6_L (by decide +kernel)
def n7_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false)]
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n7_s0
  · exact n7_s1
  · exact n7_s2
  · exact n7_s3
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [8,32,0x80,0x100,0x200,0x400]
def n7_QM : List Nat := [1,2,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := [0,1,3,2]
def n7_d5 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l5 : LevelN true n7_T 5 n7_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff002005555004]) n7_cfg (LevelN_nil true n7_T 4) rfl rfl (by decide +kernel)
def n7_x5 := toC16 n7_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len5 : 1 = n7_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 6 :=
  lowSearch n7_B n7_l5 (by decide +kernel)
def n8_T : Nat := 0x1aaa1aaa1aaa1aaa
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n8_B n0_B n0_L (by decide +kernel)
def n8_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n8_s0
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[],[1,3,5,7,9,11,12],[0,2,4,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x1000]
def n8_QM : List Nat := [1,4,16,64,0x100,0x400,0x2000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [0,1,2,3,4]
def n8_d4 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4 : LevelN true n8_T 4 n8_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23011]) n8_cfg (LevelN_nil true n8_T 3) rfl rfl (by decide +kernel)
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 1 = n8_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 5 :=
  lowSearch n8_B n8_l4 (by decide +kernel)
def n9_T : Nat := 0x2828282828282828
def n9_R : List Nat := [0,1,2]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := []
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by simp [n9_Z]
def n9_C : List (Nat × List (Nat × Nat × Nat)) := []
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [8,32]
def n9_QM : List Nat := [1,2,4,16,64,0x80]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 0 0 63 2 6 64 65 0xfff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := []
def n9_d1 := [[DT,DV],[BA,CB]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l1 : LevelN true n9_T 1 n9_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n9_cfg (LevelN_nil true n9_T 0) rfl rfl (by decide +kernel)
def n9_x1 := toC16 n9_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len1 : 2 = n9_d1.length := by decide +kernel
def n9_d2 := [[DT,FE,HN],[BA,FE,GO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2 : LevelN true n9_T 2 n9_d2 :=
  levelStep_fast (nl := 2) (nx := n9_x1) (hintWords 2 512 [2]) n9_cfg n9_l1 n9_len1 rfl (by decide +kernel)
def n9_x2 := toC16 n9_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len2 : 2 = n9_d2.length := by decide +kernel
def n9_d3 := [[FE,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3 : LevelN true n9_T 3 n9_d3 :=
  levelStep_fast (nl := 2) (nx := n9_x2) (hintWords 4 256 [0x6c]) n9_cfg n9_l2 n9_len2 rfl (by decide +kernel)
def n9_x3 := toC16 n9_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len3 : 1 = n9_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 4 :=
  lowSearch n9_B n9_l3 (by decide +kernel)
def n10_T : Nat := 0x2e2e2e2e2e2e2e2e
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := []
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by simp [n10_Z]
def n10_C : List (Nat × List (Nat × Nat × Nat)) := []
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,4,8,32]
def n10_QM : List Nat := [1,16,64,0x80]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 15 4 4 16 0x1111 0xffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := []
def n10_d2 := [[FE,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2 : LevelN true n10_T 2 n10_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n10_cfg (LevelN_nil true n10_T 1) rfl rfl (by decide +kernel)
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 1 = n10_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 3 :=
  lowSearch n10_B n10_l2 (by decide +kernel)
def n11_T : Nat := 0x1aea1aea1aea1aea
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n11_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s1 : SliceProp true n11_R n11_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n11_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s2 : SliceProp true n11_R n11_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n11_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s3 : SliceProp true n11_R n11_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n11_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s4 : SliceProp true n11_R n11_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n11_B n0_B n0_L (by decide +kernel)
def n11_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n11_s0
  · exact n11_s1
  · exact n11_s2
  · exact n11_s3
  · exact n11_s4
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(1,[]),(0,[]),(3,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x1000]
def n11_QM : List Nat := [1,4,16,0x100,0x400,0x2000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := [1,4,0,2,3]
def n11_d5 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l5 : LevelN true n11_T 5 n11_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x92610418209092649120c2]) n11_cfg (LevelN_nil true n11_T 4) rfl rfl (by decide +kernel)
def n11_x5 := toC16 n11_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len5 : 1 = n11_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 6 :=
  lowSearch n11_B n11_l5 (by decide +kernel)
def n12_T : Nat := 0x6e6e6e6e6e6e6e6e
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,4,8,32,64]
def n12_QM : List Nat := [1,16,0x80]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 7 5 3 8 0x1249 0x7fff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := []
def n12_d1 := [[DX,GO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1 : LevelN true n12_T 1 n12_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 1 = n12_d1.length := by decide +kernel
def n12_d2 := [[DV,FE,GO],[BA,FE,GO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2 : LevelN true n12_T 2 n12_d2 :=
  levelStep_fast (nl := 1) (nx := n12_x1) (hintWords 2 512 [1]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 2 = n12_d2.length := by decide +kernel
def n12_d3 := [[FE,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3 : LevelN true n12_T 3 n12_d3 :=
  levelStep_fast (nl := 2) (nx := n12_x2) (hintWords 4 256 [0xe4]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)
def n13_T : Nat := 0xacacacacacacacac
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [4,8,32,0x80]
def n13_QM : List Nat := [1,2,16,64]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 15 4 4 16 0x1111 0xffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := []
def n13_d2 := [[FE,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2 : LevelN true n13_T 2 n13_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 1) rfl rfl (by decide +kernel)
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 1 = n13_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 3 :=
  lowSearch n13_B n13_l2 (by decide +kernel)
def n14_T : Nat := 0x1aba1aba1aba1aba
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n14_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n14_B n13_B n13_L (by decide +kernel)
def n14_Z : List SliceD := [(0x3333,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n14_s0
  · exact n14_s1
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,16,32,0x80,0x200,0x800,0x1000]
def n14_QM : List Nat := [1,4,64,0x100,0x400,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := [3,0,1,2]
def n14_d4 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4 : LevelN true n14_T 4 n14_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff90]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 1 = n14_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 5 :=
  lowSearch n14_B n14_l4 (by decide +kernel)
def n15_T : Nat := 0xefe0efe0efe0efe
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n15_B n10_B n10_L (by decide +kernel)
def n15_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n15_s0
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n15_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [0]
def n15_d3 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 1 = n15_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 :=
  lowSearch n15_B n15_l3 (by decide +kernel)
def n16_T : Nat := 0x2ee02ee02ee02ee0
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n16_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s1 : SliceProp true n16_R n16_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n16_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s2 : SliceProp true n16_R n16_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n16_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s3 : SliceProp true n16_R n16_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n16_B n10_B n10_L (by decide +kernel)
def n16_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n16_s0
  · exact n16_s1
  · exact n16_s2
  · exact n16_s3
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(1,[(0,0,2)]),(1,[(2,1,2),(2,0,3)]),(1,[(2,0,2)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[],[2]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x2000]
def n16_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0,2,3,1,5,4,6]
def n16_d3 := [[FE,FU,GO,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3 : LevelN true n16_T 3 n16_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [5]) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_x3 := toC16 n16_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
def n16_d4 := [[FE,FT,GO,HN,JP],[CE,FE,GO,HN,JP],[FE,GO,HG,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4 : LevelN true n16_T 4 n16_d4 :=
  levelStep_fast (nl := 1) (nx := n16_x3) (hintWords 16 128 [0x2683410]) n16_cfg n16_l3 n16_len3 rfl (by decide +kernel)
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 3 = n16_d4.length := by decide +kernel
def n16_d5 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5 : LevelN true n16_T 5 n16_d5 :=
  levelStep_fast (nl := 3) (nx := n16_x4) (hintWords 16 128 [0x2329b33a822703300220010000]) n16_cfg n16_l4 n16_len4 rfl (by decide +kernel)
def n16_x5 := toC16 n16_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len5 : 1 = n16_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 6 :=
  lowSearch n16_B n16_l5 (by decide +kernel)
def n17_T : Nat := 0xbcbcbcbcbcbcbcbc
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [4,8,16,32,0x80]
def n17_QM : List Nat := [1,2,64]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 7 5 3 8 0x1249 0x7fff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := []
def n17_d1 := [[CU,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l1 : LevelN true n17_T 1 n17_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n17_cfg (LevelN_nil true n17_T 0) rfl rfl (by decide +kernel)
def n17_x1 := toC16 n17_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len1 : 1 = n17_d1.length := by decide +kernel
def n17_d2 := [[DT,GO,HN],[CS,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2 : LevelN true n17_T 2 n17_d2 :=
  levelStep_fast (nl := 1) (nx := n17_x1) (hintWords 2 512 [1]) n17_cfg n17_l1 n17_len1 rfl (by decide +kernel)
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 2 = n17_d2.length := by decide +kernel
def n17_d3 := [[FE,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3 : LevelN true n17_T 3 n17_d3 :=
  levelStep_fast (nl := 2) (nx := n17_x2) (hintWords 4 256 [0xe4]) n17_cfg n17_l2 n17_len2 rfl (by decide +kernel)
def n17_x3 := toC16 n17_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len3 : 1 = n17_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 :=
  lowSearch n17_B n17_l3 (by decide +kernel)
def n18_T : Nat := 0xaef0aef0aef0aef0
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n18_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n18_B n17_B n17_L (by decide +kernel)
def n18_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n18_s0
  · exact n18_s1
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(0,0,2)]),(1,[(3,0,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[4,5,6,7,9,10,11,13,15],[0,1,2,3,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n18_QM : List Nat := [1,2,4,8,0x100,0x1000,0x4000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [0,1,2,3]
def n18_d4 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4 : LevelN true n18_T 4 n18_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x14e4]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 1 = n18_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 5 :=
  lowSearch n18_B n18_l4 (by decide +kernel)
def n19_T : Nat := 0x3dc03dc03dc03dc
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n19_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n19_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s2 : SliceProp true n19_R n19_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n19_B n0_B n0_L (by decide +kernel)
def n19_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n19_s0
  · exact n19_s1
  · exact n19_s2
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(1,[(0,1,2)]),(1,[(0,1,2),(1,0,3)]),(1,[(3,1,2)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [4,8,16,64,0x80,0x100,0x200]
def n19_QM : List Nat := [1,2,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0,1,2,4,3,5]
def n19_d3 := [[FE,HN,IS,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3 : LevelN true n19_T 3 n19_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 1 = n19_d3.length := by decide +kernel
def n19_d4 := [[FE,GO,HG,HN,JP],[FE,GO,HN,JP,KF],[AO,FE,GO,HN,JP],[BL,FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4 : LevelN true n19_T 4 n19_d4 :=
  levelStep_fast (nl := 1) (nx := n19_x3) (hintWords 8 170 [0xa80411cd0]) n19_cfg n19_l3 n19_len3 rfl (by decide +kernel)
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 4 = n19_d4.length := by decide +kernel
def n19_d5 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5 : LevelN true n19_T 5 n19_d5 :=
  levelStep_fast (nl := 4) (nx := n19_x4) (hintWords 16 128 [0x98761111111111020000000020010000]) n19_cfg n19_l4 n19_len4 rfl (by decide +kernel)
def n19_x5 := toC16 n19_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len5 : 1 = n19_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 6 :=
  lowSearch n19_B n19_l5 (by decide +kernel)
def n20_T : Nat := 0xaaecaaecaaecaaec
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def n20_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x4000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := []
def n20_d3 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3 : LevelN true n20_T 3 n20_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n20_cfg (LevelN_nil true n20_T 2) rfl rfl (by decide +kernel)
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)
def n21_T : Nat := 0x88f088f088f088f0
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n21_B n13_B n13_L (by decide +kernel)
def n21_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [16,32,64,0x80,0x800,0x8000]
def n21_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [0]
def n21_d3 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3 : LevelN true n21_T 3 n21_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 1 = n21_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 :=
  lowSearch n21_B n21_l3 (by decide +kernel)
def n22_T : Nat := 0x8bf08bf08bf08bf0
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n22_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s1 : SliceProp true n22_R n22_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n22_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s2 : SliceProp true n22_R n22_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n22_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s3 : SliceProp true n22_R n22_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n22_B n10_B n10_L (by decide +kernel)
def n22_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,3,[0,2,3],false),(0xff00,3,[2,1,0],true)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n22_s0
  · exact n22_s1
  · exact n22_s2
  · exact n22_s3
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[]),(1,[(0,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(1,[(0,0,2)]),(0,[(0,1,2),(1,0,3)]),(1,[(0,0,2),(2,1,3)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800,0x8000]
def n22_QM : List Nat := [1,2,4,8,0x400,0x1000,0x2000,0x4000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,2,1,3,8,9,6,7,4,5]
def n22_d3 := [[FE,GO,IT,JP],[CF,FE,GO,JP],[FE,FV,IT,JP],[CF,FE,FV,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3 : LevelN true n22_T 3 n22_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x9898]) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 4 = n22_d3.length := by decide +kernel
def n22_d4 := [[FE,FT,GO,HN,JP],[BE,FE,GO,HN,JP],[FE,FV,GO,HN,JP],[FE,FV,HN,JP],[CG,FE,HN,JP],[FE,GO,HG,HN,JP],[BL,FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 4) (nx := n22_x3) (hintWords 16 128 [0x11100000dc11760ba763254]) n22_cfg n22_l3 n22_len3 rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 7 = n22_d4.length := by decide +kernel
def n22_d5 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l5 : LevelN true n22_T 5 n22_d5 :=
  levelStep_fast (nl := 7) (nx := n22_x4) (hintWords 32 102 [0x2010bdc0081ac02c0a18821108421086200042]) n22_cfg n22_l4 n22_len4 rfl (by decide +kernel)
def n22_x5 := toC16 n22_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len5 : 1 = n22_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 6 :=
  lowSearch n22_B n22_l5 (by decide +kernel)
def n23_T : Nat := 0x88a088a088a088a0
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := []
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by simp [n23_Z]
def n23_C : List (Nat × List (Nat × Nat × Nat)) := []
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [32,0x80,0x800,0x8000]
def n23_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := []
def n23_d3 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3 : LevelN true n23_T 3 n23_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 1 = n23_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 4 :=
  lowSearch n23_B n23_l3 (by decide +kernel)
def n24_T : Nat := 0x88b888b888b888b8
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n24_B n10_B n10_L (by decide +kernel)
def n24_Z : List SliceD := [(0xf0f0,3,[3,1,0],true)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [8,16,32,0x80,0x800,0x8000]
def n24_QM : List Nat := [1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0]
def n24_d3 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l3 : LevelN true n24_T 3 n24_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n24_cfg (LevelN_nil true n24_T 2) rfl rfl (by decide +kernel)
def n24_x3 := toC16 n24_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len3 : 1 = n24_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 4 :=
  lowSearch n24_B n24_l3 (by decide +kernel)
def n25_T : Nat := 0x88b8ff0088b8ff00
def n25_R : List Nat := [0,1,2,3,4]
def n25_E : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,16,20),(3,0,8),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0x55555555,5,[2,3,1,4],false) :=
  mkSlice (w := 0) n25_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n25_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s2 : SliceProp true n25_R n25_T (0xc0c0c0c,3,[0,3,4],false) :=
  mkSlice (w := 2) n25_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s3 : SliceProp true n25_R n25_T (0xf0f0f0f,4,[0,1,3,4],false) :=
  mkSlice (w := 0) n25_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s4 : SliceProp true n25_R n25_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n25_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s5 : SliceProp true n25_R n25_T (0xff00ff,4,[4,0,2,1],false) :=
  mkSlice (w := 0) n25_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s6 : SliceProp true n25_R n25_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n25_B n24_B n24_L (by decide +kernel)
def n25_Z : List SliceD := [(0x55555555,5,[2,3,1,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xc0c0c0c,3,[0,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff,4,[4,0,2,1],false),(0xffff0000,4,[0,1,2,3],false)]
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
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(6,[]),(3,[]),(5,[]),(1,[]),(0,[]),(4,[]),(4,[(2,1,2)]),(4,[(0,1,3)]),(4,[(3,1,3)]),(4,[(3,2,3)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[8,9,10,11,12,13,14,15,19,20,21,23,27,31],[0,1,2,3,4,5,6,7,16,17,18,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def n25_QM : List Nat := [1,2,4,8,16,32,64,0x80,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 11 11 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [4,2,6,3,0,1,5,8,7,9,10]
def n25_d6 := [[FE,GO,HN,JP,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l6 : LevelN true n25_T 6 n25_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xa313662162362662901188370362060244115434432442440054]) n25_cfg (LevelN_nil true n25_T 5) rfl rfl (by decide +kernel)
def n25_x6 := toC16 n25_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len6 : 1 = n25_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 7 :=
  lowSearch n25_B n25_l6 (by decide +kernel)
def n26_T : Nat := 0x3ec03ec03ec03ec
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s0 : SliceProp true n26_R n26_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n26_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s1 : SliceProp true n26_R n26_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n26_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_s2 : SliceProp true n26_R n26_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n26_B n3_B n3_L (by decide +kernel)
def n26_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n26_s0
  · exact n26_s1
  · exact n26_s2
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,1,2)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,1,2)])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [4,8,32,64,0x80,0x100,0x200]
def n26_QM : List Nat := [1,2,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := [0,2,1,4,3,5]
def n26_d3 := [[FE,HN,IS,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3 : LevelN true n26_T 3 n26_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
def n26_d4 := [[FE,GO,HG,HN,JP],[FE,GO,HN,JP,KF],[AO,FE,GO,HN,JP],[BL,FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4 : LevelN true n26_T 4 n26_d4 :=
  levelStep_fast (nl := 1) (nx := n26_x3) (hintWords 8 170 [0xa09042cc1]) n26_cfg n26_l3 n26_len3 rfl (by decide +kernel)
def n26_x4 := toC16 n26_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len4 : 4 = n26_d4.length := by decide +kernel
def n26_d5 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5 : LevelN true n26_T 5 n26_d5 :=
  levelStep_fast (nl := 4) (nx := n26_x4) (hintWords 16 128 [0x98762222222222000100100000000100]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_x5 := toC16 n26_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len5 : 1 = n26_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 6 :=
  lowSearch n26_B n26_l5 (by decide +kernel)
def n27_T : Nat := 0x388038803880388
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n27_B n0_B n0_L (by decide +kernel)
def n27_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [8,0x80,0x100,0x200]
def n27_QM : List Nat := [1,2,4,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0,1,2,3,4]
def n27_d4 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4 : LevelN true n27_T 4 n27_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)
def n28_T : Nat := 0xfb3a0000fb3a0
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0x55555555,5,[3,4,1,2],false) :=
  mkSlice (w := 0) n28_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n28_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s2 : SliceProp true n28_R n28_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n28_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s3 : SliceProp true n28_R n28_T (0x5050505,4,[4,1,3],false) :=
  mkSlice (w := 0) n28_B n0_B n0_L (by decide +kernel)
def n28_Z : List SliceD := [(0x55555555,5,[3,4,1,2],false),(0x33333333,6,[0,3,2,4],false),(0xcccccccc,5,[0,2,3,4],false),(0x5050505,4,[4,1,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n28_s0
  · exact n28_s1
  · exact n28_s2
  · exact n28_s3
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(3,[]),(1,[(1,0,3)]),(1,[]),(1,[(0,1,3)]),(1,[(1,1,3)]),(1,[(2,1,3)]),(1,[(3,1,3)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[5,7,8,9,12,13,15,16,17,18,19],[0,1,2,3,4,6,10,11,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [32,0x80,0x100,0x200,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000]
def n28_QM : List Nat := [1,2,4,8,16,64,0x400,0x800,0x4000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 9 9 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,1,2,4,3,5,6,7,8]
def n28_d6 := [[FE,GO,HN,JP,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l6 : LevelN true n28_T 6 n28_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x876522222222040000000040000011131111112111110000]) n28_cfg (LevelN_nil true n28_T 5) rfl rfl (by decide +kernel)
def n28_x6 := toC16 n28_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len6 : 1 = n28_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 7 :=
  lowSearch n28_B n28_l6 (by decide +kernel)
def n29_T : Nat := 0x8a008a008a008a0
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n29_B n3_B n3_L (by decide +kernel)
def n29_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [32,0x80,0x800]
def n29_QM : List Nat := [1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0,1,2,3,4]
def n29_d4 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l4 : LevelN true n29_T 4 n29_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n29_cfg (LevelN_nil true n29_T 3) rfl rfl (by decide +kernel)
def n29_x4 := toC16 n29_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len4 : 1 = n29_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 5 :=
  lowSearch n29_B n29_l4 (by decide +kernel)
def n30_T : Nat := 0x2acc2acc2acc2acc
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n30_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n30_B n13_B n13_L (by decide +kernel)
def n30_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0xf0f,3,[0,1,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n30_s0
  · exact n30_s1
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(2,0,2)]),(0,[(2,1,2)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [4,8,64,0x80,0x200,0x800,0x2000]
def n30_QM : List Nat := [1,2,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [0,1,2,3]
def n30_d4 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4 : LevelN true n30_T 4 n30_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xc854]) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_x4 := toC16 n30_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len4 : 1 = n30_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 5 :=
  lowSearch n30_B n30_l4 (by decide +kernel)
def n31_T : Nat := 0x8fa08fa08fa08fa
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,16,32,64,0x80,0x800]
def n31_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := []
def n31_d3 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3 : LevelN true n31_T 3 n31_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 :=
  lowSearch n31_B n31_l3 (by decide +kernel)
def n32_T : Nat := 0x8a808a808a808a8
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [8,32,0x80,0x800]
def n32_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := []
def n32_d3 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3 : LevelN true n32_T 3 n32_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 :=
  lowSearch n32_B n32_l3 (by decide +kernel)
def n33_T : Nat := 0xacfcacfcacfcacfc
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n33_B n10_B n10_L (by decide +kernel)
def n33_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n33_s0
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [4,8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n33_QM : List Nat := [1,2,0x100,0x200,0x1000,0x4000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0]
def n33_d3 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l3 : LevelN true n33_T 3 n33_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n33_cfg (LevelN_nil true n33_T 2) rfl rfl (by decide +kernel)
def n33_x3 := toC16 n33_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len3 : 1 = n33_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 4 :=
  lowSearch n33_B n33_l3 (by decide +kernel)
def n34_T : Nat := 0xac00ac00ac00ac
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [4,8,32,0x80]
def n34_QM : List Nat := [1,2,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 4095 4 12 4096 0x1001001001 0xffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := []
def n34_d3 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3 : LevelN true n34_T 3 n34_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)
def n35_T : Nat := 0xaea0aea0aea0aea
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := []
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by simp [n35_Z]
def n35_C : List (Nat × List (Nat × Nat × Nat)) := []
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,8,32,64,0x80,0x200,0x800]
def n35_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := []
def n35_d3 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)
def n36_T : Nat := 0xacaeac00acaeac
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,9,25)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x33333333,4,[0,2,3,4],false) :=
  mkSlice (w := 0) n36_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xf0f0f0f,4,[1,0,3,4],false) :=
  mkSlice (w := 0) n36_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n36_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xffff0000,4,[0,1,2,3],false) :=
  mkSlice (w := 16) n36_B n34_B n34_L (by decide +kernel)
def n36_Z : List SliceD := [(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,4,[1,0,3,4],false),(0xff,3,[0,1,2],false),(0xffff0000,4,[0,1,2,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[2,3,5,7,9,10,11,13,15,18,19,21,23],[0,1,4,6,8,12,14,16,17,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [4,8,32,0x80,0x200,0x400,0x800,0x2000,0x8000,0x40000,0x80000,0x200000,0x800000]
def n36_QM : List Nat := [1,2,16,64,0x100,0x1000,0x4000,0x10000,0x20000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 4 4 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [0,1,2,3]
def n36_d5 := [[FE,GO,HN,JP,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5 : LevelN true n36_T 5 n36_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe4]) n36_cfg (LevelN_nil true n36_T 4) rfl rfl (by decide +kernel)
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 1 = n36_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 6 :=
  lowSearch n36_B n36_l5 (by decide +kernel)
def n37_T : Nat := 0xacecacecacecacec
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := []
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by simp [n37_Z]
def n37_C : List (Nat × List (Nat × Nat × Nat)) := []
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n37_QM : List Nat := [1,2,16,0x100,0x200,0x1000,0x4000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 0 0 127 9 7 128 0x102040810204081 0x7fffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := []
def n37_d3 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3 : LevelN true n37_T 3 n37_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)
def n38_T : Nat := 0x2ca02ca02ca02ca
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xaaaa,3,[3,2,1],true) :=
  mkSlice (w := 1) n38_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xff,3,[1,0,2],false) :=
  mkSlice (w := 0) n38_B n13_B n13_L (by decide +kernel)
def n38_Z : List SliceD := [(0xaaaa,3,[3,2,1],true),(0xff,3,[1,0,2],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n38_s0
  · exact n38_s1
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,64,0x80,0x200]
def n38_QM : List Nat := [1,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [0,1]
def n38_d3 := [[BA,GO,HN,JP],[AL,FE,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3 : LevelN true n38_T 3 n38_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 2 = n38_d3.length := by decide +kernel
def n38_d4 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4 : LevelN true n38_T 4 n38_d4 :=
  levelStep_fast (nl := 2) (nx := n38_x3) (hintWords 4 256 [0xd8]) n38_cfg n38_l3 n38_len3 rfl (by decide +kernel)
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)
def n39_T : Nat := 0x3d803d803d803d8
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n39_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n39_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n39_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n39_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s4 : SliceProp true n39_R n39_T (0xff,3,[1,2,0],false) :=
  mkSlice (w := 0) n39_B n13_B n13_L (by decide +kernel)
def n39_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[0,3,1],false),(0xff,3,[1,2,0],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
  · exact n39_s4
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(1,[]),(2,[]),(3,[]),(2,[(1,0,1)]),(3,[(1,0,1)]),(2,[(3,0,1)]),(3,[(2,0,1)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(0,[(3,1,2)]),(1,[(3,1,2)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[]],[3,4,6,7,8,9],[0,1,2,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [8,16,64,0x80,0x100,0x200]
def n39_QM : List Nat := [1,2,4,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 13 13 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,1,2,3,4,5,7,6,8,9,10,11,12]
def n39_d3 := [[GO,HN,IR,JP],[GO,HN,IQ,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3 : LevelN true n39_T 3 n39_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 2 = n39_d3.length := by decide +kernel
def n39_d4 := [[GO,HN,IW,JP,JX],[GO,HN,JP,JX,JZ],[GO,HN,JP,JX,KF],[AK,GO,HN,IW,JP],[AK,GO,HN,JP,JZ],[AK,GO,HN,JP,KF],[DY,GO,HN,IW,JP],[CX,GO,HN,IW,JP],[FE,HN,IW,JP,JZ],[FE,GO,IW,JP,KF],[FE,GO,HN,JP,KG],[AP,FE,GO,HN,JP],[BR,FE,GO,HN,JP],[FE,GO,HN,ID,JP],[CJ,FE,GO,HN,JP],[FE,GO,GT,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4 : LevelN true n39_T 4 n39_d4 :=
  levelStep_fast (nl := 2) (nx := n39_x3) (hintWords 16 128 [0x21210012e12d]) n39_cfg n39_l3 n39_len3 rfl (by decide +kernel)
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 16 = n39_d4.length := by decide +kernel
def n39_d5 := [[GO,HN,JP,JX],[AK,GO,HN,JP],[FE,GO,HN,IW,JP],[FE,GO,HN,JP,JZ],[CG,FE,GO,HN,JP],[FE,GO,HN,JP,KF],[BL,FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5 : LevelN true n39_T 5 n39_d5 :=
  levelStep_fast (nl := 16) (nx := n39_x4) (hintWords 32 102 [0x18f24b900000c031d4411062e062e0258631d48320c6383454104419854a4a408900078810781c4108421084210842108442108067804210842015c0315a5,0x4000006300020060e002100042000840000401363b8c961044193c03000005ac00203401802100042]) n39_cfg n39_l4 n39_len4 rfl (by decide +kernel)
def n39_x5 := toC16 n39_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len5 : 7 = n39_d5.length := by decide +kernel
def n39_d6 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6 : LevelN true n39_T 6 n39_d6 :=
  levelStep_fast (nl := 7) (nx := n39_x5) (hintWords 32 102 [0x2649122380c8378c4e0b4411044110441]) n39_cfg n39_l5 n39_len5 rfl (by decide +kernel)
def n39_x6 := toC16 n39_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len6 : 1 = n39_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 7 :=
  lowSearch n39_B n39_l6 (by decide +kernel)
def n40_T : Nat := 0x8f008f008f008f0
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n3_B n3_L (by decide +kernel)
def n40_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n40_s0
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [16,32,64,0x80,0x800]
def n40_QM : List Nat := [1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,1,2,3,4]
def n40_d4 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4 : LevelN true n40_T 4 n40_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n40_cfg (LevelN_nil true n40_T 3) rfl rfl (by decide +kernel)
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 1 = n40_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 5 :=
  lowSearch n40_B n40_l4 (by decide +kernel)
def n41_T : Nat := 0xfb380000fb380
def n41_R : List Nat := [0,1,2,3,4]
def n41_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x55555555,5,[3,4,1,2],false) :=
  mkSlice (w := 0) n41_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0xaaaaaaaa,7,[1,2,3,4],false) :=
  mkSlice (w := 1) n41_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0x11111111,4,[3,2,4],false) :=
  mkSlice (w := 0) n41_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s3 : SliceProp true n41_R n41_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n41_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s4 : SliceProp true n41_R n41_T (0x5050505,4,[4,1,3],false) :=
  mkSlice (w := 0) n41_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s5 : SliceProp true n41_R n41_T (0xff00ff,5,[0,1,4,2],false) :=
  mkSlice (w := 0) n41_B n40_B n40_L (by decide +kernel)
def n41_Z : List SliceD := [(0x55555555,5,[3,4,1,2],false),(0xaaaaaaaa,7,[1,2,3,4],false),(0x11111111,4,[3,2,4],false),(0xcccccccc,5,[0,2,3,4],false),(0x5050505,4,[4,1,3],false),(0xff00ff,5,[0,1,4,2],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
  · exact n41_s3
  · exact n41_s4
  · exact n41_s5
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(4,[]),(1,[]),(2,[]),(5,[]),(1,[(1,0,3)]),(1,[(2,0,3)]),(1,[(1,1,2)]),(1,[(1,1,3)]),(1,[(3,1,3)]),(1,[(1,2,3)]),(1,[(3,2,3)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[7,8,9,12,13,15,16,17,18,19],[0,1,2,3,4,5,6,10,11,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [0x80,0x100,0x200,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000]
def n41_QM : List Nat := [1,2,4,8,16,32,64,0x400,0x800,0x4000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 13 13 4194303 10 22 4194304 0x40000100000400001000004000010000040000100000400001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [3,0,1,4,2,5,6,7,8,9,10,11,12]
def n41_d7 := [[FE,GO,HN,JP,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7 : LevelN true n41_T 7 n41_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xc5b5a2925282074604040404043313315131321231340031]) n41_cfg (LevelN_nil true n41_T 6) rfl rfl (by decide +kernel)
def n41_x7 := toC16 n41_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len7 : 1 = n41_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 8 :=
  lowSearch n41_B n41_l7 (by decide +kernel)
def n42_T : Nat := 0x3e3e3e3e3e3e3e3e
def n42_R : List Nat := [0,1,2]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
def n42_Z : List SliceD := []
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by simp [n42_Z]
def n42_C : List (Nat × List (Nat × Nat × Nat)) := []
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,4,8,16,32]
def n42_QM : List Nat := [1,64,0x80]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 0 0 7 5 3 8 0x1249 0x7fff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := []
def n42_d1 := [[GO,IC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l1 : LevelN true n42_T 1 n42_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n42_cfg (LevelN_nil true n42_T 0) rfl rfl (by decide +kernel)
def n42_x1 := toC16 n42_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len1 : 1 = n42_d1.length := by decide +kernel
def n42_d2 := [[GO,HF,HN],[BA,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l2 : LevelN true n42_T 2 n42_d2 :=
  levelStep_fast (nl := 1) (nx := n42_x1) (hintWords 2 512 [1]) n42_cfg n42_l1 n42_len1 rfl (by decide +kernel)
def n42_x2 := toC16 n42_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len2 : 2 = n42_d2.length := by decide +kernel
def n42_d3 := [[FE,GO,HN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l3 : LevelN true n42_T 3 n42_d3 :=
  levelStep_fast (nl := 2) (nx := n42_x2) (hintWords 4 256 [0x6c]) n42_cfg n42_l2 n42_len2 rfl (by decide +kernel)
def n42_x3 := toC16 n42_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len3 : 1 = n42_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 4 :=
  lowSearch n42_B n42_l3 (by decide +kernel)
def n43_T : Nat := 0x3cec3cec3cec3cec
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n43_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n43_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s2 : SliceProp true n43_R n43_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n43_B n42_B n42_L (by decide +kernel)
def n43_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n43_s0
  · exact n43_s1
  · exact n43_s2
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n43_QM : List Nat := [1,2,16,0x100,0x200,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [0,2,1,4,3,5]
def n43_d3 := [[FE,GO,HK,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3 : LevelN true n43_T 3 n43_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n43_cfg (LevelN_nil true n43_T 2) rfl rfl (by decide +kernel)
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 1 = n43_d3.length := by decide +kernel
def n43_d4 := [[FE,FV,GO,HN,JP],[FE,GO,HN,JP,JZ],[AL,FE,GO,HN,JP],[CG,FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 1) (nx := n43_x3) (hintWords 8 170 [0x22e4410c8]) n43_cfg n43_l3 n43_len3 rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 4 = n43_d4.length := by decide +kernel
def n43_d5 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5 : LevelN true n43_T 5 n43_d5 :=
  levelStep_fast (nl := 4) (nx := n43_x4) (hintWords 16 128 [0x22222298762222010000000020010000]) n43_cfg n43_l4 n43_len4 rfl (by decide +kernel)
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 1 = n43_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 6 :=
  lowSearch n43_B n43_l5 (by decide +kernel)
def n44_T : Nat := 0xbfc0bfc0bfc0bfc
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n44_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s1 : SliceProp true n44_R n44_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n44_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s2 : SliceProp true n44_R n44_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n44_B n17_B n17_L (by decide +kernel)
def n44_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n44_s0
  · exact n44_s1
  · exact n44_s2
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(1,0,2)]),(1,[(2,0,2),(1,1,3)]),(1,[(2,0,2)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x800]
def n44_QM : List Nat := [1,2,0x400,0x1000,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [0,2,1,4,3,5]
def n44_d3 := [[FE,GO,HV,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3 : LevelN true n44_T 3 n44_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n44_cfg (LevelN_nil true n44_T 2) rfl rfl (by decide +kernel)
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 1 = n44_d3.length := by decide +kernel
def n44_d4 := [[FE,FV,GO,HN,JP],[FE,GO,HN,JP,JZ],[AL,FE,GO,HN,JP],[CG,FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4 : LevelN true n44_T 4 n44_d4 :=
  levelStep_fast (nl := 1) (nx := n44_x3) (hintWords 8 170 [0x22ac402c1]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 4 = n44_d4.length := by decide +kernel
def n44_d5 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5 : LevelN true n44_T 5 n44_d5 :=
  levelStep_fast (nl := 4) (nx := n44_x4) (hintWords 16 128 [0x22229876222222000010010000000010]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 1 = n44_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 6 :=
  lowSearch n44_B n44_l5 (by decide +kernel)
def n45_T : Nat := 0xacf0acf0acf0acf0
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n45_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n45_B n13_B n13_L (by decide +kernel)
def n45_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xff00,3,[0,1,2],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n45_s0
  · exact n45_s1
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(3,0,1)]),(1,[]),(0,[])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[4,5,6,7,10,11,13,15],[0,1,2,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def n45_QM : List Nat := [1,2,4,8,0x100,0x200,0x1000,0x4000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [2,3,0,1]
def n45_d4 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xafa4]) n45_cfg (LevelN_nil true n45_T 3) rfl rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 1 = n45_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 5 :=
  lowSearch n45_B n45_l4 (by decide +kernel)
def n46_T : Nat := 0xbf00bf00bf00bf0
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n46_B n0_B n0_L (by decide +kernel)
def n46_Z : List SliceD := [(0x5555,4,[2,1,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n46_s0
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[4,5,6,7,8,9,11],[0,1,2,3,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x800]
def n46_QM : List Nat := [1,2,4,8,0x400,0x1000,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [0,1,2,3,4]
def n46_d4 := [[FE,GO,HN,JP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4 : LevelN true n46_T 4 n46_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n46_cfg (LevelN_nil true n46_T 3) rfl rfl (by decide +kernel)
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 1 = n46_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 5 :=
  lowSearch n46_B n46_l4 (by decide +kernel)
def n47_T : Nat := 0xbbbf0c00bbbf0c0
def n47_R : List Nat := [0,1,2,3,4]
def n47_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,4,12),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x55555555,6,[2,3,1,4],false) :=
  mkSlice (w := 0) n47_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0xaaaaaaaa,6,[1,4,2,3],false) :=
  mkSlice (w := 1) n47_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0x11111111,4,[4,2,3],false) :=
  mkSlice (w := 0) n47_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n47_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s4 : SliceProp true n47_R n47_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n47_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s5 : SliceProp true n47_R n47_T (0xff00ff,5,[0,2,4,1],false) :=
  mkSlice (w := 0) n47_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s6 : SliceProp true n47_R n47_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n47_B n46_B n46_L (by decide +kernel)
def n47_Z : List SliceD := [(0x55555555,6,[2,3,1,4],false),(0xaaaaaaaa,6,[1,4,2,3],false),(0x11111111,4,[4,2,3],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff,5,[0,2,4,1],false),(0xff00ff00,5,[0,1,2,4],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
  · exact n47_s4
  · exact n47_s5
  · exact n47_s6
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(5,[]),(6,[]),(1,[]),(2,[]),(4,[])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[6,7,12,13,14,15,16,17,19,20,21,23,24,25,27],[0,1,2,3,4,5,8,9,10,11,18,22,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [64,0x80,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x80000,0x100000,0x200000,0x800000,0x1000000,0x2000000,0x8000000]
def n47_QM : List Nat := [1,2,4,8,16,32,0x100,0x200,0x400,0x800,0x40000,0x400000,0x4000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 7 7 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [1,0,2,3,6,5,4]
def n47_d7 := [[FE,GO,HN,JP,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l7 : LevelN true n47_T 7 n47_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1a6b6d966f21450c2145849253689261009]) n47_cfg (LevelN_nil true n47_T 6) rfl rfl (by decide +kernel)
def n47_x7 := toC16 n47_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len7 : 1 = n47_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 8 :=
  lowSearch n47_B n47_l7 (by decide +kernel)
def n48_T : Nat := 0xac0aa000ac0aa
def n48_R : List Nat := [0,1,2,3,4]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,1,9),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0xaaaaaaaa,4,[4,3,2,1],true) :=
  mkSlice (w := 1) n48_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n48_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0xf0f0f0f0,4,[1,0,3,4],false) :=
  mkSlice (w := 4) n48_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xffff,4,[1,2,0,3],false) :=
  mkSlice (w := 0) n48_B n21_B n21_L (by decide +kernel)
def n48_Z : List SliceD := [(0xaaaaaaaa,4,[4,3,2,1],true),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f0,4,[1,0,3,4],false),(0xffff,4,[1,2,0,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
  · exact n48_s3
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(2,[]),(1,[]),(3,[])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[],[1,3,5,7,14,15,17,19],[0,2,4,6,8,9,10,11,12,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,8,32,0x80,0x4000,0x8000,0x20000,0x80000]
def n48_QM : List Nat := [1,4,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 5 5 16777215 8 24 16777216 0x1000001000001000001000001000001000001000001 0xffffffffffffffffffffffffffffffffffffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [2,3,4,0,1]
def n48_d5 := [[FE,GO,HN,JP,KL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5 : LevelN true n48_T 5 n48_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1291b488]) n48_cfg (LevelN_nil true n48_T 4) rfl rfl (by decide +kernel)
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 1 = n48_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 6 :=
  lowSearch n48_B n48_l5 (by decide +kernel)
def n49_T : Nat := 0x22aa0f0030f83cf0
def n49_R : List Nat := [0,1,2,3,4,5]
def n49_E : List (Nat × Nat × Nat) := [(0,18,19),(1,8,10),(2,0,4),(3,2,10),(4,3,19),(5,4,36)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0x3333333333333333,7,[0,4,3,2,5],false) :=
  mkSlice (w := 0) n49_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xcccccccccccccccc,7,[0,5,4,2,3],false) :=
  mkSlice (w := 2) n49_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0x555500005555,6,[3,1,5,2],false) :=
  mkSlice (w := 0) n49_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0xffff0000ffff0000,6,[0,2,5,1,3],false) :=
  mkSlice (w := 16) n49_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s4 : SliceProp true n49_R n49_T (0x1111111111111111,5,[3,2,4,5],false) :=
  mkSlice (w := 0) n49_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s5 : SliceProp true n49_R n49_T (0x2222222222222222,5,[4,3,2,5],false) :=
  mkSlice (w := 1) n49_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s6 : SliceProp true n49_R n49_T (0x4444444444444444,5,[2,3,5,4],false) :=
  mkSlice (w := 2) n49_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s7 : SliceProp true n49_R n49_T (0x8888888888888888,6,[5,4,2,3],false) :=
  mkSlice (w := 3) n49_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s8 : SliceProp true n49_R n49_T (0xa0a0a0a0a0a0a0a,6,[5,1,3,4],false) :=
  mkSlice (w := 1) n49_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s9 : SliceProp true n49_R n49_T (0xaa00aa00aa00aa,4,[4,2,1,5],false) :=
  mkSlice (w := 1) n49_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s10 : SliceProp true n49_R n49_T (0x5500550055005500,5,[2,1,5,4],false) :=
  mkSlice (w := 8) n49_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s11 : SliceProp true n49_R n49_T (0xaaaa0000aaaa,6,[3,1,5,2],false) :=
  mkSlice (w := 1) n49_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s12 : SliceProp true n49_R n49_T (0xaaaa0000aaaa0000,4,[2,5,1,3],false) :=
  mkSlice (w := 17) n49_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s13 : SliceProp true n49_R n49_T (0x55555555,5,[2,4,1,3],false) :=
  mkSlice (w := 0) n49_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s14 : SliceProp true n49_R n49_T (0xaaaaaaaa,6,[2,4,1,3],false) :=
  mkSlice (w := 1) n49_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s15 : SliceProp true n49_R n49_T (0xaaaaaaaa00000000,5,[4,2,3,1],false) :=
  mkSlice (w := 33) n49_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s16 : SliceProp true n49_R n49_T (0x303030303030303,4,[5,0,3,4],false) :=
  mkSlice (w := 0) n49_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s17 : SliceProp true n49_R n49_T (0xc0c0c0c,4,[0,3,4],false) :=
  mkSlice (w := 2) n49_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s18 : SliceProp true n49_R n49_T (0xcc33cc33cc33cc33,8,[0,5,4,2,1],false) :=
  mkEqSlice (src := 1) (dst := 3) n49_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s19 : SliceProp true n49_R n49_T (0x33003300330033,4,[0,4,2,5],false) :=
  mkSlice (w := 0) n49_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s20 : SliceProp true n49_R n49_T (0x3300330033003300,6,[0,4,2,5],false) :=
  mkSlice (w := 8) n49_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s21 : SliceProp true n49_R n49_T (0x111100001111,4,[3,2,5],false) :=
  mkSlice (w := 0) n49_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s22 : SliceProp true n49_R n49_T (0x444400004444,4,[3,5,2],false) :=
  mkSlice (w := 2) n49_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s23 : SliceProp true n49_R n49_T (0x33000000330000,3,[0,2,5],false) :=
  mkSlice (w := 16) n49_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s24 : SliceProp true n49_R n49_T (0xcccccccc,6,[0,2,4,3],false) :=
  mkSlice (w := 2) n49_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s25 : SliceProp true n49_R n49_T (0x3333333300000000,4,[0,4,3,2],false) :=
  mkSlice (w := 32) n49_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s26 : SliceProp true n49_R n49_T (0xcccccccc00000000,5,[0,4,2,3],false) :=
  mkSlice (w := 34) n49_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s27 : SliceProp true n49_R n49_T (0xf000f000f000f00,4,[5,0,1,4],false) :=
  mkSlice (w := 8) n49_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s28 : SliceProp true n49_R n49_T (0xf0f00f0ff0f00f0f,8,[0,5,3,1,2],false) :=
  mkEqSlice (src := 2) (dst := 4) n49_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s29 : SliceProp true n49_R n49_T (0xf0f00000f0f0000,4,[0,5,1,3],false) :=
  mkSlice (w := 16) n49_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s30 : SliceProp true n49_R n49_T (0xf0f0f0f,5,[1,0,3,4],false) :=
  mkSlice (w := 0) n49_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s31 : SliceProp true n49_R n49_T (0xf0f0f0f00000000,5,[0,3,1,4],false) :=
  mkSlice (w := 32) n49_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s32 : SliceProp true n49_R n49_T (0xff0000ffff0000ff,6,[2,0,3,5,1],false) :=
  mkEqSlice (src := 3) (dst := 4) n49_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s33 : SliceProp true n49_R n49_T (0x550000005500,4,[1,5,2],false) :=
  mkSlice (w := 8) n49_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s34 : SliceProp true n49_R n49_T (0xff000000ff000000,4,[0,2,5,1],false) :=
  mkSlice (w := 24) n49_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s35 : SliceProp true n49_R n49_T (0x55005500,4,[2,4,1],false) :=
  mkSlice (w := 8) n49_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s36 : SliceProp true n49_R n49_T (0xff00ff0000000000,4,[1,2,4,0],true) :=
  mkSlice (w := 40) n49_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s37 : SliceProp true n49_R n49_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n49_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s38 : SliceProp true n49_R n49_T (0xffff0000,4,[2,0,1,3],false) :=
  mkSlice (w := 16) n49_B n35_B n35_L (by decide +kernel)
def n49_Z : List SliceD := [(0x3333333333333333,7,[0,4,3,2,5],false),(0xcccccccccccccccc,7,[0,5,4,2,3],false),(0x555500005555,6,[3,1,5,2],false),(0xffff0000ffff0000,6,[0,2,5,1,3],false),(0x1111111111111111,5,[3,2,4,5],false),(0x2222222222222222,5,[4,3,2,5],false),(0x4444444444444444,5,[2,3,5,4],false),(0x8888888888888888,6,[5,4,2,3],false),(0xa0a0a0a0a0a0a0a,6,[5,1,3,4],false),(0xaa00aa00aa00aa,4,[4,2,1,5],false),(0x5500550055005500,5,[2,1,5,4],false),(0xaaaa0000aaaa,6,[3,1,5,2],false),(0xaaaa0000aaaa0000,4,[2,5,1,3],false),(0x55555555,5,[2,4,1,3],false),(0xaaaaaaaa,6,[2,4,1,3],false),(0xaaaaaaaa00000000,5,[4,2,3,1],false),(0x303030303030303,4,[5,0,3,4],false),(0xc0c0c0c,4,[0,3,4],false),(0xcc33cc33cc33cc33,8,[0,5,4,2,1],false),(0x33003300330033,4,[0,4,2,5],false),(0x3300330033003300,6,[0,4,2,5],false),(0x111100001111,4,[3,2,5],false),(0x444400004444,4,[3,5,2],false),(0x33000000330000,3,[0,2,5],false),(0xcccccccc,6,[0,2,4,3],false),(0x3333333300000000,4,[0,4,3,2],false),(0xcccccccc00000000,5,[0,4,2,3],false),(0xf000f000f000f00,4,[5,0,1,4],false),(0xf0f00f0ff0f00f0f,8,[0,5,3,1,2],false),(0xf0f00000f0f0000,4,[0,5,1,3],false),(0xf0f0f0f,5,[1,0,3,4],false),(0xf0f0f0f00000000,5,[0,3,1,4],false),(0xff0000ffff0000ff,6,[2,0,3,5,1],false),(0x550000005500,4,[1,5,2],false),(0xff000000ff000000,4,[0,2,5,1],false),(0x55005500,4,[2,4,1],false),(0xff00ff0000000000,4,[1,2,4,0],true),(0x5555,4,[2,1,3],false),(0xffff0000,4,[2,0,1,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n49_s0
  · exact n49_s1
  · exact n49_s2
  · exact n49_s3
  · exact n49_s4
  · exact n49_s5
  · exact n49_s6
  · exact n49_s7
  · exact n49_s8
  · exact n49_s9
  · exact n49_s10
  · exact n49_s11
  · exact n49_s12
  · exact n49_s13
  · exact n49_s14
  · exact n49_s15
  · exact n49_s16
  · exact n49_s17
  · exact n49_s18
  · exact n49_s19
  · exact n49_s20
  · exact n49_s21
  · exact n49_s22
  · exact n49_s23
  · exact n49_s24
  · exact n49_s25
  · exact n49_s26
  · exact n49_s27
  · exact n49_s28
  · exact n49_s29
  · exact n49_s30
  · exact n49_s31
  · exact n49_s32
  · exact n49_s33
  · exact n49_s34
  · exact n49_s35
  · exact n49_s36
  · exact n49_s37
  · exact n49_s38
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(12,[]),(16,[]),(10,[]),(19,[]),(34,[]),(1,[(3,0,2)]),(25,[]),(23,[]),(29,[]),(13,[]),(1,[]),(5,[]),(30,[]),(2,[]),(8,[]),(26,[]),(0,[]),(11,[]),(1,[(0,0,2)]),(6,[]),(4,[]),(19,[(0,0,1)]),(3,[]),(26,[(0,0,1)]),(2,[(2,0,3)]),(35,[]),(10,[(1,0,3)]),(1,[(0,0,2),(1,2,3)]),(13,[(1,0,1)]),(30,[(0,1,3)]),(30,[(3,1,3)]),(12,[(1,0,1)]),(35,[(1,0,1)]),(38,[]),(8,[(0,2,3)]),(2,[(1,2,3)]),(33,[]),(13,[(3,1,3)]),(1,[(3,2,4),(0,0,2)]),(4,[(2,0,2)]),(15,[]),(24,[(3,0,2)]),(20,[(3,0,1)]),(18,[]),(20,[]),(27,[]),(1,[(3,3,4)]),(9,[]),(31,[]),(0,[(2,2,3)]),(18,[(3,3,4)]),(36,[]),(15,[(3,1,2)]),(25,[(2,2,3)]),(1,[(1,2,3)]),(1,[(1,1,3)]),(24,[]),(1,[(3,2,4)]),(0,[(3,1,2)]),(18,[(3,2,4)]),(32,[]),(1,[(3,1,4)]),(1,[(1,1,2)]),(37,[]),(7,[]),(2,[(0,0,1)]),(17,[]),(26,[(3,2,3)]),(13,[(0,2,3)]),(10,[(1,1,2)]),(31,[(2,0,2)]),(2,[(0,0,1),(1,2,4)]),(1,[(1,1,4)]),(5,[(2,1,2)]),(2,[(0,0,1),(2,0,3)]),(14,[]),(2,[(0,0,3)]),(22,[]),(11,[(1,0,3)]),(1,[(0,0,4)]),(2,[(2,0,1)]),(1,[(2,0,4)]),(36,[(3,0,3)]),(1,[(1,0,4)]),(2,[(1,1,2)]),(30,[(2,1,2)]),(26,[(2,0,3)]),(15,[(1,0,1)]),(1,[(0,0,2),(1,3,5)]),(8,[(2,2,3)]),(6,[(2,1,3)]),(4,[(2,0,1)]),(11,[(2,0,3)]),(10,[(3,0,3)]),(4,[(1,1,2)]),(6,[(1,0,3)]),(26,[(0,0,1),(1,1,2)]),(20,[(0,0,1)]),(17,[(0,0,2)]),(31,[(0,0,3)]),(1,[(0,0,2),(2,2,3)]),(24,[(0,0,2)]),(6,[(3,0,3)]),(2,[(3,2,3)]),(6,[(2,0,2)]),(26,[(3,0,1)]),(1,[(0,0,2),(2,3,5)]),(13,[(3,2,3)]),(13,[(3,0,1)]),(1,[(0,0,2),(1,1,5)]),(10,[(2,1,2)]),(2,[(2,1,2)]),(1,[(0,0,2),(2,1,5)]),(1,[(1,2,3),(0,0,2)]),(20,[(0,0,1),(1,1,2)]),(1,[(0,0,2),(3,2,4)]),(24,[(3,2,3),(0,0,2)]),(2,[(1,1,3)]),(6,[(0,1,3),(1,0,4)]),(1,[(0,0,2),(0,2,4)]),(20,[(0,0,1),(2,3,4)]),(1,[(0,0,2),(3,1,3)]),(2,[(2,1,3),(1,2,4)]),(1,[(3,1,3),(0,0,2)]),(5,[(3,0,3)]),(21,[]),(1,[(0,0,2),(0,1,3)]),(2,[(2,1,3),(2,2,4)]),(2,[(2,1,3)]),(4,[(3,1,2)]),(2,[(3,1,3)]),(1,[(0,0,2),(1,4,5)]),(1,[(0,0,2),(1,1,4)]),(1,[(1,1,4),(0,0,2)]),(10,[(1,0,3),(1,1,2)]),(5,[(0,1,3)]),(10,[(1,1,2),(3,3,4)]),(10,[(3,1,2)]),(1,[(2,1,4),(0,0,2)]),(2,[(0,0,1),(2,2,4)]),(2,[(2,0,3),(0,0,1)]),(33,[(1,0,1)]),(4,[(2,0,1),(3,2,4)]),(4,[(2,0,2),(1,1,4)]),(21,[(2,0,1)]),(2,[(1,0,1)]),(13,[(2,2,3)]),(2,[(3,0,1)]),(2,[(0,1,2)]),(31,[(3,0,3)]),(24,[(0,0,2),(1,1,2)]),(26,[(1,1,2),(0,0,1)]),(22,[(0,1,2)]),(6,[(2,0,2),(1,0,3)]),(13,[(0,2,3),(1,0,1)]),(15,[(2,0,3)]),(2,[(3,2,3),(1,1,2)]),(22,[(3,1,2)]),(1,[(3,1,3),(3,0,2)]),(2,[(1,1,2),(0,0,4)]),(13,[(0,2,3),(3,1,4)]),(2,[(1,1,2),(3,0,4)]),(13,[(3,1,2)]),(2,[(3,1,2)]),(15,[(0,1,2)]),(13,[(0,1,3)]),(2,[(1,0,3)]),(2,[(3,0,3)]),(35,[(3,0,1)]),(8,[(1,2,3)]),(1,[(2,2,3),(0,0,2)]),(4,[(0,2,3),(1,1,4)]),(15,[(3,0,1)]),(8,[(3,0,2)]),(8,[(3,0,3)]),(2,[(2,0,2)]),(2,[(0,2,3)]),(2,[(2,2,3)]),(20,[(2,1,2),(0,0,1)]),(20,[(0,0,1),(2,1,2)]),(2,[(0,0,2)]),(2,[(1,0,2)]),(2,[(3,0,2),(1,1,4)]),(2,[(3,0,2),(2,1,4)]),(2,[(3,0,2),(1,3,4)]),(2,[(3,0,2),(2,3,4)]),(2,[(3,0,2)]),(11,[(1,2,3)]),(1,[(2,0,2)]),(1,[(3,0,2),(3,1,3)]),(8,[(1,0,1)]),(1,[(3,0,2),(1,4,5)]),(8,[(0,1,2)]),(24,[(3,0,2),(1,3,4)]),(1,[(1,1,4),(3,0,2)]),(1,[(3,0,2),(1,1,4)]),(5,[(1,1,2)]),(7,[(3,2,3)]),(5,[(3,1,3),(1,2,4)]),(18,[(3,0,2)]),(8,[(2,1,2)]),(14,[(3,0,3)]),(1,[(0,0,1)]),(1,[(2,0,1)]),(30,[(0,0,2)]),(20,[(1,1,2)]),(7,[(3,1,3)]),(1,[(1,2,4)]),(24,[(3,2,3)]),(1,[(1,3,4)]),(11,[(1,1,3)]),(1,[(2,2,3)]),(26,[(1,1,2)]),(1,[(0,2,4),(1,3,5)]),(20,[(2,1,2)]),(1,[(0,2,4)]),(1,[(3,2,3)]),(1,[(3,1,3)]),(0,[(3,1,4)]),(30,[(2,0,3)]),(1,[(3,1,3),(1,2,5)]),(1,[(3,1,3),(2,0,5)]),(20,[(0,0,3)]),(1,[(3,1,3),(1,0,5)]),(11,[(2,1,3),(1,2,4)]),(20,[(3,0,3)]),(1,[(1,2,3),(3,1,3)]),(1,[(3,1,3),(2,2,5)]),(5,[(0,0,3)]),(0,[(0,1,4)]),(20,[(0,1,3)]),(1,[(0,1,3)]),(0,[(2,1,3)]),(31,[(0,1,2),(2,0,4)]),(24,[(1,1,3),(1,1,2)]),(26,[(3,1,2)]),(24,[(1,1,3)]),(0,[(3,3,4)]),(31,[(3,2,3)]),(6,[(1,1,2)]),(0,[(0,2,4)]),(1,[(2,1,4)]),(31,[(0,1,2)]),(24,[(3,1,3)]),(0,[(2,2,3),(2,4,5)]),(15,[(3,1,2),(0,2,3)]),(13,[(0,2,3),(0,1,2)]),(0,[(2,2,3),(0,1,4)]),(15,[(0,2,3)]),(20,[(3,2,3)]),(2,[(0,0,1),(1,0,3)]),(0,[(1,2,3)]),(0,[(1,1,2),(3,3,5)]),(0,[(3,1,2),(1,3,5)]),(0,[(3,2,4),(1,3,5)]),(0,[(0,1,4),(1,3,5)]),(24,[(1,1,2)]),(20,[(1,2,3)]),(20,[(2,2,3)]),(5,[(3,0,1)]),(18,[(3,2,4),(1,3,5)]),(1,[(2,3,4)]),(0,[(1,1,2)]),(20,[(1,1,3)]),(8,[(1,1,2)]),(18,[(2,2,3)]),(18,[(2,1,3)]),(30,[(2,0,2)]),(18,[(0,1,2),(1,3,5)]),(8,[(3,1,2)]),(30,[(0,0,3)]),(31,[(0,2,3)]),(15,[(0,0,3)]),(11,[(1,1,2)]),(11,[(2,1,3)]),(24,[(3,1,2)]),(1,[(3,1,2)]),(8,[(3,1,3)]),(8,[(3,1,3),(2,2,4)]),(30,[(0,0,1)]),(1,[(3,1,3),(3,3,4)]),(13,[(0,1,2)]),(7,[(1,1,2)]),(1,[(3,1,3),(1,2,3)]),(5,[(3,1,3)]),(18,[(0,2,4)]),(7,[(1,2,3)]),(20,[(3,1,3)]),(8,[(2,0,1)]),(33,[(3,0,1)]),(26,[(0,2,3),(1,1,4)]),(26,[(0,2,3)]),(18,[(0,3,4)]),(28,[(1,2,4)]),(8,[(2,0,2)]),(20,[(0,2,3)]),(1,[(2,1,3)]),(1,[(0,1,2)]),(1,[(0,1,2),(1,3,5)]),(1,[(1,2,3),(0,0,5)]),(2,[(0,1,3)]),(11,[(3,1,3),(1,0,4)]),(11,[(3,1,3)]),(11,[(3,0,3)]),(15,[(2,2,3)]),(1,[(2,1,4),(1,3,5)]),(0,[(3,2,4)]),(11,[(0,2,3)]),(1,[(1,2,4),(0,0,5)]),(1,[(3,2,4),(2,0,5)]),(1,[(2,2,4)]),(11,[(3,2,3)]),(11,[(2,0,1)]),(8,[(0,0,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[]],[4,5,6,7,10,11,12,13,19,20,21,22,23,28,29,40,41,42,43,49,51,53,55,57,61],[0,1,2,3,8,9,14,15,16,17,18,24,25,26,27,30,31,32,33,34,35,36,37,38,39,44,45,46,47,48,50,52,54,56,58,59,60,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [16,32,64,0x80,0x400,0x800,0x1000,0x2000,0x80000,0x100000,0x200000,0x400000,0x800000,0x10000000,0x20000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x2000000000000,0x8000000000000,0x20000000000000,0x80000000000000,0x200000000000000,0x2000000000000000]
def n49_QM : List Nat := [1,2,4,8,0x100,0x200,0x4000,0x8000,0x10000,0x20000,0x40000,0x1000000,0x2000000,0x4000000,0x8000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x40000000000000,0x100000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000,0x8000000000000000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 314 314 549755813887 25 39 549755813888 0x1000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001000000000200000000040000000008000000001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [7,2,0,3,9,12,4,13,8,6,11,1,10,15,51,14,33,40,48,25,21,44,22,17,19,18,20,28,29,16,23]
def n49_d3 := [[Z,CC,HN,MN]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l3 : LevelN true n49_T 3 n49_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n49_cfg (LevelN_nil true n49_T 2) rfl rfl (by decide +kernel)
def n49_x3 := toC16 n49_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len3 : 1 = n49_d3.length := by decide +kernel
def n49_d4 := [[ED,FV,HN,LN,LU],[F,O,ED,FV,MN],[ED,FX,JP,LL,MN],[CC,HN,JP,KL,MN],[Z,EJ,FV,HN,MN],[Z,CC,GO,HN,LU],[F,FE,FV,KL,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4 : LevelN true n49_T 4 n49_d4 :=
  levelStep_fast (nl := 1) (nx := n49_x3) (hintWords 512 56 [0x4ea753a]) n49_cfg n49_l3 n49_len3 rfl (by decide +kernel)
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 7 = n49_d4.length := by decide +kernel
def n49_d5 := [[BQ,ED,GO,HN,JE,LU],[O,ED,FV,HN,IW,LU],[ED,FV,HN,HS,IW,LU],[ED,GO,HN,HS,IP,LU],[GO,HC,JP,LL,LU,MQ],[F,GO,HC,JP,LL,LU],[O,ED,FV,HN,LU,MN],[ED,FV,HN,IA,KL,LU],[F,BL,ED,FV,KL,MN],[F,ED,FV,JP,LL,MN],[ED,FV,HN,JP,LH,LU],[EJ,FV,HN,JP,KL,MN],[ED,FX,HN,JP,KL,MN],[F,Z,ED,FV,HN,MN],[Z,BY,ED,FV,HN,LU],[ED,FV,HN,HS,LU,MN],[O,ED,FV,GO,LU,MQ],[F,O,ED,FV,GO,LU],[ED,FX,GO,JP,LL,LU],[CC,GO,HN,JP,KL,LU],[Z,EJ,FV,GO,HN,LU],[DO,GO,HN,JE,JP,LU],[DO,GO,HN,HS,JP,LU],[ED,GO,HN,JP,LN,LU],[F,O,ED,GO,JP,MN],[F,ED,GJ,JP,LL,MN],[F,ED,GO,JE,JP,MN],[DR,EJ,HN,JP,KL,MN],[Z,EJ,GO,HN,JP,MN],[ED,GO,HN,HS,JL,LU],[ED,GO,HN,HR,JL,LU],[BL,ED,GO,HJ,LU,MQ],[BL,ED,GO,JE,LU,MQ],[O,ED,GO,JP,MD,MQ],[M,ED,GO,JE,JP,MQ],[J,ED,GO,JP,KA,MQ],[F,FE,FV,KL,KU,MN],[FE,FV,HN,KL,KT,LU],[FE,FV,HN,KL,LN,LU],[F,O,FE,FV,KL,MN],[FE,FX,JP,KL,LL,MN],[F,FE,GO,JP,KL,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l5 : LevelN true n49_T 5 n49_d5 :=
  levelStep_fast (nl := 7) (nx := n49_x4) (hintWords 512 56 [0x2813c9dcea8140114f9373b9d4fa7f3f9ecf276242e854493b0acfa793e9ecec393c9dcec353a]) n49_cfg n49_l4 n49_len4 rfl (by decide +kernel)
def n49_x5 := toC16 n49_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len5 : 42 = n49_d5.length := by decide +kernel
def n49_d6_0 := [[ED,GO,JP,LL,LU,MQ],[ED,GO,HN,JE,JP,LU],[FE,GO,JE,JP,KL,LU,MQ],[ED,GO,HE,HN,JE,JP,LU],[CT,ED,GO,JP,LL,LU,MQ],[F,CT,ED,GO,JP,LL,LU],[DM,GO,IM,JP,KL,MQ],[ED,GO,IM,JP,LL,LU,MQ],[ED,GO,HN,IM,JE,JP,LU],[H,ED,GO,IM,JP,KL,MQ],[Z,ED,GO,HN,II,LU],[ED,GD,HN,JP,LL,LU],[CH,ED,HN,JP,LL,LU],[O,BQ,ED,GO,HN,JP,LU],[BQ,ED,GO,HN,JP,LL,LU],[ED,GO,HN,JE,JW,LU],[DA,ED,GO,HN,JE,LU],[ED,GO,JP,LL,MI,MQ],[ED,GY,HN,JP,LL,LU],[DS,ED,HN,JP,LL,LU],[ED,GO,IH,JP,LL,LU],[DM,ED,GO,JP,LL,MQ],[BL,ED,FV,HN,IW,KL,LU],[ED,FV,HN,IW,JP,LL,LU],[Z,ED,FV,HN,IW,LU],[O,ED,GO,HN,IW,JP,LU],[ED,GJ,HN,IW,JP,LL,LU],[ED,GO,HN,IW,JE,JP,LU],[Z,ED,GO,HN,IP,LU],[ED,GO,HN,HS,IW,JP,LU],[DN,GO,HN,JP,KL,LU],[DN,GO,HN,JP,KL,MC],[ED,GO,HN,JP,LL,MC],[AF,ED,GO,HN,JP,MC],[ED,GO,HN,IF,JP,LL],[Z,ED,GO,GS,HN,LU],[T,ED,GO,GS,HN,LU],[GO,HC,HN,JP,LL,LU],[GO,HC,HN,JP,KL,LU,MQ],[F,GO,HC,HN,JP,KL,LU],[ED,GO,HN,IT,JP,LL,LU],[ED,GO,IT,JP,LL,LU],[ED,GO,HN,JP,LL,ML],[ED,GO,HN,JL,KL,ML],[AG,ED,GO,HN,JP,ML],[CP,ED,GO,HN,JP,LL],[BL,ED,FV,HN,KL,LU,MN],[ED,FV,HN,JP,LL,LU,MN],[F,ED,FV,HN,JP,KL,MN],[BY,ED,FV,HN,JP,KL,LU],[Z,ED,FV,HN,LU,MN],[O,ED,FV,GO,HN,LU],[BL,ED,FV,GO,KL,LU,MQ],[F,BL,ED,FV,GO,KL,LU],[ED,FV,GO,JP,LL,LU,MQ],[F,ED,FV,GO,JP,LL,LU],[Z,ED,FV,GO,HN,LU,MQ],[EJ,FV,GO,HN,JP,KL,LU],[ED,FX,GO,HN,JP,KL,LU],[F,Z,ED,FV,GO,HN,LU],[ED,FV,GO,HN,HS,LU],[ED,GO,HN,JP,JY,LU],[ED,GO,HN,HV,JP,LL,LU],[ED,GO,HN,HV,JP,LM,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6_0 : LevelN true n49_T 6 n49_d6_0 :=
  levelStep_fast (nl := 42) (nx := n49_x5) (hintWords 512 56 [0x3007c00000000034600f8383e1f0f88c3e1f0f87c3a130e87c3e1f0f87c38600f80000200000044200a8102a0400000000004020421c1087042200f87c3c1c,0x3400000002a1a004e8005d9d174ba0002180c0002e800001b020002a2010000ba070381c0e000d00000070006432150a800000b0a8000000120000000,0xe000d8000001c0e0000000401c0e000d8000d86c36000007000000e07c381f0f87c3e1f1007c381f0f87c3e201005400000a8003400000000820104e80000,0xa8544e271309c04022d168b427121ce773c2d0aa7672044ec101f0f87c401c0f87c3e1c0f87c381d0f87c3e1f0f87c3e000000040080e0000000000002a1c,0x3e85cf4783c18c2e633185c2e170a05cd00b0b82cf8140b80000003c18c2e630005c2e0000000000000000005d9ecf02a150a8542b3d2d054ec040acece826,0x2d0542a080a8542a080a8542a152d0542a15039b0381c038700e070b85c2e070a8540e630381c50070398c2a15301800e630381c0e070381cc663039782e17,0x3a1c8a070398cc6070a854c0600398c0e07039790c070a854c0600381c0e070397a7e4100050013e000567f3e0020400000000000000a8202a150a8202a15,0x39040947a1d081207a35168804a050c381a0e2328402a0d002a15039b00e1c0e0700e1c0b81d10070b81c2a150398c0e071401c0e172281c2a153181c0e07,0xa505680159d8542a150a8542a1a0a8542a8f0a8542a150aa382a150ad204d470c8984e2713898040213008b45a2d09c4873121cce61946d029227399685548,0x47cf11e8f2e9751e8f47a3cba5d47a3e8f4b0a898054e0a892994603808014ea28242f4d000544d4aa5d0c38600e4fc114ca5074c01c300727d42a580a954b,0x2e974ba0000054c0600a8102a15000002a1547d251e24]) n49_cfg n49_l5 n49_len5 rfl (by decide +kernel)
def n49_d6_1 := [[O,AL,ED,GO,HN,LU],[ED,GO,HN,JP,JR,LU],[ED,GO,IV,JP,LL,LU],[BL,DO,GO,HN,JP,KL,LU],[DO,GO,HN,JP,LL,LU],[Z,DO,GO,HN,JP,LU],[O,ED,GO,HN,JP,LU,MN],[ED,GO,HN,IA,JP,KL,LU],[F,BL,ED,GO,JP,KL,MN],[ED,GJ,HN,JP,LL,LU,MN],[F,ED,GO,JP,LL,MN],[ED,GO,HN,JE,JP,LU,MN],[ED,GO,HN,JL,LL,LU],[AW,ED,GO,HN,LL,LU],[ED,GO,HN,JP,LH,LL,LU],[ED,GO,HN,JP,LH,LU],[EJ,GO,HN,JP,KL,MN],[F,Z,ED,GO,HN,JP,MN],[Z,BY,ED,GO,HN,JP,LU],[ED,GO,HN,HS,JP,LU,MN],[Z,ED,GO,HN,JL,LU],[ED,GO,HN,JP,KD,KL,LU],[ED,GO,HN,JL,KD,KL,LU],[Y,ED,GO,HN,JL,LU],[ED,GO,IG,JP,LL,LU],[F,CN,ED,GO,JP,LL],[CN,EJ,GO,HN,JP,KL],[ED,GO,JP,LF,LU,MQ],[ED,GO,HG,JP,KA,LU],[ED,GO,HN,JE,KF,LU],[BL,ED,GO,HN,JP,KA,LU],[BL,ED,GO,JP,KA,LU],[BL,ED,GO,HJ,HN,LU],[BF,ED,GO,HN,JP,LU,MD],[BF,BL,ED,GO,JP,LU,MQ],[F,BF,BL,ED,GO,JP,LU],[BL,ED,EQ,GO,HN,JP,LU],[BL,ED,GO,HN,JE,LU],[O,ED,GO,HN,JP,LU,MD],[O,BL,ED,GO,JP,LU,MQ],[F,O,BL,ED,GO,JP,LU],[ED,EQ,GO,HN,JP,LU],[O,ED,GO,HN,JP,LU,MQ],[O,ED,GO,JP,LU,MQ],[F,O,ED,GO,JP,LU],[BL,ED,GO,JP,KL,MD,MQ],[EI,GO,HN,JP,KL,LU],[BL,ED,GO,JP,LL,LU,MQ],[BL,BS,ED,GO,JP,LU,MQ],[ED,GO,JE,JP,KL,LU,MQ],[F,ED,GO,JE,JP,KL,LU],[ED,GJ,GO,JP,LL,LU,MQ],[F,ED,GJ,GO,JP,LL,LU],[ED,GO,HN,JT,LL,LU],[ED,FZ,GO,HN,LL,LU],[ED,GO,HN,JE,JP,LU,MQ],[ED,GO,JE,JP,LL,LU,MQ],[ED,GO,JE,JP,LU,MQ],[ED,GO,JP,LG,LL,MQ],[M,ED,GO,JP,LL,MQ],[F,ED,GO,JE,JP,LL,LU],[F,ED,GO,JE,JP,LU],[M,ED,GO,HN,JE,JP,LU],[ED,GO,JP,KC,LL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6_1 : LevelN true n49_T 6 n49_d6_1 :=
  levelStep_fast (nl := 42) (nx := n49_x5) (hintZip n49_h 525 (hintWords 32 102 [0x3ffffffbdffffffffff8be0f8bff388df353ff17fe2ffc4210be217c42108421085fffc5f108421084217e9446c0006cc2353fff98063184201bffa53f4fd294,0x29fffd1fffff4f8bffa7ffef7bdffffdff909effbfef47defd29fffffffffff10bff17fff37cdf318c600000a53ff07c000001ff80d4353fffffffffffbdffff,0xd415108a5042a7cd4a52944221ffffef9ff9c8f09cf121ffeffb87f7cdf21b87d1cdee1bdeffba5294fd294a529fa53f407c0238014a529fa5294a5294fd29f,0x5f87ffffa3e88210842108fffff84210fc3f047ffff8a9f10a9f10a8217fe6ffd1fffff4a0a86a0842a0a8847fff843e8fd288a5294a7e86a5294f9a94a5294,0x3e847ffffbdffffffffffe8df21f87f68defff4221bfefffffe10fffff7bfff87fffffc1f07e9407e940001f000c6ffcdf318dffefff4221cffe1f37e02a7c42,0x8d8014a0000dfe86]) (hintWords 512 56 [0xd180c0642fa6aa94f0d180c0603054aa860a998286974ba55326030260c0603025d2e96a9d0aa541a9500355113098ef50a7980c0642a080405d10080ba1a,0x2e88040200f87c3c9d10078c06c1007941582d27c8b572d176ae24a4d40bb481251ea55646d593a633198d3945aa980c0640d86e885f31a5436950d180c05d,0x10080995c11568466030190361b2f980c05d0d54cc0abac976b46031d6ea420a58895220a507c3e20102a4401a4706834225456eb55b5408ab4202ed644159,0x15c11082a82010080442211088442211571581f0f8783e1f110884020])) n49_cfg n49_l5 n49_len5 rfl (by decide +kernel)
def n49_d6_2 := [[ED,GO,HN,JP,LJ,LU],[EL,GO,HN,JP,LL,LU],[ED,GR,HN,JP,LL,LU],[ED,FW,HN,JP,LL,LU],[ED,GO,IB,JP,LL,LU],[ED,GO,HN,JF,JP,LU],[FI,GO,JP,KL,LU,MQ],[ED,GO,JC,JP,KL,LU,MQ],[ED,GO,HJ,HN,JP,LU,MQ],[BS,EL,GO,HN,JP,LU],[ED,GO,HN,JP,KA,LU,MQ],[ED,GO,JP,KA,LU,MQ],[FK,GO,HN,JP,KL,LU,MQ],[Z,FK,GO,HN,JP,LU,MQ],[ED,GO,HN,HS,JP,LU,MQ],[DR,EJ,GO,HN,JP,KL,LU],[DZ,EJ,GO,HN,JP,KL,LU],[EJ,GO,HN,IX,JP,LU],[Z,EJ,GO,HN,JP,LU],[ED,GO,HN,IZ,JP,LU],[ED,GO,HN,JB,JP,LU],[F,ED,GO,JP,KA,LU],[J,ED,GO,HN,JP,KA,LU],[BB,ED,GO,HN,JP,LU],[ED,GO,IB,JP,LO,LU],[GO,GW,HN,JP,KL,LU,MQ],[BL,DB,FV,GO,KL,LU,MQ],[DB,GO,HV,JP,KL,LU,MQ],[AL,BL,DB,GO,KL,LU,MQ],[DB,GO,JE,JP,KL,LU,MQ],[DB,GM,HN,JP,KL,LU,MQ],[BW,DB,GO,JP,KL,LU,MQ],[FE,FV,HN,IW,KL,KU,LU],[O,FE,FV,HN,IW,KL,LU],[CO,FE,HN,IW,JP,KL,LU],[FE,FV,HN,HS,IW,KL,LU],[FE,GO,HN,HS,IP,KL,LU],[AF,EG,GO,HN,JP,MC],[F,CD,HN,JP,KL,MN],[CD,GO,HN,JP,KM,LU],[CQ,FE,FV,HN,KL,LU],[BL,FB,FV,HN,KL,LU],[FE,FV,HN,KL,KU,LU,MN],[O,FE,FV,HN,KL,LU,MN],[FE,FV,HN,IA,KL,LU],[F,BL,FE,FV,KL,MN],[BL,FE,FV,HN,KK,LU],[CO,FE,HN,JP,KL,LU,MN],[F,FE,FV,JP,KL,LL,MN],[FE,FV,HN,JP,KL,LH,LU],[FE,FX,HN,JP,KL,MN],[F,Z,FE,FV,HN,KL,MN],[Z,BY,FE,FV,HN,KL,LU],[FE,FV,HN,HS,KL,LU,MN],[FE,FV,GO,KL,KU,LU,MQ],[F,FE,FV,GO,KL,KU,LU],[O,FE,FV,GO,KL,LU,MQ],[F,O,FE,FV,GO,KL,LU],[FE,FX,GO,JP,KL,LL,LU],[FE,FV,GO,HN,KE,KL,LU],[AL,FE,GO,KL,KU,LU,MQ],[O,AL,FE,GO,KL,LU,MQ],[F,O,AL,FE,GO,KL,LU],[FE,GO,JP,JR,KL,LU,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6_2 : LevelN true n49_T 6 n49_d6_2 :=
  levelStep_fast (nl := 42) (nx := n49_x5) (hintWords 512 56 [0x2010101c021740804021c8081a0a854381c021740e070206808040e070085d0206c081a00000001530180006300000000002010001530180ba041018c0000,0x19c01550485cce00040244222338541b5d100542a21101d8ec2311ab0ae22542a02a1500002b22110884100810874080400054381c0217408040e1c80000,0x1188960220a854ec76338880015020102a044ea740000000002a040a81000000000010080cd58334e00000ce0000020000000000000011088ce224ea740000,0xb81c0e070398c0e073e01e7b3c054ec140a000800804630a80e040202038042e810e4040d2a4401a4700000150a8000000005742a670d08810224ea755857,0x116c8844251286633050285a430381c0e070381c0e07010100e04008180e07030180c0603004029c290040c064e0240c010080402520080402010381c2e17,0x1a8d46a011a8d5eb42008046a35b0d7802010080402010080432011a8d408027a3c85a4416bd18b417a3d1196146502c00aaf92abc4a1a8d4b6f27916d1802,0x7d52690031251ec2d9018180c06030180201b10cc0206008180cf8a3004020601512c29ca1a72c409051146a357bbc9e4f746231eef77b3d8944a198cc140a,0x804020495881b4cb0d2e9444af3e84844]) n49_cfg n49_l5 n49_len5 rfl (by decide +kernel)
def n49_d6_3 := [[F,FE,GO,JP,JR,KL,LU],[FE,GF,HN,JL,KD,KL,LU],[F,FE,GO,JP,KL,KU,MN],[FE,GO,HN,JP,KL,KT,LU],[FE,GO,HN,JP,KL,LN,LU],[F,O,FE,GO,JP,KL,MN],[F,FE,GJ,JP,KL,LL,MN],[F,FE,GO,JE,JP,KL,MN],[FE,GO,HN,HS,JL,KL,LU],[BV,FE,GO,HN,JL,KL,LU],[FE,GO,HN,HR,JL,KL,LU],[BL,FE,GO,IG,JP,KL,MD],[FE,GO,IG,JE,JP,KL,LU],[FE,FY,GO,HN,HS,KL,LU],[F,CN,FE,GO,JE,JP,KL],[FE,GO,IX,JP,LF,LU,MQ],[FE,GO,JP,KA,KL,LU,MO],[FE,GO,JP,KA,KL,LU,MD],[BL,FE,GO,HJ,KL,LU,MQ],[BH,BL,FE,GO,JP,KL,LU],[FE,GO,IX,JP,KU,LU,MQ],[BL,FE,GO,JE,KL,LU,MQ],[O,FE,GO,JP,KL,MD,MQ],[Q,BL,FE,GO,JP,KL,LU],[FE,GO,HN,HZ,JP,KL],[ET,GO,JE,JP,KL,LU,MQ],[F,ET,GO,JE,JP,KL,LU],[DE,GO,JE,JP,KL,LU,MQ],[M,FE,GO,JE,JP,KL,MQ],[J,FE,GO,JP,KA,KL,MQ],[EF,GO,HN,IZ,JP,LU],[EW,GO,HN,JP,KL,LU],[EN,GO,HN,JP,KL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l6_3 : LevelN true n49_T 6 n49_d6_3 :=
  levelStep_fast (nl := 42) (nx := n49_x5) (hintWords 512 56 [0x1982466000000000070201c080000000015dae08044200381d515bad082b220100815020ac55ea953b0d480c06b000005510358ebe000158ebc20]) n49_cfg n49_l5 n49_len5 rfl (by decide +kernel)
def n49_d6 : List (List Nat) := ((n49_d6_0 ++ n49_d6_1) ++ (n49_d6_2 ++ n49_d6_3))
theorem n49_l6 : LevelN true n49_T 6 n49_d6 := (LevelN_append (LevelN_append n49_l6_0 n49_l6_1) (LevelN_append n49_l6_2 n49_l6_3))
def n49_x6 := toC16 n49_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len6 : 225 = n49_d6.length := by decide +kernel
def n49_d7_0 := [[BL,ED,GO,HN,JP,KL,LU],[ED,GO,HN,JP,LL,LU],[ED,GO,HN,JP,KL,LU,MQ],[Z,ED,GO,HN,JP,LU],[BL,FE,GO,JP,KL,LU,MQ],[FE,GO,JP,KL,LL,LU,MQ],[FE,GO,HN,JE,JP,KL,LU],[Z,FE,GO,HN,JP,KL,LU,MQ],[BL,FE,GO,GV,HN,KL,LU],[CB,FE,HN,JP,KL,ML],[BL,CB,FE,FV,HN,KL,LU],[BL,FE,GO,IL,JP,KL,LU],[FE,GO,HN,IL,JP,KL,LU,MS],[G,FE,GO,HN,IL,JP,KL,LU],[FE,GO,HU,JP,KL,LU,MQ],[AK,GX,HN,JP,KL,LU],[FE,GO,IM,JP,KL,LU,MQ],[FE,GO,HN,II,IM,JP,KL,LU],[FE,GO,HN,II,JP,KL,LU],[AY,FE,GO,HN,JP,KL,LU],[H,FE,GO,HN,IM,JP,KL,LU],[EC,ED,GO,HN,JP,LU],[FE,FQ,GO,HN,JP,KL,LU],[O,ED,FE,GO,HN,JP,LU],[ED,FE,GO,JP,LL,LU,MQ],[ED,FE,GO,HN,JE,JP,LL,LU],[ED,FE,GO,HN,JE,JP,LU],[M,ED,FE,GO,HN,JP,LL,LU],[BL,ED,GO,HE,HN,JP,KL,LU],[ED,GO,HE,HN,JP,LL,LU],[Z,ED,GO,HE,HN,JP,LU],[CT,ED,GO,HN,JP,LL,LU],[CT,ED,GO,HN,JP,KL,LU,MQ],[F,CT,ED,GO,HN,JP,KL,LU],[DM,GO,HN,IM,JP,KL,LU],[BL,ED,GO,HN,IM,JP,KL,LU],[ED,GO,HN,IM,JP,LL,LU],[ED,GO,HN,IM,JP,KL,LU,MQ],[ED,GO,IM,JP,KL,LU,MQ],[F,ED,GO,IM,JP,KL,LU],[ED,GO,HN,II,IM,JP,KL,LU],[ED,GO,HN,II,JP,KL,LU],[AY,ED,GO,HN,JP,KL,LU],[ED,GO,HN,JP,KL,LU,MT],[H,ED,GO,HN,IM,JP,KL,LU],[H,ED,GO,HN,JP,KL,LU],[Z,ED,GO,HN,IM,JP,LU],[ED,FO,GO,HN,JP,KL,LU],[ED,GO,HN,JP,KL,LU,MF],[CW,ED,GO,JP,KL,LU,MQ],[Z,CW,ED,GO,HN,JP,LU],[ED,GD,HN,JP,KL,LU],[CH,ED,HN,JP,KL,LU],[BQ,ED,GO,HN,JP,KL,LU],[ED,GO,HN,JP,JW,LL,LU],[DA,ED,GO,HN,JP,LL,LU],[ED,GO,HN,JP,LL,LU,MI],[ED,GO,HN,JP,KL,MI,MQ],[ED,GY,HN,JP,KL,LU],[DS,ED,HN,JP,KL,LU],[ED,GO,HN,IH,JP,KL,LU],[DM,ED,GO,HN,JP,LL,LU],[DM,ED,GO,HN,JP,KL,MQ],[ED,GO,HN,JP,LA,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l7_0 : LevelN true n49_T 7 n49_d7_0 :=
  levelStep_fast (nl := 225) (nx := n49_x6) (hintZip n49_h 2255 (hintWords 32 102 [0x841405b300c035842f9b6f47f8839d004191b07c00108003180807d02f8bf6388461005f1205f102947cfe0320c800001203c00585411c14420c60000008840,0x20e29a86a7d1345106a7e9fa5034a7e88a7e820882230a820890208a9f140413d11617d02a0a820d84840bc2e180604fe4211044739f8727ce032010441213e4,0x6b1846318c2318e65124502922211869198421885ff8cc35996358d6637cdf1184342090210a4810a5814bbd94b0fc210dfe1b739c633bfffcc2e099ce2b9d0,0x3e15afffffc216303f0fdad6b7ffffffffffff6b5adfffffffffffffff57fffffffffffffffffffffff57fffffffffffffffffffffeb18d63fad6000c6418c01,0x3fffffffffffffffe4f909ff93e4f93ff27c84fb9c6338c1705ce71210739ce705cef9089207e44908e70c2318c6000c6108c6308c63ffffffffe10fc3ff843f,0x421084211069180421885f98c235856358d60008c21884607c9f390212049f210a59cfffe0481213e4e109ff93fffffffffc9ff93fffffffffffff93fffffff,0x34fc63fa04217d3f4fd281a5154fd3f4084210d0210d021086810d3f48d02aa3df47be94a52810d021a085f21c4409022fcc631088248842108620896218822,0x3fbfecbb2efffdbf7bdfffff8be2f88c2a0be240be2a085f17c421094210842107f3f883f124441084250842308620896260962088420044110842104420c681,0x3e217c4210840104023e8420045f88bfbf885ff8842ffffffffffffe8635154118c2a7ffffd3ffa0842118c2f98df11840feffbfefffe6ffbdef7bfee1bfeffb,0x42a7fe2f8842f88401085b17c42108401184817c4010842f8be209842fd042f8901f8821108421504110be21084210842fffe2f8be2d8842108c200be240842,0x1ff388e2ffc4207fe2e3c421084240be0083e23844200442108e410842108411109f270e2e084209302d73011084f108424084210be4f1c411091817c41ff05e,0x3f3f909f43d0f9cc9f213e44208f39fef3909ff8424785e439e7f20424093e427f9f87e73fff81207e4ffc9f270820883e2478f27fe20f382f8be2da84211840,0x4610802f889f164420084220842a4e7f100021105e10ac21094210041100401085f15054203c038002b080010a73f80010202800000004421184017c0211c46,0x262087ff10a9ff88221084810442b085f1084217fe210842f127f27bff27882113e4108e7f0ac2f7806301010a019c802413c5e08851fffe2388812044220842,0x8427c9fe73f0e4f84e0842f0b8601813f91044211ce7019008220885f20034a3e7f021000101e002c2a08e0a08480190000000088423080298be209842fd053,0x63035f06b4000840018c0d03409882208541108c20082208821d0808987e8fa04217c53150461205417c421044217d021085610be210908ff27fe7c21fffe4,0xc600840ce40810822f0be6098260884137fdefffe2f8be1318220883f0884610441107f9cff2216721304c1ce7390884117c5f300c03044209bf39ffff17c5f,0x3e2f88561084f1080240be2008021085f16c561084f10842f88c237fe2ffc4247c5f10be201be2f88421084617c410ce7ff98c1fcc3f08844f7887b0be239fe8,0x5f17c5fc8be227d010903e3cfe42110447fffffe7ffff8120484f93ff17c42108423084017f621237bfefe2fec4206fe21085b1084217c54ffc5f0004230842,0x5c07fe017c5f51042f8802f8be42030400042000000701a07c420088227c9f27e6217fe42109ff8be2e4fffe7c842672216739cfff9cf339e0be2ffc82113f3,0x3fbfec421085b16c42dfc42108401184f4085fe085f0085ff884214fe14102710b80318042705f1727c10b80c83e41044810844113e0f801310be021084ffc5f,0x5f3711c41d02389004191c07c00108003180807d02f8b8a508461005f1205f100fc9fc84e7fffe4f9cf903c0fc849fc9fe7fe4e111f47c842104217f7bfef82,0xa02e180601ac2]) (hintWords 512 56 [0x229148a45229148a45229148a45229148a45229148a45229148a452290c862e114f2761a9e4e86a351a0944a26138984a2411ce83d3b9d06c361a0d0683418,0x29144a4521a138864324924924924924924924924884417928922d229148a45241148a45229148e46239188a45229148a45229148a45229148a45229148a45,0x2b96444572b95cb0582b948a45229148a452179485e5229150aa542a8bca4522a914a45228944a25128944a45228944aa5128954a45229148a8522914ca452,0x2b95c341a0d088402f0d174342f0d0bc342f0d0bc341a178bc34572b95c40203015cae572b9803e1f2c880342f0d068341a0d1745a2d2d8944a252d168b425,0x260bc98672b9a0ae672c16047432bcea82582c5003e1f2b88e834231d04341b2f97c5e18a04fe7c659fcf8cc5f3197c4e251389c4c249e980c06431978345f,0x359aca050a31400a6b359048844221048345209104e5a1289848243188cd41f0f8783e1f9d08c3c1812d104e262d16848241219cc6633498e86671198c3144,0x229148a45228148a45229148a451198c3f4b0f98cc66d369a43e1f0d08296633618e942010174341a0d18e92201017691460dd14bc1a0d062905b0c51c306b,0xc21b0d98cbe711187e9e1f380783f400f9943e1f1053cd85f0d53a9b4c0d88e9c1e371b8de6f37d34dc6e371b8dc6e371b88a4522950a8542a5308a45])) n49_cfg n49_l6 n49_len6 rfl (by decide +kernel)
def n49_d7_1 := [[ED,GO,HN,JP,KL,LU,MK],[ED,FV,HN,IW,JP,KL,LU],[BL,ED,GO,HN,IW,JP,KL,LU],[ED,GO,HN,IW,JP,LL,LU],[ED,GO,HN,IP,JP,KL,LU],[Z,ED,GO,HN,IW,JP,LU],[ED,GO,HN,JP,KL,LU,MC],[ED,GO,HN,JP,KL,MC],[ED,GO,HN,IF,JP,KL],[BE,ED,GO,HN,JP,LL,LU],[ED,GO,HN,JQ,KL,LU],[ED,GO,GS,HN,JP,KL,LU],[ED,GO,GS,HN,KL,LU],[ED,GO,HN,JP,KW,LU],[Z,CE,ED,GO,HN,JP,LU],[GO,HC,HN,JP,KL,LU],[ED,GO,HN,IT,JP,KL,LU],[ED,GO,HN,JP,KL,LU,ML],[ED,GO,HN,JP,KL,ML],[CP,ED,GO,HN,JP,KL],[ED,FV,HN,JP,KL,LU,MN],[BL,ED,FV,GO,HN,KL,LU],[ED,FV,GO,HN,JP,LL,LU],[ED,FV,GO,HN,JP,KL,LU,MQ],[F,ED,FV,GO,HN,JP,KL,LU],[Z,ED,FV,GO,HN,LU],[BR,ED,GO,HN,JP,KL,LU],[ED,GO,HN,JP,JZ,LL,LU],[AC,ED,GO,HN,JP,LU],[ED,GO,HN,HV,JP,KL,LU],[ED,GO,HN,JP,KO,LU],[AL,BL,ED,GO,HN,KL,LU],[AL,ED,GO,HN,JP,LL,LU],[Z,AL,ED,GO,HN,LU],[CG,ED,GO,HN,JP,LL,LU],[DK,GO,HN,JP,KL,LU],[S,ED,GO,HN,JP,KL,LU,MQ],[ED,GO,HN,IV,JP,KL,LU],[ED,GN,GO,HN,JP,LL,LU],[DO,GO,HN,JP,KL,LU],[BL,ED,GO,HN,JP,KL,LU,MN],[ED,GO,HN,JP,LL,LU,MN],[F,ED,GO,HN,JP,KL,MN],[BY,ED,GO,HN,JP,KL,LU],[Z,ED,GO,HN,JP,LU,MN],[ED,GO,HN,JL,JP,KL,LU],[ED,GO,HN,JL,KL,LU],[AW,ED,GO,HN,KL,LU],[AH,ED,GO,HN,JP,LU],[E,ED,GO,HN,JP,LL,LU],[ED,GO,HN,IG,JP,KL,LU],[CN,ED,GO,HN,JP,LL,LU],[F,CN,ED,GO,HN,JP,KL],[ED,GO,HN,IK,JP,KL,LU],[ED,GO,HN,JP,LF,LU],[ED,GO,HN,JP,KL,LU,MO],[ED,GO,HG,JP,KL,LU,MQ],[ED,GO,HG,HN,IX,JP,LU],[Z,ED,GO,HG,HN,JP,LU],[ED,GO,HN,JP,KF,LL,LU],[AD,ED,GO,HN,JP,LU],[ED,GQ,HN,JP,KL,LU],[ED,GC,HN,JP,KL,LU],[ED,GO,HN,JP,KP,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l7_1 : LevelN true n49_T 7 n49_d7_1 :=
  levelStep_fast (nl := 225) (nx := n49_x6) (hintZip n49_h 3143 (hintWords 32 102 [0x3ff42100401ff17c5fffc20fffe10181acffffffffffe73fc98d9fffff0035ace73a423eac6021c631a4205e170c03039effc8822108e70802000010441e7bea,0x3ffa04df37e9fa53fffffe842288a08220ffffffc5f17fffffc1f05014203c000840003e007c08d2000418000601810440fff7ffefe211c06303ffffdff003ff,0x3ff07c1f0000007c000681f07c1fd7bdafa94a07f40fff5f07fe0002de17847f1c1e07cc0303e0f03ffca328ffbdfffc88203e0f83daff841107c1d7bdf52bff,0x6303e0423e210013002602000401080ffc1f0701c9808421000000000008020380f81442008401084210842008407c1e07fff07800f801f07fdffffe0f83e0,0xc031800822023c8e182609828404dc4710f421e84050647339e6508c84c60a339404210fc21098c14042808421a51ff07c00001000201ffec00ffc0000840,0x1e843d08e03c007d08f81007a380c80084010f0672800000e7bdcfe308c6100c6000ce41c07800fa288f828f0010f4101e002c2a08e0a21080190000000c80c0,0x11fa210132294a7d011091f4211f422c817d0810a02e180601ac217cdc47107408e2401064701900042000c60201940bc2e7f021184016048164404791ce2388,0x3e0f8000020d90000a508220eb42f8be100400f885f04fff9ffe2f8be008402d0b4a1085a1082200b42d7c1f07c02168000001f07c010885a07fe8a2288ffd1f,0x1f06bfefa94a07fe0fff5f07ffff8000b785e11fc70781ff9806cf81fffc1ff8273fa3c8ffbdfffc86203e0f83da10441d7fdf52bffffc9ef10e211c08303e0,0x1c07fe00000000000e03e051080ffc04f93e0f900400080ffc04210840108407c84ffc1e07ffff83ff003e007c1ff7bfff83e0f83ff07c1f07c00068000001f,0x1f001000200007c20003e0f8280a0400000080640007c00ce7f9f8726367fffffff9ffffcfe7fffe79d109ad13face7210e438c7d58c131fd7c1300260ffc1f,0x3ff2789ff800106408fa03f083fff833c07804f13ff07c14053ff07c1f07c00018c007ffb003ff00002100007a000ffc083181f07fe011c1ff8040fffe007c00,0x80f00161504705106300c640000088409fff3ffe9ffd3ffa7ff4ffe9ffd3f4fd021a7c3f0fc3f0d021f8694f87ffa4e9fa7ff4ffe9fa53f4a7e943d29ffffff,0x2940d299a2299a0822088c2a082240822a405010682a0448b0be815054107e2300c03585417cd4a50c6ffcdf020c8300c6300df11840a53def80c60000000001,0x3e815848020c8803e000840018c0403e81044150442308020890208801093de21cff1585f380c644e7ff98c63042806400028220882109a86a411e45106a4299,0x3f4a52940fc21fd0c0f9a86a7fe6f80c6018c6f80db37cdf31856118c6320df400df108d39fc000fc1f350d431800004004200000050140c0300c11082682268,0x5f100461204a100591529ff83e0f800601800f83ff06c1f000420000807d0637c4204e739fe9fa7e9fa0421084210d021a0681a0681a7c340d0349d274ffe9f,0x1b17c409cc88213c21700630084e03e0e0000020190001f20822090823c382f0be280a0601806108d0479081090041910064190084a000c6020194404a10442,0x5e1109ef13ff10bff27bc4ffc5f17fff9fc99c933910bf9ce739ce73920bc2c8b2217f02c0b02f8b0221059c8a94dec1f00360d800210006301e8003fc02000,0x3fffffe426bfef83deffc8407be0f7bfff0016f8be2ffffffffe601bff07fffffd1f47ffffffffdef60d83fffffff17c47ffffffff7b07c20fffe1f832027bff,0x3f3fffe20883f0fffffffff17edf14fffffffffffffffbfeffff9fe738fff08f835ef93f617c473fc06303394108008841fffffffffffffffffffff909ffffff,0x300fff1f07ff9f83ff003c0003e0a03e0a1800d78000585411c14003e007e60023e800000000060001807f0010440f82940fcd437ff4fffe8fa3f3ffff4fd3ff,0xd9ce73908421f84210842108421304c131826304c130426084c1304c0f03fff83fe003e007c1ff7bfff83e0f83ff07c190640007c00000190641ffffffc601f,0x42000c60201f4001f108060181f479004191f064003180806502f8be230802f8902f881f1405f308d6122c2fa05f00b20163e2378dfffbdfffcdf37ff9cff26,0x370fec1b06f7fd801010b603180f46f7fe6d1fdfc42fcfe047084210e2170063009c2139cfc393e109c0651cc909f2082209094a7fe0fec0000000003fb07c00,0x3e2fd9e21184017c4817c401045e1114210ac210846101f3f88221232210041108401084808a7fe73f0e4f9f21084e7c9ce7fe42000427c9c2721bdfe1ffef9b,0x273e7084e73f0e4f9cffffc9a102f0b860180004e64411084739c0641cf08220f3df88a02e180601ac217cdc7a3fc41d02389004191c07c00108003180803d02,0x3e6300df7fcdf1185f44e94a23f49d29445294a52940d04115294a53e8a52d411e9410694a7e74a5034a7e9ffd274a50f4a53f4a50d4a5294a0681a0434420c6,0x1010a021084c0302089a008322009800131be0403e81044111840104481044080a02098460891617d02008020d846f9b66b08c2398c637cc6421ff37cc0320c8,0x10f421e0404c8d701af80084000630100d202108541080c60202140021023c8e182609828404dc4710f421e84050647339e6508c84c60a339404210fc21098c1,0xa02e180601822104dc47107408e2401064701f00042000c60200f408220d82211840104481044047d1c300c03050809b88e21e8]) (hintWords 512 56 [0xa91844c5a2d1dcea2439d4eae5a15186ac4d30d4eaa630d86cc0603a990e41baa06ea25f0d068be5fa854cea6132d489a6126934ca4126d46a06102984c21e,0x3186c347d3fd70fd5b3e9e8c2613098cf2633e9eab46331984f279309e4f359341a0c668319ecf67a30984c2633198cc6793cd60d0253a0984a26ab0984c26,0x22910c6633198cc684421148a4522984c27db1d88824130986c3603e906be4141a0c8283418984c5a129d2ba263b968484d02d789a05ae9340a624097ab95a,0x29148a7d45d9d128945225128944a25128944a26cc7d239848a45b2984c263319f48f64319148a844211d0884229148a45319148a4522a148a47221848845,0x13dd6e36fb55848374b9dcae16eb01cadb71b8204e569a8d9ec863b1d88bc5e0d06abf6fb7242d15024912da5b20904884522912d84d26936d76a26da6d054,0x31deef01a1224af424399cc4979125e09a05bb980c05d0d136eb721309ed8261309ea4261389c4e271389c4e271389c4c271389c4824b6dd848271209c4e2a,0x4a97c3182b45f703802a152fe4d2a134a97e31df4c6632a014c66cbe06af81e34814c0603206c365f0d18ce41a130984c2613892f424120a89b7a10080ba1a,0x4e98f04633da70f76a3d9ed3c68319a0f27922914f38a3406c37890de20c696c386f0c1b3918f01853186f086031980c6543206f061bb4df8e21a38868be63,0x128944a251309ad826bf8984c5a2d1148a2439890e673469dca980c6984e65a156309a633198cc76b31814c6633198cc67b3d9ecf78b4e9ecc67b3d98cc784,0x2a49249226a870e63492480a4430912cb9126910884d4fe18c663c81113e442211088052218c8844221108861226389a4d31e3c8845136384c4522e304d8b,0x12890459611296779531879481e9de54c61a0d068344c4ee4c3c7b44a2728201064cd81ec906c341a26e483c603018cbc1b3186944a25128944a2511349a54,0x3198cc605309844863cb880ba1b391c8341a])) n49_cfg n49_l6 n49_len6 rfl (by decide +kernel)
def n49_d7_2 := [[BL,ED,FQ,GO,HN,JP,KL,LU],[ED,FQ,GO,HN,JP,KL,LU],[BF,BL,ED,GO,HN,JP,LU],[O,BL,ED,GO,HN,JP,LU],[O,ED,GO,HN,JP,LU],[BL,ED,GO,HN,JP,KL,LU,MD],[ED,GO,HN,JP,KL,LU,MD],[B,ED,GO,HN,JP,KL,LU],[BL,ED,GO,HN,JP,LL,LU],[BL,BS,ED,GO,HN,JP,LU],[BL,ED,GO,HN,JP,KL,LU,MQ],[BL,ED,GO,JP,KL,LU,MQ],[F,BL,ED,GO,JP,KL,LU],[BL,ED,GO,HN,IX,JP,LU],[Z,BL,ED,GO,HN,JP,LU],[ED,GO,HN,JP,KL,LL,LU,MQ],[ED,GO,JP,KL,LL,LU,MQ],[F,ED,GO,JP,KL,LL,LU],[ED,GO,HN,JE,JP,KL,LU],[M,ED,GO,HN,JP,KL,LU],[ED,GJ,GO,HN,JP,LL,LU],[CL,ED,GO,HN,JP,LL,LU],[ED,GO,HN,JP,LL,LU,MQ],[ED,GO,JP,LL,LU,MQ],[F,ED,GO,JP,LL,LU],[BX,ED,GO,HN,JP,LL,LU],[ED,GO,HN,JE,JP,LL,LU],[ED,GO,HN,JE,JP,LU],[AT,ED,GO,HN,JP,LL,LU],[ED,GO,HN,JG,JP,LL,LU],[ED,GO,HN,JP,LL,LU,MX],[I,ED,GO,HN,JP,LL,LU],[AV,ED,GO,HN,JP,LL,LU],[ED,GO,HN,JP,LG,LL,LU],[M,ED,GO,HN,JP,LL,LU],[FI,GO,HN,JP,KL,LU],[ED,GO,HN,JC,JP,KL,LU],[ED,GO,HN,JP,KL,LU,LW],[U,ED,GO,JP,KL,LU,MQ],[ED,GO,HJ,HN,JP,LU],[BS,ED,GO,HN,JP,LU,MQ],[I,BS,ED,GO,HN,JP,LU],[ED,GO,HN,JP,LK,LU],[DP,ED,GO,HN,JP,KL,LU],[ED,GO,HN,IX,JP,LU,MQ],[Z,ED,GO,HN,JP,KL,LU,MQ],[Z,ED,GO,HN,JP,LU,MQ],[ED,GO,HN,JM,JP,KL,LU],[ED,EJ,GO,HN,JP,KL,LU],[EJ,GO,HN,JP,KL,LU],[ED,GO,HN,JJ,JP,KL,LU],[ED,GO,HN,JP,KM,LU],[F,ED,GO,HN,IX,JP,LU],[F,Z,ED,GO,HN,JP,LU],[ED,GO,HN,JP,KA,LU],[DL,GO,HN,JP,KL,LU],[ED,GM,HN,JP,KL,LU],[CM,ED,HN,JP,KL,LU],[BW,ED,GO,HN,JP,KL,LU],[FK,GO,HN,JP,KL,LU],[Z,FK,GO,HN,JP,LU],[ED,FK,GO,HN,JP,LU],[ED,GO,HN,HS,JP,LU],[ED,GO,HN,JP,KC,KL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l7_2 : LevelN true n49_T 7 n49_d7_2 :=
  levelStep_fast (nl := 225) (nx := n49_x6) (hintZip n49_h 2875 (hintWords 32 102 [0x29f10a9fa53ffa7e87a53ffa7e94a53f4fd294fd294a53f4fd3f4a7ff4a7ed4a08339fc41f8bc220ac2108e2108c20082240b22008221080110442153e2f8440,0x320c83de10441fc41f79be4003ff350d487d1ffa28835214fd29fa53f4453f417c5f1185417c4817c5480a02fda9fb2282a0bf617ff445294a429fa5286a5294,0x2c8a20e7a029f051ff07cc83200003f60f8016150470510831800003e210294f8011f000210000f80000002100be200000b785e11fc7320c0002730a0c8ffbff,0x9f47d1f422739bdef319ef9bdefe18dc9ce7f9cfff090262127f27e1f87f9c9cc207fffc080c027bff7ffe8fa3ffffff44228007ffffffe847fffffffffffff,0x5c47f9cfce7445294a7e93a5286a5294a0442a5294a7ff40d0f4a0a96a0a81a5273a0694a53f4fd2940d03fa4e94a52d4a50f4a1a94a5281a06939cff3fffe4,0x286a00c601be2108c20208882368423ff423f0ffd08fbd1f47e08420e84210842108412042409024387fc21c86e10df390ffe10ffe10fffef87e1f17844f105f,0x3180801d02103e210be206c42d8010fc3df843c21422211362b0a04018c047a08066000884137cdf3585411a860180630a9611826a085fffcc6f80c041900,0x3fbdedfc46d1fe7f9fe701f073ffe0be2ff3ff7f37fd801ff83e0f880200000f83e2103e0d801f000df30008f810210042f83f4a7fe0f83e010800003fb07c00,0x37fdfdfcfbd0f43d1f47d0fda1ef43dfcd9ff03f37f843fbe7ffcdfffbffe10fff9fff37ffeff087ffffff9bfeffbdff7b7bdffdff7fdff6840be2e7f860181f,0x5ff9be03010640286a00c601be2108c204370fed1b443fbdff6844042d80c607f9b06fe0f885f4411bdfffbffd08ffffbffffbfa11ffffffdef7b7bdffdff7f,0xc6109060200601802118d4350d4352d6a7ffffffffa1be6a1e8639a9fa7e94a5294a529fa7e9ffffffa1be6a3e8679a9fffff4ffe86f9be6b0a8231806018c2,0x3e2000c0b184617cc6318c6d98c6fa0c8ffcdff98c0ffc4617cdf000c0d9a943180210000dec1f03c08f8388000000001b17c40b08c237fe6f80c6f8840300df,0xfbe237f87f60f8042fec5f17f66318c6decdfdfcdf37c06f98c2b08c6319e831bfc323e031bff31be211800d98c0a53ff07c1f3180210000403e8000003fc02,0x6301007a05f173e2108221184011c4817c40d885b0021f843f0fc3f0f8850f885bd80c6020ff841e8803f007c42f8b7b10850d8010f980606f7fdf21fdbf68,0x3e4411084739c064020882217e2035854150c0300d615041350427ffe642008320c0018c037c42118401405c300c030846e3d1fe20e8108e8020c8e03e000840,0x3f4fa3e8fd11ffd3f4fd0e7a22d4fa29fa7e94fd29fa229fa5294a1fe7fd0fff9e88f9d07a7ce7a53e7a2110e43ffffffce109f873fcfff82108822084601810,0xc0401e811044b104230802209022081fffffffd280047fffffe8ffd1ffffe7ffffffffe7423e847fffe7fff47d1fe73ffe73ffff3fcfa3e8fa11ffff9f8f3f4,0x3fffce7fffffffd3f4f87e1fffff8c7ff17f8220842208821102220842108023090220802c884211044300c03584299884410883a04712008320802000210006,0x2943238000840003800700822000000000444110108350d4fffe8fa273fd3f49fc41106739cfe2f8bffffe1f84fe2388ff84382f0a1cfffe6a1a86a1a93fffff,0x10f43d1f27bfe27842ffa7efa1fe40bc222a2213c4710a62f888240bc2f8be47fc44f88820a84215842108c20082240b2200882244421104411048110441081c,0x832360f00021000630100f205b16e31108c200b6240b62003d4a181e002c2a08e0a210f0210041900000000022208802f0884f789ff885ffbc887f10f409e2,0x11345106a211447e810a05f121161211f4204847ffffcfffffffffffff8c7ffffe86350f4f9be6fd3ffa7ff4087fffffe11405b300c035842f9b68e20e811c48,0x40118481044010446f9be6f9be6b18df37ffffffe739fff31bffffffff98dff98dffffffffcff3fce731cdff98df3fcff3fcfffa1089a27f9fd13fa3e84211f,0x2089a3e815848020c88034000840018c040348104415044230802089020880280a0601801308473411342042401064401f000420002637c0807d01104411085f,0x88b09023a10832002123280204208a028180601822104d04791f40ac240106408220fc2211840104480641000840c80c1301190200210450140c0300c110826,0x288120541504108850140c0300e6b084739a08fa1021200832200f80021001f31be0403e817c50f8ac2104221184017c4817c404051340ac2420c1fa022123c8,0x3fff84210fc3ffffe298be11044108bfff8be2f8be2088211044108822088220d822350d4823e8a20d4853f4a7e94fd114fd05f140461505f1205f15202808e7,0x1c00000e03209ffe410441213fffffe8fa0ff47ce8fa3e8ffd1ffa2d647fffffffffffe8ffd08ffd1fffffffffff47fff47d1fffd1ffffe10843ffcfe10843f,0x190409c42e4e68018042701f]) (hintWords 512 56 [0x2e9773fa90c18c346331ea0c663319a431a7d066f4da5d2602f56da9868341a0d4ec49a3d1687401acf890499ecee7044a8cd974ba18cd66730180c16c3018,0x3008c3e1f1195cc6230f0944824cce614b82b78d069a6d1676dc341a69f4ba1ce6ab53a411ea8ba5d122403018cd0bc306c3198cd85d2ea0554aa409743018,0x3198f49b111ea4401b31180341a3187a826030190361b2f86f61af0d8692daed6a0707543197834673193099acd5930982fd619cce9d3019cce57306ac4623,0x9d06c341a3018041a6dbedb2660c2180c1ae30080c171100827e979d0fcc060306d7686030180c020d2ecf646030180c060d69804060b825e9f4b100827c97,0x31ab4c61addee8c66030174362031868346cdc86840202e86a7620db88b67b11167f2e20c288aaa200d080354aa488835420d06a7bb8106db644c11080d81e,0x2e974ba5d2e974461f0f879593ae0f0046230f704302fe018cc60526ee36a633198d5c630d8683420da1b12c960d878341a2e9c8e41adfefb7bbc0d868c060,0x31974ba6c3618cc681552a8c65d3198f86af31974c65d31974d86c361b3546355174c65d3188cc66ce108e74232e97551c2cd090baa8120909a4d121f49a5d,0xc519ee7cae499cce68128944a251309ae4241208c47a5d27238e23e3088ce2352a954a22528884623e288f88773b88c46231188c46231188cd85d2e9b0c6af,0x26888341a0d068341a0d0683425c5dd4cfa65489b98245288844a51119ccfcf338893a9d3399cce6711888cfce112954a773b99ccfcb3388b9a67e672ccf94,0x122a4b427e38a8542a15090482ae3134542a268900a2426984a00520934c24d02f404020104ec41cf117178822cce632c22269c89a20269c89a7226888e44d,0x2eaa390241217448a859e3550b312174bb7659acc48b3abaa0baa82e974ba5d2e890ba2412090ba24122c8ba242e89552251289cb425139684e5a13897a224,0x372650f175505d542a048a6])) n49_cfg n49_l6 n49_len6 rfl (by decide +kernel)
def n49_d7_3 := [[BZ,ED,GO,HN,JP,KL,LU],[AJ,ED,GO,HN,JP,LU],[EL,GO,HN,JP,KL,LU],[ED,GR,HN,JP,KL,LU],[ED,FW,HN,JP,KL,LU],[ED,GO,HN,IB,JP,KL,LU],[ED,GO,IB,JP,KL,LU],[ED,GO,HH,JP,KL,LU],[ED,GO,HN,JP,KQ,LU],[FM,GO,HN,JP,KL,LU],[ED,GP,HN,JP,KL,LU],[ED,GH,HN,JP,KL,LU],[ED,GO,HN,HT,JP,KL,LU],[R,FE,GO,JP,LL,LU,MQ],[R,FE,GO,HN,JE,JP,LU],[DB,GO,HN,JP,KL,MC],[GO,GW,HN,JP,KL,LU],[DB,GO,HN,IT,JP,KL,LU],[DB,GO,HN,JP,KL,ML],[BL,DB,FV,GO,HN,KL,LU],[DB,FV,GO,HN,JP,KL,LU,MQ],[DB,GO,HN,HV,JP,KL,LU],[AL,BL,DB,GO,HN,KL,LU],[AL,DB,GO,HN,JP,KL,LU,MQ],[S,DB,GO,HN,JP,KL,LU,MQ],[BL,DB,GO,HN,JP,KL,LU,MD],[BL,DB,GO,JP,KL,LU,MQ],[DB,GO,JP,KL,LL,LU,MQ],[DB,GO,HN,JE,JP,KL,LU],[DB,GO,HN,JP,KL,LT,LU,MQ],[Z,DB,GO,HN,JP,KL,LU,MQ],[DB,GO,HN,JM,JP,KL,LU],[DB,GM,HN,JP,KL,LU],[BW,DB,GO,HN,JP,KL,LU],[BZ,DB,GO,HN,JP,KL,LU],[DC,GO,HN,JP,KL,LU],[DB,GO,HN,HO,JP,KL,LU],[BL,FE,GO,IN,JP,KL,LU],[BL,FE,FV,HN,IW,KL,LU],[FE,FV,HN,IW,JP,KL,LL,LU],[Z,FE,FV,HN,IW,KL,LU],[FE,GO,HN,IW,JP,KL,KU,LU],[O,FE,GO,HN,IW,JP,KL,LU],[BL,FE,GO,HN,IP,KL,LU],[FE,GJ,HN,IW,JP,KL,LL,LU],[FE,GO,HN,IW,JE,JP,KL,LU],[Z,FE,GO,HN,IP,KL,LU],[FE,GO,HN,HS,IW,JP,KL,LU],[AF,FE,GO,HN,JP,LU],[EZ,GO,HN,JP,KL,MC],[DH,GO,HN,JP,KL,MC],[FE,GO,HN,JP,KL,LL,MC],[FE,GO,HN,JP,KI,MC],[AF,FE,GO,HN,JP,KL,MC],[AF,FE,GO,HN,JP,MC],[FE,GO,HN,IF,JP,KL,LL],[Z,FE,GO,GS,HN,KL,LU],[FE,GO,GS,HN,KL,LE,LU],[T,FE,GO,GS,HN,KL,LU],[CD,HN,JP,KL,LU,MN],[CD,GO,HN,JP,KL,LU,MQ],[F,CD,GO,HN,JP,KL,LU],[FE,GO,HN,IT,JP,KL,LL,LU],[FE,GO,IT,JP,KL,LL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l7_3 : LevelN true n49_T 7 n49_d7_3 :=
  levelStep_fast (nl := 225) (nx := n49_x6) (hintZip n49_h 2509 (hintWords 32 102 [0x530180607d1e4010647c1e000c60201e40822088c2008224082207c50104c230448b0be81004010622087deffcc6f8500f13f617c473fd06300c60672008841,0x84213263642131b21e673c08421f8421318210842108422f08810040098853013de27fe2f8be00840407800108000001e07802f082a108471082200a62f8a7e,0x2208821084262188601806098c13108427fe6f9b803180420344000c6000c60701a004210a821018c00842100420310c4304c1304c609884213ff37cdc098c1,0xc609884213ff37cdc098c121084f98df084c6f879fff021087e1084c6084210842108420410873f05617380319042109fff0df3738131826307fc0641cfff9f,0xc6f8100fa041106c1108c20082240822020882182609828404c44110f421e84050641084f909f423e1318287bd010842f08426305010a021084c4310c1304c1,0x5120884300c0308462208840848020c82008000840018c0403e811044f884208846100441204410044110c0300c11082622088fa05612008320802000210001,0x80200021000630100d204411144108c20088240882008822180601ac217cc44111f40ac240106410040032216400c98d9020194088227c82118401104811040,0x6108c6ffcc844370dc3f0d977bdef65dff7b2211f220883a102121004190442056120081091f40328410411204211044300c035842f9888223e815848020c8,0x14a0294a57d40ffc1f0000a0000007c1f07c1f0441f0463107c000001ffffff003e0ffc1f07c000001f0000a07c1f0454a5295a5280a5014a5281ff8042ffc06,0x50000003e0f814a52b4a5280a5280a5294a07d5f013ff21c4238106000000000837c000694a1284a503e0ffc1f0000007fffffc00f83ff0294a5054002940,0xc631bea403e00002150942f83e0ffc1f07ff1fffe0f8000f800800100003e0f801f0001f000000201f0001f07c118c41f88000003fffffe007c1ff83e0f83e0,0x2048121f87e1fffff0ffe1ffc3ffffcc6ffff3fffff3109ff9210ffffff9be400047f8be2f181ff9be6fffff00660318c60001f420000009ff90e211c06323ff,0x22008c2409420094207cc8f80021000007c08fa000000000441100a229fc5f143f317c5fffffff884601806108c217fe030106400c607cdf0180230908240ff,0x2807c9f108e831806303ff00a3f123e2120dffa028fa3e822042420c800848fa002fa04280a0601806108d047d0810900419100280010800318080291012841,0x260843f093e641c42f810607fe00001f07c1f8fc51103e08c41f0000007fffffc00f83f307c1f000000000007c1f047ff88620046208c41f8c7e0ffc1ff98c1,0x3ffffc63fffffffffffffe10ffffffebf633fffb19fffeac5afff5a158fafff5afeb5ad6b5ad6b5ffe15ad7ffffeb5ac2baad65595ce304c50ffe12121009421,0x428885ffac4c5fd0bf806318c6007c1ff8c0318d8318fe318c635997f62fe21098ad7d7f5ad6b5ac00f8c605ac2b1ac6b5ac661ffeb1304b6614c1096607d58,0x1d24a529fa7e96fd2ed27e9fa54a5463f8ebf173bf294a49ffd264a5df4a500419094a520499284fd2248be23080290902f8936f89a9118461204817d2268056,0x1400681f003e0fb5a94b5ae4a5cefbbed4a5b294a5273a494a53f4fd2dfa5ca4fd3f4b54afa94a5294e7294a52949fabe96b5296b5c94b9df77da94b65294a4e,0x3ed7252e77ddf6a52d94a5f94a4e749294a7e9fa5bf4bbe9fa7e96fd296b63f8fff1fb9d1fcbf24ffe9025320496b70dc3ffc1202c0bf800b0280b0000094940,0x3e96fd296b40e703f2fc93ffa5bf681ce0481207d206813f8823f02409fb40e038120024048120035b107c00f822d025237386b0496a5801f0017af800a5000d,0x6318d031a11f47ca368d0358d0b18d6518c6b18d78c0c6ff8c6b580601a4092036028160594a05816a028002008007c1b7252e6a52d039c04a5296812efa7e9,0x3e44a49f2253ff93e427fffffc9f27d0318c6818d08fa3e51b4681ac6858c6b18d78c0c6ff8c686a0a31a1685a108020681b1005a3e85a10603d1f42308c2108,0x17f02d635856b5ad6b5842b5a88b5ad604a4e11a469225695fff39a5695a5244a43f27c89ffd29ffc89493ff4a7ffffd3f4fffffffe94fc9f4a484fffff9ffff,0xfad631ffe05a80b02c0b02c0b00000f83ff109625ad7f5ab5f4ad6b5fe6b5afe95fc8959ceb]) (hintWords 512 56 [0xd0827423119bcde542a014d20512184c2615cae448b8e92e170613098454245c6f8c2613087848b7de9356dbc02f0d5fbb3198c4a2512890c6634a98cc663,0x34a548e954a8a986c323b0d86c2611a4d20520904542a60b03a6c020905802a5f9017e415fafd7ebf349a52a695ea54f4954aaf97abd152f57a9e4f088413b,0x1a0d03c1eeb750682a0f0a992340f07868341a0d03c69eb078d21eeab23ac49349a591d56381455d402878d21e34f4d81d462b00924914b100a49349a52a69,0x4a9a4d269349a4d2954a9a4d269349a52a0502a57b22a15060d2050c7603c1e0f0783c690f1a43dd90f1a7b1c61175e762f0f0783c1e0f0783dd7e015e7457,0x1c904743a1d0e8723a2696aa44d2d0e874cc6633c4839edf749aceedb37b951170b886c0a833199dbed16c683434a54d26902814c695349a52a6934a555e95,0x72391c6e36a389b268ad179c2e06fb7dbedf6f9f5bedf6f1e9badd6eb75ba68341a1badd6db71b6dc6db69addeeed5eac5a66779ab55aa10d99dba9f69a039,0x29149d25122914a84522914a452229148b5e2d1245649ae968935c6d371b87c3e1f1b8dc3eb6bbe7c3e9f2b6d9341f5cc7a3eb8dc6e372b8dc6e472390fae4,0x3a9a8d4b1979d0d1b119fc067f088c462328944a25128944a45129114a44529148a8522a144a3e02a3a4a8e9])) n49_cfg n49_l6 n49_len6 rfl (by decide +kernel)
def n49_d7_4 := [[U,FE,GO,IT,JP,KL,LU],[FE,GO,HN,IT,JP,KL,LP,LU],[FE,GO,HN,IT,JP,KL,LU,MU],[FE,GO,HN,IT,JP,KL,LU,MY],[FE,GO,HN,JP,KL,LB,LU,MQ],[CK,FE,HN,JP,KL,ML],[FE,GO,HN,JP,KL,LL,ML],[FE,GO,HN,JL,KL,ML],[AG,FE,GO,HN,JP,KL,ML],[CP,FE,GO,HN,JP,KL,LL],[FE,FV,HN,IE,JP,KL,LU],[BL,CK,FE,FV,HN,KL,LU],[FB,FV,HN,JP,KL,LU],[BL,FE,FV,HN,KL,LU,MN],[FE,FV,HN,JP,KL,LL,LU,MN],[F,FE,FV,HN,JP,KL,MN],[BY,FE,FV,HN,JP,KL,LU],[Z,FE,FV,HN,KL,LU,MN],[FE,FV,HN,JP,KK,LU],[BL,FE,FV,GT,HN,KL,LU],[FE,FV,GO,HN,KL,KU,LU],[O,FE,FV,GO,HN,KL,LU],[BL,FE,FV,GO,HN,KL,LU,MD],[BL,FE,FV,GO,KL,LU,MQ],[F,BL,FE,FV,GO,KL,LU],[CO,FE,GO,HN,JP,KL,LU],[FE,FV,GO,JP,KL,LL,LU,MQ],[F,FE,FV,GO,JP,KL,LL,LU],[FE,GA,GO,HN,JP,KL,LU],[FE,FV,GO,HN,JC,KL,LU],[Z,FE,FV,GO,HN,KL,LU,MQ],[FE,FX,GO,HN,JP,KL,LU],[FE,FV,GO,HN,JJ,KL,LU],[FE,FV,GO,HN,JP,KM,LU],[F,Z,FE,FV,GO,HN,KL,LU],[Z,FL,FV,GO,HN,KL,LU],[FE,FV,GO,HN,HS,KL,LU],[CA,FE,FV,GO,HN,JP,KL,LU],[FE,FV,GO,HN,JN,KL,LU],[FE,GO,HN,JP,JY,KL,LU],[FE,GO,HN,HV,JP,KL,LL,LU],[FE,GO,HV,JP,KL,LU,MQ],[F,FE,GO,HV,JP,KL,LU],[FE,GO,HN,HV,JP,KL,LM,LU],[FE,GO,HN,HV,JP,KL,LU,MR],[FE,GO,HN,HV,JP,KL,LU,MY],[FE,GO,HN,JP,KL,KO,LU,MQ],[AL,FE,GO,HN,KL,KU,LU],[O,AL,FE,GO,HN,KL,LU],[AL,BL,FE,GO,KL,LU,MQ],[F,AL,BL,FE,GO,KL,LU],[FE,GO,HN,JP,JR,KL,LU],[AL,FE,GO,JP,KL,LL,LU,MQ],[F,AL,FE,GO,JP,KL,LL,LU],[AN,FE,GO,HN,JP,KL,LU],[AL,FE,GO,HN,JC,KL,LU],[Z,AL,FE,GO,HN,KL,LU,MQ],[AM,FE,GO,HN,JP,KL,LU],[AL,FE,GO,HN,JJ,KL,LU],[AL,FE,GO,HN,JP,KM,LU],[F,Z,AL,FE,GO,HN,KL,LU],[AL,CA,FE,GO,HN,JP,KL,LU],[AL,FE,GO,HN,JN,KL,LU],[FE,GO,IU,JP,KL,LU,MQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l7_4 : LevelN true n49_T 7 n49_d7_4 :=
  levelStep_fast (nl := 225) (nx := n49_x6) (hintZip n49_h 1786 (hintWords 32 102 [0xd6b5bf003e0fd40a6a9bf5001ff83ea02beaf83e0fabe0f801f0001f07fe0f83ff1244582624f884b56bff22d7ff897ffad5a5fc0b0000b1ad6b5ad6b,0x6e70d2348fe0183e318c63f8fe3fa52d8fc00ffc6e70ff2fc87fffe23025320496b901c370fff0480b02fe002c0a02c00501400681f003e0ffc00681ad683ff,0x502c0b02c0b501400101f003e0da40920365280a90240d039d20013f02400f822d0340948dce1ac125a96007c005ebe002940001296b7ee70dc36a52d90012,0x3e9d2429487e1084210b9c1084214843a0a7ff0000000000f816bf8000007e0003e000000f801f000094ac00304c06b40007c0c0000001800000010016b00c03,0x27f37ddf2fd3ffab1ffad7fffffffffff5fd7ffffffffc3ff87ffffffffffffffffffb9cc67d29f85c94fdcef842e0fd29fffffffc2e0b83a4a7494e93a48581,0x3fffb18cffffffffe95a57ffffec67ffffffeb5a93fffc26f9be94ffe10a5294fdc95ad6bffdcb5ad2bfadcb4a7fffac8b5a92b5ad6b5adcb5ad6bfad6b5a7e9,0x3fffbbff4a7ffffffffbbeeffd29fa53f4fd2c633e9fa7e94e3ffc7ff8fb9d8fe3ff4fffffa463ffffffffffffffffffffffc3ff87fffffffffffffffffffdce,0x63003e0ffc631fc601fc6318c631b06318c1f18ffff83e007d8000000003e000000018c00001f0001ff8fe018c2318c631800118c7f1ad631fd29ffdc94fdce,0x40104205afff5fd6b5ad7fffd6b5fffffafeb2fd6b5ad6b5ad735ad7fffffffffffffffffffffffffffd7fffffffffffff957ffaffff97ff1fc031fc6318c63,0x16b003eb5ac005ad7f22d2b0084b188cb5ad6b5896b000415854b12fff2ffe8fffff47fff2fcbffc3fff8000f83e0f80004a48b1080c180c200d7f02d6012c0a,0x16b5946b5ad6b001ab5ad6b5ffeb5afe95912b5a56b3884b1accb5ad6b5ad6bffc415854b12c7fffc7fffc6302feb5afe05ad635ad6b5ca4b1096228d655ad6b,0x1ff8c63f8c031fc6318c6338c7f1ffffffc03fffe3fa52002d6b4816b5996b5952b5b52b580425816b5ad6b5800d58bebdc5625a46302d6b4816b58d6b5ad69,0xc21a46300fe34806318c6368c69188431306318c0068c632b7f108d8b5fd0bffc0000063fffff67fecfffffffffffffffffffffffe3f8063f8c6018c631801f,0x16a0fc4bfa83f4ad6b5a1cb5adcbfcd2b5ad665ad6b5ad6b499294ac295a5695c20e72d6e4fe7f109625a83f37cc348cc210d6218fff1accb1886b18cc6f9be2,0x3fffad6b5fd7f5ad6b5fd6b5fe61f87fffffffffffffffffffcc6f9be31fc661fc6318c6319be31ffe137cc0318c6318c6300c2488a584493f884b5043f22d7f,0x16632e4210d6b5ad6632fe6598c45a566109635984b5ad6b12d611097ff97ff47fffffe064a48b108c6318c2098c3fffeb32c0602c4b318c6f9be23082b5fe7f,0x1685cfff307e3fa52632d665ad6632569598425996b5ad6b5ec425a46332d6b5800b48d6b5ad6e5fe695a567109635996b5ad6b5ad6110973f8fe618ccbfad6b,0x5ad2949d29aa52b225695a5652ffeb5fd2a4ffe918cc330c6630d2210c631987f]) (hintWords 512 56 [0xb3b6acc4822bc490f0241210e87b2bbd0e872412090d46a1208b642f11c904823bb9dc4723bbddeef771209048241209048229208a481fb31a2ed743a1a2eb,0x177a05c8c790bbce351a8b86231793c8622ef18b98b68188c7cc2e168b45c4479bc889e5f2110884420910884179105e5e3791048643170b870d1f13359a89,0x1d0e84839120e4724446a3489e5f78e8724d6733199ee7cbc9e4ed793c9da40b5bb5daf279105e4f276bcbdbeaf3a71f16af07b3d641f2fabd25420da4a82e,0x20905e4f220bc882f2f4399ccf272b95cae579395c8417239082e472391e4e572395c8391c9047241f70e7dad01c8e8743a2a0e8743a1c904724d2d5b09a5a,0x1a8d46a351af52dc431a8d46afe1a8d46a35798d46bf2f80d486351a8d45af2227cfe5e5eddb45e2f223f489f1f83f121e4ed1285a43168b482e5730e08241,0x817b181741cdc999f21b91084f217bcbe7ea6a19ee2672b907e8fff9351a823b808caecdf4f71d1e71a90d816f218d46bf3f88b46a351a8d46a431a8d46a35,0x84de09ad46a5dc35f5588fc88447efbdf4fd7e891fbdd7ebf5fafd82b4609041223eec2447be9fafd7eb399c2781c0c482481fb6ebf36c904722781893c3f4,0xfc081a9fa49c33ee20fcfebf309bd86990351afe05a2d1a8b7ac351a8d46a2d1a8d7eff61a8d46a35210d7f1f7bd0692504490b7ec2d1fc2e150984de591d5,0x40602d41188c7ff849c0c48c885fdc8442])) n49_cfg n49_l6 n49_len6 rfl (by decide +kernel)
def n49_d7_5 := [[F,FE,GO,IU,JP,KL,LU],[FE,GO,HN,IU,JP,KL,LU,MV],[F,FE,GF,HN,JP,KL,MN],[FE,GF,HN,JL,KL,LU],[AH,FE,GF,HN,JP,LU],[FE,GI,GO,HN,JP,KL,LU],[FE,GF,GO,HN,JP,KM,LU],[BL,ES,GO,HN,JP,KL,LU],[BL,FE,GO,HN,JD,KL,LU],[FE,GO,HN,JP,KB,KL,LU],[ER,GO,HN,JP,KL,LU,MQ],[F,ER,GO,HN,JP,KL,LU],[BD,FE,GO,HN,JP,KL,LU],[BL,FE,GB,GO,HN,KL,LU],[BD,FE,GB,GO,HN,KL,LU],[CQ,FE,GO,HN,JP,KL,LU],[FE,GO,IV,JP,KL,LL,LU],[BL,FB,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,KU,LU,MN],[O,FE,GO,HN,JP,KL,LU,MN],[BK,FE,GO,HN,JP,KL,LU],[FE,GO,HN,IA,JP,KL,LU],[F,BL,FE,GO,JP,KL,MN],[BL,FE,GO,HN,JL,KL,LU],[BL,FE,GO,HN,JP,KK,LU],[AH,BL,FE,GO,HN,JP,LU],[FE,GJ,HN,JP,KL,LL,LU,MN],[F,FE,GO,JP,KL,LL,MN],[FE,GO,HN,JE,JP,KL,LU,MN],[FE,GO,HN,JL,KL,LL,LU],[AW,FE,GO,HN,KL,LL,LU],[FE,GO,HN,JP,KL,LH,LL,LU],[FE,GO,HN,JP,KL,LH,LU],[F,Z,FE,GO,HN,JP,KL,MN],[Z,BY,FE,GO,HN,JP,KL,LU],[FE,GO,HN,HS,JP,KL,LU,MN],[Z,FE,GO,HN,JL,KL,LU],[FE,GO,HN,JP,KD,KL,LU],[FE,GO,HN,JL,KD,KL,LU],[BK,FE,GO,HN,JL,KL,LU],[FE,GO,HN,JL,KL,LS,LU],[Y,FE,GO,HN,JL,KL,LU],[AH,EE,GO,HN,JP,LU],[BL,FE,GO,IG,JP,KL,LU],[FE,GO,IG,JP,KL,LL,LU],[BC,FE,GO,HN,JP,KL,LU],[Z,FE,GO,HN,IG,JP,KL,LU],[BL,FE,FY,GO,HN,KL,LU],[Z,FE,FY,GO,HN,KL,LU],[CR,FE,GO,HN,JP,KL,LU],[BL,CN,FE,GO,HN,JP,KL,MD],[F,BL,CN,FE,GO,JP,KL],[FE,GK,GO,HN,JP,KL,LU],[F,CN,FE,GO,JP,KL,LL],[CN,FE,GO,HN,JE,JP,KL,LU],[F,Z,CN,FE,GO,HN,JP,KL],[CN,FE,GO,HN,HS,JP,KL,LU],[FE,GO,JP,KL,LF,LU,MQ],[FE,GO,HN,IX,JP,LF,LU],[FE,GO,HN,IX,JP,KL,LU,MO],[Z,FE,GO,HN,JP,KL,LU,MO],[FE,GO,HG,IX,JP,KL,LU,MQ],[Z,FE,GO,HG,JP,KL,LU,MQ],[FE,GO,HG,JP,KA,KL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l7_5 : LevelN true n49_T 7 n49_d7_5 :=
  levelStep_fast (nl := 225) (nx := n49_x6) (hintZip n49_h 1835 (hintWords 32 102 [0x129c7fe007f03c7c7fc7fe3fffff1a5294a56bffd695fd7f5ad694ffe45a56b5aeab5ad6b5ffe45afeb569294ad6b5a3eb5afebffd2b39d6b5aeab5ad6b5a94b,0x104a500419094a520499284fd2248a0230802c0902f893012446118481204c603e217c42f8129ffeb51fd2300c03fa53ff801f1ffe348d236300318c7f1fc7f,0x63ffcc8320000008068002101083180000022101295a56b02d2b4ac0b02ccb5ad6b1080016c4b4a5695adab4ad2b62c4512d635996b5ad625ad7ff882259929,0x5612d635996b5ad6b5842b1284b5ad62488e61a469225695c2139a569589220fc864a486108cb1186318c6c59966308c20ffe358d601ad600406212c4518cc3,0x6318c63c6063bfc63ffc7f58c6b5ac0018fe368c0300fe318c631ac6518c781fc7fffc63180041a460109631fc6b10d6108c4a10c695ad6b44d6b5a10959d0b,0x3f7392c624210840406d6b18d0502c80581605ad600001f06ffff8000f80000012922c4202c0609803584cb5804b00841ffc7ff8c6318c0018fe368c0300fe3,0x3fffffe45917ff88220b9df18c600106b524630084318dc358c6b0884317cc3ffc5fffc49111296114248be2f981f627e2fa88e7382ef843f0ffe1225243ffe7,0x1ce1ac6b00d6b003e3ffc6348c601806358ca318dc318c63f8fe3739ce717ff72fee5b9dffffee77feb5b9ce739ce739d370d6921c42f8c26fa57f73bff32c2b,0x3fffffffffffffffffffffffffffffc424fc40fb15afb9c64190007d2902106324004fc420000000040139cefbbffffffffffe94fcfff9fff7392c627ffffc63,0xdf31826098df37cc6318c6035204ffe007c00001c370fff07c0007c006000307c0300220f801807c00f83ff01be6198691913f627ffffffffad7ffffe52ffff,0x128493fffffff1e23f1485fffd6bffe235fc4b493fff892267d861987fffd7f5ffe41117ffabe20883f0ffffffd3f17fff11fe64a7e6f98dff9be631bec49931,0x3fffb9dfffccb4b9c211dcb1998e1800318dc3f956e5bbfff89c208c6018c6018c6007c1ff8fff18d231b86318d8318fe3f8fe318d8318f1f18e3f18d1ffffe9,0x1ce70c03fb9df6380377dc3000c08bbee761df003e018dce1fc6300c63003e3ffc636a46300c0318dc318c63f8fe37252e701df739ce000631b87ffffe370ddf,0x100ca05f17c461005f1205f103e280be611ac24585f40be016402c7c4318063180631801f07fe3ffc636a46370c63f8fe3f8c6360c63c7c638fc637252e18dce,0x1235804218c651ac635842312843192042ef652c3e8294b0210a4814a56421086ff0db8ae298a62ffff990bf24205284813118c300c0fa3c8020c8f8320018c0,0x129108eb3246b0a56b4a5691082380c6018c631801307c6320c6300c7f18c6320c631ffe328c6b18d6b580031906318c0518c6b190631cca248a0527c0022463,0x11382c915fc89ffc6648fff5ae1f8421bfc37f2c0a5294a52a5294a5225904248d261ad25589295c2020892b5fe7ffb9d082d652ffe5294b32947f20c7f9ac69,0xe32c63f986618c63198df37e132ba059fcc6f97f39944914e261a465fcc6330cc310bff5ac633182609868414a4214a5294b0fc3ff8421087e0f493fffa489]) (hintWords 1024 51 [0x43458d10784310c4310c6719cda1f0544443827c9f3c10f43c9f43d0f7ed0f3c08727c8727c8721c8743c4421c871109c408d9409102710e0d8ed408d419c67,0x1fc0b42d42d0b42c2d0b5e60b42e31581330187fde5061807f9fd061fc7901845de30b8180601845d7c0b4430b5e210c430b9160e0d140c4310c2e0e0d140c43,0x9d2651b15cd438898350d4350d4388d43510080183288a24390e0b82e7a0e60b81806119464180610e43919390e44642e0e044110874610279c34609180d1ff,0x11a135882490b350d434d0b4718706838110cc350d434ccc3c0871118617c36132010bc4c6151b46d1b46d1b46dff8051b8011b2711b7a91b46c572745726584,0xd14798f6385a0e438110cc8091d11087298d6808247bc4e2998d7b98c091ed62dff364682350e4390e0d8d4350d30d90e438367ad1a1344d17d891345f43836,0x1920d43531605288a2288a2288a22884d1345401591168390e044332044744421e033302b21c4433ccc0b8381104421c9f330d17eccc3451e64087110d1478cc,0x20a6581a292094f20a08a094f209489952a207359218202008a068219346d200d43522489814c5096070d43548206])) n49_cfg n49_l6 n49_len6 rfl (by decide +kernel)
def n49_d7_6 := [[EM,GO,HG,HN,JP,KL,LU],[FE,GO,JP,KF,KL,LL,LU,MQ],[FE,GO,HN,JE,KF,KL,LU],[AD,FE,GO,HN,JP,KL,LU,MQ],[BL,FE,GO,HN,JP,KA,KL,LU],[BL,FE,GO,JP,KA,KL,LU],[BL,FE,GO,HJ,HN,KL,LU],[BF,FE,GO,HN,JP,KL,LU,MD],[BF,BL,FE,GO,JP,KL,LU,MQ],[F,BF,BL,FE,GO,JP,KL,LU],[BL,EO,GO,HN,JP,KL,LU],[BL,FE,GO,JP,KL,KU,LU,MQ],[FE,GO,HN,JP,KL,KU,LU,MQ],[FE,GO,JP,KL,KU,LU,MQ],[F,FE,GO,JP,KL,KU,LU],[FE,GO,HN,IX,JP,KU,LU],[BL,EU,GO,HN,JP,KL,LU],[BL,FE,GO,HN,JE,KL,LU],[O,FE,GO,HN,HW,JP,LU],[O,FE,GO,HN,JP,KL,LU,MD],[O,BL,FE,GO,JP,KL,LU,MQ],[F,O,BL,FE,GO,JP,KL,LU],[O,FE,GO,HN,JP,KL,LU,MQ],[O,FE,GO,JP,KL,LU,MQ],[F,O,FE,GO,JP,KL,LU],[BL,FE,GO,HW,JP,KL,LU,MQ],[BL,FE,GO,JP,KC,KL,LU],[BI,FE,GO,HN,JP,KL,MD],[BL,FE,GO,JP,KL,MD,MQ],[FE,GO,HN,IX,JP,KL,LU,MD],[Z,FE,GO,HN,JP,KL,LU,MD],[FE,GO,HN,JG,JP,KL,MD],[BL,FC,GO,HN,JP,KL,LU],[B,FE,GO,HN,HY,JP,KL],[BL,FE,GO,HY,JP,KL,MQ],[BL,ET,GO,HN,JP,KL,LU],[BL,FE,GO,JP,KL,LL,LU,MQ],[BL,BS,FE,GO,JP,KL,LU,MQ],[BL,FE,GO,IX,JP,KL,LU,MQ],[Z,BL,FE,GO,JP,KL,LU,MQ],[F,BL,FE,GO,IX,JP,KL,LU],[F,Z,BL,FE,GO,JP,KL,LU],[BL,EM,GO,HN,JP,KL,LU],[BL,EY,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,KS,LU],[P,FE,GO,HN,JP,KL,LU],[BL,FE,GO,JP,KL,LI,LU],[BL,FD,GO,HN,JP,KL,LU],[BN,FE,GO,HN,JP,KL,LU],[BJ,FE,GO,HN,JP,KL,LU],[BP,FE,GO,HN,JP,KL,LU],[BG,FE,GO,HN,JP,KL,LU],[BL,EH,GO,HN,JP,KL,LU],[BL,FE,GP,HN,JP,KL,LU],[BL,FE,GO,HT,JP,KL,LU],[BL,FE,GO,HN,JA,KL,LU],[ET,GO,HN,JP,KL,LL,LU,MQ],[ET,GO,JP,KL,LL,LU,MQ],[F,ET,GO,JP,KL,LL,LU],[ET,GO,HN,JE,JP,KL,LU],[M,ET,GO,HN,JP,KL,LU],[ET,GO,HN,JP,KL,LU,MQ],[DE,GO,JP,KL,LL,LU,MQ],[DE,GO,HN,JE,JP,KL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l7_6 : LevelN true n49_T 7 n49_d7_6 :=
  levelStep_fast (nl := 225) (nx := n49_x6) (hintZip n49_h 1267 (hintWords 32 102 [0x1c630c6318cc6f9be3f9863184c318c6318d6330fff308c384ca248a0524442420635ad6b31be6f941f87e1f44c631a08398ce818ac218c6340c6318d0810443,0x3ff8421012445438b0893f337e14a7e7f01906400000101f002c2a08e0a2106300000044207d08fffe5315df87e1f47d631ad6b423e8fa0631a06b1846318fe3,0x16b5801f07c6210d6208c661ce6340c63180041cc60108631986318c61108631986217fe3318c130508221085951f87fff421088210842108420a5212102961f,0x63fc21fffd08fa3e44211f42110421084210847ff087e1f21210212102421f84208f9049111248fd1f9ffff37e05715df9fd1fffe7107c63f807f18c7ff8d63,0x6118c630008348c0300c6370c6318c2308c6370c631b8630027f1245389969197f3739cefffff739c5ffdc5003ff18c6e18c6e7386318c600386318c0170c63,0x27f414c699a0574fe5818d337e05f81df2c1c573bff9fcdf7420f99906400000101f00042021063000000442014a52ffff990852b9ce280031fca328c6318dce,0x82489a659865284855fccb294bf62febffc41107ff7386118c630008348c0300c6370c6318c2308e731a06318c0020e630084318cc318c63088439a27f5a1df,0x41738c8320000008948002101083192002422101ce298c59ffff214a40902529887840e52fffff93ff214a318c60010691004218c651ac63584231284318869,0x8348c0210c6330d631ac2210ca0000834800210d6230d603096002c22101ce18c00209230084318dc358c6b0884373bff8408910c821116930d6132d6cfac22,0x16b000831096220c661b9c641900000040084840500308a5320c8000000008028002101083180000082100a5280c832000000802800210108318000002210000,0xc217fe6f80c0419003180637cdf108461010446d0847e1f47d087a37042107421084210824084812048721c86f7ce43f0fc37f86c5f113e41711cff0a51ac6b,0x21f87e1f87ffffc3f0ffe1f8410817c5c300c021088223909f380f8041107e42136216c0087e1f10a101089b15850200c6023f0403f00044209be21180601842,0x84601806108c217fe030106400c607cdf31806008c2423f03fe1f]) (hintWords 1024 51 [0x34845a18420f0d2106803f069250b42283d9f0bc2d8382d7f02d7c60e7d9f00d02d0b42d0b59d8359c2e20c66e0b8319a0bc2f6641a82d980b597068d408c20,0xff15c570b42d0b42d3cc18060340902d0d20e6aa0c83c346a4d418c2d3ccc9848ba82c350d43469e100b6120b42d7fdf87cda6164227ddf2694204f1a468822,0x228553b0bc1e0781e0781e0781e0781e07a1515d3a15c634ac1e18c6318d2b1321484c4c4ec1a8509d15e1315d3a18c630782d2402d3cc18060ff4a92a])) n49_cfg n49_l6 n49_len6 rfl (by decide +kernel)
def n49_d7_7 := [[AT,DE,GO,HN,JP,KL,LU],[FE,GJ,GO,JP,KL,LL,LU,MQ],[F,FE,GJ,GO,JP,KL,LL,LU],[FE,GO,HN,JT,KL,LL,LU],[FE,FZ,GO,HN,KL,LL,LU],[FE,GO,HN,JE,JP,KL,LU,MQ],[FE,GO,JE,JP,KL,LL,LU,MQ],[FE,GO,JE,JP,KL,LU,MQ],[AT,FE,GO,JP,KL,LL,LU,MQ],[FE,GO,JP,KL,LG,LL,MQ],[M,FE,GO,JP,KL,LL,MQ],[F,FE,GO,JE,JP,KL,LL,LU],[F,FE,GO,JE,JP,KL,LU],[F,AT,FE,GO,JP,KL,LL,LU],[BX,FE,GO,HN,JE,JP,KL,LU],[FE,GO,HN,JE,JP,KH,LL,LU],[FE,GO,HN,JE,JP,KL,LG,LU],[M,FE,GO,HN,JE,JP,KL,LU],[FE,GO,JP,KC,KL,LL,LU],[AU,FE,GO,HN,JP,KL,LU],[M,FE,GO,HN,JG,JP,KL],[FE,GO,HN,JP,KL,LJ,LU],[FE,GR,HN,JP,KL,LL,LU],[FE,FW,HN,JP,KL,LL,LU],[FE,GO,IB,JP,KL,LL,LU],[FE,GO,HN,JF,JP,KL,LU],[EH,GO,HN,JP,LL,LU],[FE,GO,HN,JO,JP,KL,LU],[FE,GO,HN,JH,JP,KL,LU],[FE,GO,JC,JP,KL,LU,MQ],[FE,GO,HJ,HN,JP,KL,LU,MQ],[BS,FE,GO,HN,JP,KN,LU],[FE,GO,HN,JP,KA,KL,LU,MQ],[FE,GO,JP,KA,KL,LU,MQ],[EV,GO,HN,JP,KL,LU,MQ],[FE,GM,HN,JP,KL,LU,MQ],[BW,FE,GO,HN,JP,KL,LU,MQ],[BW,FE,GO,JP,KL,LU,MQ],[Z,FL,GO,HN,JP,KL,LU,MQ],[Z,EM,GO,HN,JP,KL,LU,MQ],[EM,GO,HN,JP,KL,LU,MQ],[FE,GO,HN,HS,JP,KL,LU,MQ],[FE,GO,HN,HX,JP,KL,LU,MQ],[FE,GO,HX,JP,KL,LU,MQ],[FE,GO,HN,IY,JP,KL,LU],[FE,GO,HN,IX,JP,KM,LU],[AQ,FE,GO,HN,JP,KM,LU],[FE,GO,HN,IZ,JP,KL,LU],[EF,GO,HN,JP,KM,LU],[FE,GG,GO,HN,JP,KM,LU],[FE,GO,HN,IZ,JP,KM,LU],[AR,FE,GO,HN,JP,KM,LU],[FE,GO,HN,JB,JP,KL,LU],[F,FE,GO,JP,KA,KL,LU],[FE,GO,HN,JP,KL,LQ,LU],[F,EV,GO,HN,JP,KL,LU],[F,FE,GM,HN,JP,KL,LU],[F,BW,FE,GO,JP,KL,LU],[F,EM,GO,HN,JP,KL,LU],[AS,FE,GO,HN,JP,KL,LU],[F,FE,GO,HX,JP,KL,LU],[BX,FE,GO,HN,HS,JP,KL,LU],[I,FE,GO,HN,JP,KA,KL,LU],[J,FE,GO,HN,JP,KA,KL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l7_7 : LevelN true n49_T 7 n49_d7_7 :=
  levelStep_fast (nl := 225) (nx := n49_x6) (hintZip n49_h 1533 (hintWords 32 102 [0x3e0180600001f07c00c030007c1f000ce34cdf318c631bff37cc637c06300c6f9be6304c131be6ffcbffffff1080637cc601806018c211842418080180611802,0x3fff94a5294b0fc21087e1f2a0a52c08442205294a5dee1086ff0dfe1fffff0814a4214b087ffffffff87fff30d23fffeef81a0f83e007fe0f8000f83e018060,0xb5b80b0084e0008006c004140320080000a3180000001f06cc9ffcc330d261fc66318c330ffffffff198c3fa3fffa10422d0847ffffffffffffffffffffd1f,0xc6318a5314c63158637cdff9be6304c131be6f886920922318c61187ffc9665fe4c599623082637cdf109290392903800738c6319ce001c9118621386610d6e,0xc6f9be23082671886d98c6318c8298a6304c1318c5f98df37fe6f98c1304c6f9be64a486dad6619865298a65996000166580ca328c60982637cdf338c436cc6,0xc6118431145b300c030846d95052a0e54010646c0500042000c60200540be2fd84211c4230802f8902f8806d98c648866108c249865298c62acc132cbf62ccb,0x3eb5a10841d1f4a50818c4218fe51247077ca5294a5840a521210297ff7fc69309237084318c6b72c631ac6b0004e10c69108c348cc210c421986b32c631ac6b,0x1222212b58922f98691a6095a570839c95a5624883f9a102708e6719ce7388e43910839df738027083f27fe73906421c9f27ca518e1fffffffffe61a48927fe8,0xc1705ce77ca573bff02521491c412509443e8408e239866190844111084e7f1fc620883f21093f8be284233f8a22840884084633bff985c8139c843a1073908,0xc35996358d6637cdf1184318cc672526318425980b5980b00846318c9480c61080b32c0b32cc609822308021186919842188435996358d66308c21b9ce398ce,0x169581605996b5ad6210002d896280b6601806b085f36d1c41d02389004191b07800108003180807902d8b71888461005b1205b1006210cc348cc31144318843,0x45118c25986630d665ffec5996637cdf1184111846018c672526318425980b5980b008463084632520318420180b32c0b32cc6f9be2308094ad2b109605ad69,0x107420561210e419084011f4042817c48409297204b1150832d034390b12d0862d0b77d4812041405082116847fffffffffffe73ffe7ffc63fffff318c948cc6,0x1081a0c342068f8c2140be24226e77d08421c84216e72102b0908321084256b5ad0e5ad684257f42c5612d635996b5ad6b5842b1284b5a1ce42108439047210e,0x3e73107f3dfe73144618c67ba11f411227396872feeffdce39dce718df739ce7000e4a4c3708a27386612d6602d6e02c0213888421089a09f42104220e840ac2,0x193f]) (hintWords 1024 51 [0x2166d4576d0a70813c0882275c206cdab0804c85a1584db208a0f08db10e04d350d434d160d8361002f6c05f134d4350d30b4404b5af06a00351ae4b0ff6b41a,0x346f81a6f41a0d836101306f01a350d4335ba069b9859b808822130200884c0813c0802229e0880422089b76b0224f0220882208822088220882208a146d84c,0x2187342f0b42308dc84d5350782409024405d9105d84d01e0886785c3f4f0d53542308dc508c23089c41b05d831c2108427041a0681a068cd6fc1a4c4fe3344b,0x21774067080a82746719c2d1a1358690210534865020889d2746719dcf19c6708c2219c222c022354d519d372749d7386786022])) n49_cfg n49_l6 n49_len6 rfl (by decide +kernel)
def n49_d7_8 := [[C,BW,FE,GO,HN,JP,KL,LU],[Z,FE,GO,HN,JP,KC,KL,LU],[I,EK,GO,HN,JP,KL,LU],[BT,FE,GO,HN,JP,KL,LU],[FE,GO,IB,JP,KL,LO,LU],[P,FE,GO,JP,KL,LI,LU],[FE,GO,HN,JP,KE,KL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l7_8 : LevelN true n49_T 7 n49_d7_8 :=
  levelStep_fast (nl := 225) (nx := n49_x6) (hintZip n49_h 181 (hintWords 32 102 [0xc62fcc6f9bff37cc60982637cdf109084252458848199031096c42d021041ef0000a53e0047c03800298800003e0f80000002700a620026513843193e842604,0x19297184232c4618c631b16659be6308c2094a52ccb3fffe42948599e10f94bffffe427ff7ffc8671886d98c6318c8298a6]) (hintWords 512 56 [0xfabcc30186a3fe552a7f860ae572e4c5fccd258d3a41a3198cc739])) n49_cfg n49_l6 n49_len6 rfl (by decide +kernel)
def n49_d7 : List (List Nat) := (((n49_d7_0 ++ n49_d7_1) ++ (n49_d7_2 ++ n49_d7_3)) ++ ((n49_d7_4 ++ n49_d7_5) ++ (n49_d7_6 ++ (n49_d7_7 ++ n49_d7_8))))
theorem n49_l7 : LevelN true n49_T 7 n49_d7 := (LevelN_append (LevelN_append (LevelN_append n49_l7_0 n49_l7_1) (LevelN_append n49_l7_2 n49_l7_3)) (LevelN_append (LevelN_append n49_l7_4 n49_l7_5) (LevelN_append n49_l7_6 (LevelN_append n49_l7_7 n49_l7_8))))
def n49_x7 := toC16 n49_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len7 : 519 = n49_d7.length := by decide +kernel
def n49_d8_0 := [[ED,GO,HN,JP,KL,LU],[DB,GO,HN,JP,KL,LU],[BL,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LL,LU],[FE,GO,HN,JP,KL,LU,MQ],[Z,FE,GO,HN,JP,KL,LU],[I,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LU,MY],[DT,FE,GO,HN,JP,KL,LU,MQ],[FE,GO,HB,HN,JP,KL,LU],[FE,GO,HN,IC,JP,KL,LU],[FE,GO,GV,HN,JP,KL,LU],[CB,FE,FV,HN,JP,KL,LU],[BL,CB,FE,GO,HN,JP,KL,LU],[DQ,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LU,MG],[FE,GO,HN,IJ,JP,KL,LU],[FE,FP,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KY,LU],[FE,FR,GO,HN,JP,LU],[FE,GO,HN,IL,JP,KL,LU],[FE,GO,HN,JP,KL,LU,MH],[BL,EA,FE,GO,HN,JP,KL,LU],[EA,FE,GO,HN,JP,KL,LU,MQ],[FE,GE,HN,JP,KL,LU],[CI,FE,HN,JP,KL,LU],[FE,GO,HN,JP,JV,LU],[AB,FE,GO,HN,JP,LU],[FE,GO,HN,HU,JP,KL,LU],[FE,GO,HN,JP,KL,LU,LY],[AK,DG,GO,HN,JP,KL,LU],[AK,FE,GO,HN,JP,KL,LU,MQ],[FE,GO,HN,IM,JP,KL,LU],[DA,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LU,MI],[DB,ED,GO,HN,JP,LU],[BL,ED,FE,GO,HN,JP,KL,LU],[ED,FE,GO,HN,JP,LL,LU],[ED,FE,GO,HN,JP,KL,LU,MQ],[Z,ED,FE,GO,HN,JP,LU],[ED,GO,HE,HN,JP,KL,LU],[CT,ED,GO,HN,JP,KL,LU],[ED,GO,HN,IM,JP,KL,LU],[CW,ED,GO,HN,JP,KL,LU],[ED,GO,HN,JP,JW,KL,LU],[DA,ED,GO,HN,JP,KL,LU],[ED,GO,HN,JP,KL,LU,MI],[DM,ED,GO,HN,JP,KL,LU],[ED,FT,GO,HN,JP,KL,LU],[ED,GO,HN,IW,JP,KL,LU],[BE,ED,GO,HN,JP,KL,LU],[CE,ED,GO,HN,JP,KL,LU],[ED,FV,GO,HN,JP,KL,LU],[ED,GO,HN,JP,JZ,KL,LU],[AL,ED,GO,HN,JP,KL,LU],[CG,ED,GO,HN,JP,KL,LU],[ED,GO,HN,JP,KL,LD,LU],[S,ED,GO,HN,JP,KL,LU],[ED,GN,GO,HN,JP,KL,LU],[ED,GO,HN,JP,KL,LU,MN],[E,ED,GO,HN,JP,KL,LU],[CN,ED,GO,HN,JP,KL,LU],[ED,GO,HG,HN,JP,KL,LU],[ED,GO,HN,JP,KF,KL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l8_0 : LevelN true n49_T 8 n49_d8_0 :=
  levelStep_fast (nl := 519) (nx := n49_x7) (hintZip n49_h 6524 (hintWords 32 102 [0x1ef7bfeafabeafabeafabeafaa2a8a8e739d4751d4752bff510e720661207e709ce47fc8739fe73fc217935926759d6421d6759d102409ce708421384e1c0721,0x2128ca3f8c0300c7f18fe328fe3286417fc00f846108ca1f8461f8c8568dbf20ce0b0ec038ca51842150d8360d430854357c233c627fc63f39ce77c62f39ce7,0xa839d07414472a008320a0f818050982500021000630100fa052116f750822508e7088e23885f39c423080238902f8800900a11846018065797e52fc00284a1,0xa5f94bf2b9c52952a4b1254a5294fd3f4fd2e49525494a14a92121129246248fc91738852148927d241360d110a514045294a2300c009ac208be6308462bd1f,0x42f9c22118431044810443241a26c0820844738ca8b0be82894360983508e138942baae2088a5494ad4b52529129205cd485257392973beef9084210a921485,0xa190461f8c2149c0d1d80d19083295a3934a350d8360d43385a150eea6b4231405030cc3f84c111c7047d0810903418701fc6010863f8c7f1a07f1882209c41,0x42481264a13f4ddaa1044a11da1109222444211c423080220902209204a4840b82920dc370c89492400146e70d2348c0300c6318ca3f8c8948631002611b9c3,0x12989129490a94852b6a5214ad294a7e9fa669724a97a529225ad49082209a921c813344117cc64a5c6108d24144d115044a508109004190c4a84c129294a520,0x6c1b0601806c18d831b06c184611b06c1a82a0dd400682a1e8375046a0a82a1e821ee94a08c610b0235ac0949c2348d244ad2bffe6f4ad2b4a5a95248948521,0x18c6318c2b18c6318c204815282a38421084aa0854a085410a821605810341fa8461f8c171dc037b5aff801f78c2f08c9a68dad20ce0d0ee0d0d8c1975a1bf45,0x21085410002118421084230842108fa10842108463084646b48168481384e42354a5108a51d4a51d4a504210fd446b48739cef085e10848c6118c6318c0854c,0x2108421085410a821084206808108c24180e3080646b487000ff184211842a184241840a1840a1842308543084a32286c60c0300d831846360d8360c2308d83,0x2a08d41f8423fb5bf08421f843f08421fb5bfffffff84210855f52bed52bea529416054a528210854108421084210842108421086ea08421085410a82108421,0x2038c211842f184251846c1846a18421184211ffe1085f3f843f0ffe10846108ca1907e0007e3086a108ca1787e118c8d690fff9c2f087ec67c210854178421,0x12908624090810b9c120481484890480408c2300c03214a4380051842128c8390c0300c6118f4328f03084213840008461084230842118423085a308483080e3,0x2a5046a0a8230a8610a4846a5a9210844b5240b9a90a48e7252e71dc7210a92a48421529210a5294ae7148952589225294a5a96a5a9724a92a4840a48908481,0x15f08c1107c2308c171dc0324da36c483382e3b80e35286f8c5ff003ef185e11846109de51cc711806018c631b06a1b06a1bc6f1a82a0dd4005c2a1854119461,0x24118060194a52fc0028ca1094651c8601806350c6a1946f190ad1b7e419c171dc07194a3295e30842350d8360d4328541ba800b85430a823285411854350c21,0xe539caa39d45928aa3a8e539eea2a94a51d4751ce5948a5948b7bdee5294a72dcaf2bca5548b755d5f57d4553ca5928b751d573a8ea394ea2a94a5024028643,0x1e439ce7fbc217bc210935826358d6021d330ad330ad6358d102409ce139c21084253842a38427084e10e03809652294a52bcaf295522fd5f5154f2965229ce7,0x252939d222549624892252d4a5a96a5a9725a96a4840a489084814a421890242042e704812052122487390330902709c846fdbf210e739ce739d5f08421bbc8f,0x6018c6f28c7f78c6318c61190711806018c6118c63184231dc231846350c7718c2318429211a96a484225240b9490a48e73529239c771c842a5a92108949252,0x210842a0a82ae87aa0c480880e1184642122427ff37fc7f190240c48473885290291b524090644a49f27c912148f2249f4b9c30be6308c631800318c251c860,0x3ef6b5ffbdfef085ea0a83750557084210a82a0b18c6318c630216318c6058c0de31f8621986e1fbe317fef7fbc217f5515755d57c215755d55d4157c3750557,0x378c6e7086f7bdeeabdd570aaea09e3138621984e13be3179ce73bc217fd5151d4757c2153d4f55d4151c27505470dc2109c2a0a82a386ea0ddadf85a1986e1,0x3f08424d6098d6358087ecfabecc2bffd63ef2048709fe1f9c2108425f842af843f087e10e038086219be317bc217cd515542153d4f5282a084210a82a0a82a,0x1294b52d4b52e4b52d490840a489390212102949021890242042e7048120521224873903f0903f0fc846fdbf210ff3fcff3fdff084212fc8fffde43fcfff8421,0x842109ff9084711c4738e47108e511c4239e47288e211c4210214908d4b52421129205cd48524705c90a5cefbbe42152d490844a49294a5273a444a92c49129,0x224711ce27cae705266a5c1719c94bbeefb9ce295cefbdce4bbe92388e711ce739df77c8e710ff3ffee77c8e7130ac2b0e72beac7c2109c8421093239c421084,0x210935826042d6021d330a1304ad631ac63571044709c4211c420883728822508e708ae20844708441105ce338c7338ce711ce713ff73bee72aee239c1705ce,0x4110c21688212082238822508211843f104251046c1046a11c21104410882211c440cc2408847209bf68884508a2388e2f882108bff23dff790e7108e77842f,0x8208882390222082911021888422084e1044110441124471102308c20108e327e64388471842320f030084318463d0f03c0c41104e210822104210882310441,0x9f3842751cea79d4a5294739c214904a13444109a91108173441111ce4a5ce108e42144d11084225a924842949ce9112a13044491296a52d1092d4b92d4b524,0x23084650bc230fc600123121fe2f88e7f85e10ab3950421b881717c2100421f887f17c21186212123123c21791582602156158510240842109c270a83809151,0xffbdd4238aea11c5711ff711ff711ff711ff711ff711fe517c45fbce217c5f28be22fc5f17ce71042f9fde1085e1ffc3f0bfe1000200841f0fc200fc050c83f,0x912449c2449127885288290b522090252112d4909124dce214a427de42249f49082f8b7ffff7ff885ffedeffbf6739dfffbf7ffefe217ffffffffffee23fee2,0x41104410844110441104410845f14c41387ff17fe2f8be20883715c3710441f8a24144470c4339fc8424484fffff7cdf956557e08240dfc2090242109189091,0x33910b59c8439ce739084220883fc08580fc4110441ce0591043908421087ff9fc21087ffffc21087e1fffffb8821b88210882108821b8821b8821b8821b8821,0x84d0b1820b02d0b22d0b0008820d0b18d0b18d082106722178440f8240fc4239c9ef10e717c47f843f20b59c8884c8b42c8b42c882108b59c8b59c8b5926724,0x31ac635f1044709ce21044179c4f104270844110447110200801f108e027fe439c5f11c0108080c830010b4000000c8320f8822c054a10822008220e421c8820,0x2f10428d6b22ce3423bc423888198481f88473905fffc4421ce711c5f3fc4717c410845ff93efffc8739ce2f88e7f842f08424d609810b5808759c685916b58,0x3f1045f1103f0903f108e723d1fe20e73a04f11d0f40504ffc9810b580875846b184082209ce2104413842f105020882423c5fe104739c4717cef11c5f78441,0xe11044738446098213044239c26084c49cc8738be23fc211044f084c60935826042d7c390844117c3a0842636838d63531044109c2208441104c10844110441,0xe00840406000108000801a060180082209c22084211040208822088010cc410904117ce1104473844108021f882178820c8820d0821108e220453084440845f,0xe423c5f11084213e421ce2f8bf3087e426859110842130427842d7821d7b5ef9082208212043120841104411044110447110200802008847384049cc8738be2,0x2410427208440cc411103f107e208881084271104711053204410904f2105f2105fd108417f2421044208210904711c44108e4110810cc41110812048198847,0x11a47eda4691f0050106919ca35a073ffe294a063404634806720d2038d682811c822102409033108e72109f210e717c5c9843c210982130216b010eb9ac7081,0x339cff39ce739ce5f9ce3dec7f18c6318c6439ce439c6318c6339ce51f47380f801f423e0e23887a10f420087a380c80084000000328d01f9c939a47f8441cfa,0x340fff5a200e0d02c0d03e008020d0339ceb400e340d6820ffbdfffbdffffffffc99fe73926739b67393e7390e439fe7fef3fff7fffffbfefceb39ce739ce739,0x328ca3ffce428f8739ca359467390e728c642807c1ff83e007c00f83effbfff07c1f03fe0c832000000f8000d01f9ce73a06b1ac294a06340d635806720f935a,0x10e420d00fa087fad68204791ce7bdcffd08fff88e21e843d087a1e8e673cca119ce7397e739ce51cf7b9fc6318c6308c6308ce73927328ff08839f28ca3f6,0xfffe0f83e09fff3ffc1f07fe00fc20ce81fc83e000340c80200e419d03f907c9ad681ffeb4401c1a0581a067207eb40feb400841a0e82a52b400e820d0741,0x2c1304c7384c601806098c1304269fbd3ffcdf37fe0098267800630320c8006300390040130720c832008421f8421004c130400318010842008400f83ff0803f,0x6098190640031801c802608320c80210854108406098010842008404084d3084c7384c137ec1304c1099e109be109b41004213042131bc6f84d3004c4004df,0x3900419067e0ce4180f83fc600108301c04010e42026720fe48038320b0320d640fce41fce40108021c8319080df37c2601a6037fe1304c134e739ffe6f9bff,0x1191644f41d02b09004191006419c8320c88f9000c60201940bc287f3817f021184016048164400781f0802007c00f827ef4fff07c1f00420cfc19c8320003e0,0x5a000c60201940b028294211840160481644024342fc082ce45f304413684f4685f4685ad03fad0882fc322240501433a11806004d91045f31ac211cd04791f,0x70190108438080b0080980200808079080f9080d10042108a2100420084210042008009084082c2808f0300c03584239a08fa0e815848020c8803203e419,0x3e421084ce49926739cff39ce73fce739cff38c8499c9f2126084c109fc6304c13e4c132426484010042008004c0098084213ff07c1c07260210802648000000,0x327068160681f004010680ffe81ffe80420024d035a0833acff36ce739c9f27c93de27f21ce721cff3fcfc9eff89fffffffff39ce72fc93fef7c9ffffffffff3,0x93204812108f2109f2109921024210840901e01080f001f003e027bc4ffc1f07c1f980992672407c000681f0001a06419010842294a01340f93440109920339,0x1081017a1e8087ef0a001f80842108424c84fce10ffc9f21084fff9f8727c9f0992108426610ce739cf339e10842109f2108421084210842108421c8425884,0x2630421084210851f470200801f423e0e3d1fe21e843d08780280bc24e3d1fe11073bd1647ecf41d1f780214701f00108000000200f4651a0641a4703f0bdff,0xdf37c269842620426fd826098e7098c1304c131826084d37cdfff9be6f87e1084260bc339ce7f31bf9084c136821098df0bfff784210bc210842609821]) (hintWords 512 56 [0x118fc7c3d1e8f282391d8e8733d12504473f9f0dc6e379e0de813f1b0da76369f0605c32188b85f3a178b85a2d150a40a05028140a05028140a059ecf2773a,0x2788c4637a2d1e8c4ea29349a42210605a2d261309843218ba882e0c062842e0c0605c2e1691088442091088412090483442250c89422110470412088c4623,0x178bcaa5517954aa55a49445e2f178bc5e2d178bc5a2f168b45a2da40b45a2d168bc5a2f168b45a2f178b45e2d179349a5028140a04120904822b2588c464f,0xd068bc5f2f17cbc1a0d068341a0d068341a0d068341a0d06834182d970b8182e170b82f175445e2f2e536a02da79669b4ea6d32974a1188ca2561188e9037,0xaed70c35bad564cb58abd58c40530894b2251289cb425139684e5a13894b351120904e5a1208c4623a908e9437aa868401a0d546a953a9068345e2f97cbc5f,0x30dec0a6331984c37abc984c663bc5deb865bb5d6e965b9dc8c66331dc67b649edc2df6eb6984c663b65acc663b54eed368b3d9acb3baf592c762b0d82bf5e,0x30e38837bc6e33178ac4a0b104d41014cb87c3617088040184c26130994c47d4060d006130e0b038030934ea61329d6fe4d26934ea65bf1949a75be934eb7c,0x2693480653e9f73a05281849a4d28670a061281840a6130a4d279b12091279a49e67319748e589a91caa47280520904c265c99f4c26130e4b227d20e40838f,0x51eb89aa3d68175861309f4dfab3198cde6131984c66531eab53a8d3984c254d31349a4d2a697486526950c7a32698f4463319531da10298cfa94d067f3c4d,0x2994db61229b6aa69d2994c6130984c7b4d9ecb63b09d18cc64cd7989464d])) n49_cfg n49_l7 n49_len7 rfl (by decide +kernel)
def n49_d8_1 := [[AO,ED,GO,HN,JP,KL,LU],[BL,ED,GO,HN,JP,KL,LU],[ED,GO,HN,JP,KL,LL,LU],[ED,GO,HN,JP,LL,LU],[U,ED,GO,HN,JP,KL,LU],[BS,ED,GO,HN,JP,LU],[ED,GO,HM,HN,JP,KL,LU],[ED,GO,HN,JP,KL,LU,MQ],[F,ED,GO,HN,JP,KL,LU],[BX,ED,GO,HN,JP,KL,LU],[ED,GO,HN,IX,JP,LU],[ED,GO,HN,JP,KL,LT,LU],[Z,ED,GO,HN,JP,KL,LU],[Z,ED,GO,HN,JP,LU],[ED,GO,HN,JG,JP,KL,LU],[ED,GO,HN,JP,KL,LU,MX],[I,ED,GO,HN,JP,KL,LU],[AV,ED,GO,HN,JP,KL,LU],[ED,GO,HN,JP,KL,LU,MY],[AE,ED,GO,HN,JP,KL,LU],[R,BL,FE,GO,HN,JP,KL,LU],[R,FE,GO,HN,JP,LL,LU],[R,FE,GO,HN,JP,KL,LU,MQ],[R,Z,FE,GO,HN,JP,LU],[EC,FE,GO,HN,JP,KL,LU],[DB,GO,HN,JP,JU,KL,LU],[DB,EC,GO,HN,JP,KL,LU],[BE,DB,GO,HN,JP,KL,LU],[DB,FV,GO,HN,JP,KL,LU],[AL,DB,GO,HN,JP,KL,LU],[S,DB,GO,HN,JP,KL,LU],[E,DB,GO,HN,JP,KL,LU],[DB,GO,HN,JP,KF,KL,LU],[BL,DB,GO,HN,JP,KL,LU],[DB,GO,HN,JP,KL,LL,LU],[DB,GO,HN,JP,KL,LU,MQ],[DB,GO,HN,JP,KL,LT,LU],[Z,DB,GO,HN,JP,KL,LU],[DB,GO,HN,JP,KL,LU,MX],[I,DB,GO,HN,JP,KL,LU],[DB,GO,HN,JP,KL,LU,MY],[FE,GO,HN,IN,JP,KL,LU],[CZ,FE,GO,HN,JP,KL,LU],[BL,EX,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JK,JP,KL,LU],[D,BL,FE,GO,HN,JP,KL,LU],[FE,GX,HN,JP,KL,LU],[DU,FE,HN,JP,KL,LU],[EB,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LA,LU],[FE,GO,HN,JP,KL,LU,MK],[FE,FV,HN,IW,JP,KL,LU],[BL,FE,GO,HN,IW,JP,KL,LU],[FE,GO,HN,IW,JP,KL,LL,LU],[FE,GO,HN,IP,JP,KL,LU],[X,FE,GO,HN,JP,KL,LU],[Z,FE,GO,HN,IW,JP,KL,LU],[FE,GO,HN,JP,KL,KR,LU],[FE,GO,HN,JP,KL,LU,MC],[FE,GO,HN,JP,KL,MC],[FE,GO,HN,IF,JP,KL],[BE,FE,GO,HN,JP,KL,LL,LU],[BE,FE,GO,HN,JP,KL,LU,MY],[FE,GO,HN,JQ,KL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l8_1 : LevelN true n49_T 8 n49_d8_1 :=
  levelStep_fast (nl := 519) (nx := n49_x7) (hintZip n49_h 6294 (hintWords 32 102 [0x10809b88e21e843d080bc213051cfff9f423e1318287bd010842f08426305010a021084810a2610a0e70a028fd8280a02133c28fe8210a3f9084280842808428,0x3ff07c1f0bc210bc1307c0000000f801f03c1f04c330bdff00420787e1007e024fe0ffc80383f6f82c039fe07bc0108740c8320d0021f83ff0811f470c1304c1,0xc73585611cd0fa3ff41ce839ce8b08e7401064401f0641a1645a01c1615847000c60201f408e283ec711ce21184011c4811c4007c1f0802007c00f827f7ffef,0x322c8342f9ec2b7edffffffffed6fffff7ffef39cff7fdfffffffb5bfffffefffdff3fcef7bfe7f9de7f9fe7f9c82fc2c2242c23c2c23c2c711806004d61045f,0xe739ce739ce738a02e180601ac211cdc7a3fc41ce8b08e8020c8e03e000840018c0401e817c5c39c42308023890238804e585fe105f3d85f30441358473a340,0x9f423f39ce687bd0446899211042108f210842110422088090840a084213fffffeffbfeffbffffffffffdfffbce739ce739ce739ce739ce739ce7f9ce739fe7,0x3fe9fbfcffb9fe049ff049f213e42463199264ff09ff93e4f110441084213f34227f2108823c8f421e843d0f4108439c88223f622088990280908879104213e4,0x280bde82111af6519f69070bc8f47fef7850f7f2dc3fade3f09ef103cff83eff09ef13fffcfff2108423f84793ffff3fffff9fff27fe679af67dae13de27bfe,0x8409084210244790427bc4ffd08ffc8f23f8443d0f47fef423ef43de8f93dff13c847fd3f7d0ff2084212318cc9323d04fbd1f2789f7f0e77a2c8fd9e83a3ef,0xe1384e12108421084fce109fc8f2108427ffcfc393e4f842109f843f39ce7cfff842108423c84210842108421084210872109621093204812109f2134421324,0x22f874000840004c6f8100fa041107e1088e1108c200822408220066199ce73fce79fff3f843f39cff39ffffcfe10fce739fffffce1384e109c2139c27384e1,0x4810440242c2fc08208447399e8b0be8b0b40c8b20d0be7b08229842220450143e1388c030021304c111c2682268fa022089e83a0561200832200f83e1c8022,0x21f87e1f87e19dbf639cfffdbffb7edfb7fffb08f0b08f0300c0384c111ce73411f41d1615847401064401f01c1615847003e637c0807d02088273884610041,0x3e0f83800840403c9f2100401000000009801f0101a064040701f010240fc8400420200212102020481004800cc339fff3f843f9fff3ffc21fffffffe6198421,0x3de27fe6f9be131839084c13683327bfe278c6f84c60fbfef8421304c1084210c421098c10842108421010040848020420980130042138080b0080990042109f,0x318c401083e198401f002109c1605807010807ffe09fde0d0320c834038661983f39cc200cc3f0d8c1304c709cc6f1881098260848109826304df084c133c24,0x2120427384c137ec1304c109bef08426ffc2109bfa08426fe42109821098210981e01081084240026004c04f789ff83e0f80210101e00000000000781e01024,0x42000c60201e47ec71088224622118401104811040310c42042130426098c13108427fe6f9b8131824213e427cc6f842637c3cfff810843f084263042108421,0x8720a6608826209e820be820bfa20082fe48020be4208e781082208f021c813584117cc601806b084737d161584f4111e41d02b090041919068591680407800,0x12000030006507c030007f082e300402b800118887210442180601ac211cc44110740ac24010641004002c211c003180807d022088720846100441204410084,0x3e817c5fba842508e21184017c4817c402ec5b28af73884a11446118453a047414401005f39c4003e7f01906400000800404400b080238008418c00000110805,0x13f90844111f87e0f9bfe0f804110624210a5205226a4812088949224fb9c4293e4493e9f908280b6601806b085f36de8fbd073a00832360f80021000630100,0x1004191f07c00098df0201f40822088c2008224082207c50104e64585f408020082208837108220882608821309024080200be10882208af70884840a2239806,0x1e3f8e2300c031a86350de378d41504ea0801f3842a19c375046a0a8230a8649b46d8906701c610046a50caf78def28d4360d8350c270a87755d411980607d13,0x1e7318effbccf33fff798cfffd5151cc657fea37cca57d463294f53d538aa2750421f9ffffa8c7528ea3a94757d4a044070c47108ce0180e37c62f380071bc21,0xf07ff10463f01c0701c07029407bde07bde0503e0f81408aa2af9ce73a95ffa80751d405281f3fcd131fe68c626ffce6398e6398d18c4df398c63994a33e31,0x34a5014a0294a503ff07fea5281f8a94a01c0a0580a07c0a07c0a07fff5280a5280a52800880ff8823101c0001c0f8c5e7000e07bdef07c1100000001400280f,0x2c0503ff03d4a07d4a029405294ad294a0294a0294a5281f57c0a01d4a57d4a52800f83ff07c000000f7bdff003e07bc1f07c000001f0000a03fffffd405294a,0xc7328d6328dff99ea51bea5194a0294a3294a303e0fffe0ffc00f83e007fffffc00ffc1fffc1f503ff07c000281f0281ff83ea07fe0ffd4a503f15294038140,0x3e2f9942f99427a142fa1425281f52846f9bff300df01be6f98d3fffff31bff01be607c1f000c607fe0f9940f83e05294a0842a019460294a503ff07d4a3454a,0x140f8140f81407a940fa9405280a5280a528161404781806018423411f42042401064401f01fe0f8940018c0403e880942d2840118481284017c5f828518285f,0x1ff0842f7a8cf32bef31beffbfeffbfe0f823107c000001ffffff003e0ffc11fffff503e000140f8000503e0f814a52b4a5014a0294a5281f57c1fffce0502c0,0x703de07fdea07c1f0280afbc0ffa806f9bff3467137e67358d631cc699a66318cf799ef7bfe637fef7fdef33def9fff3f98dfffd46f995fffcc6ffdef7bdff,0x4717ec717ce7100461204710047103e0ffc1f0000003deffbdff003ef7bfef783e0f80000001f003e0781e07fdfffbfe0ffc0ffbfe0fbc1ffc411ffc0705816,0x3eafffffffe318c6318fe318fe3ffc6c28c222fc2c2808f0b1c460181f3585617cc6108d07a3ef41ce83a2c239d004191007c1f0285f12800108003180803d10,0x5fb1c4108802309023880238a31fdbf1fc7e7fffffffff1fc7fffffffffffffc5ff8fe3f8bfff7ffefffdff7bffffabfffabfffffffffffffffff7fff1fabf1,0x1e8b0be8b0940f8be050be7b0ac28c222fc050142c71180601ce639ac239cd047d1f4585613d08109004191007c1fb7c0a17c5fb280010800f98df0201f44047,0x1518fff10843189a268fe31fc7ff88a028180601ce6b08e6823e840848020c8803e00084007cc6f8100fa20238be738802309023880238bf088a30b08f611ce6,0xa07c1f028075463107e318a8118fec689a26398df3463f344d1fc7f1318c6ffe26899ffffffff98dff98dfffd46f995fffff1fffe637fe637fffffe3151a26,0x3e23c440118481444017c40f8231fc63f88000003fffffe007c1f983e0f800000000003e0f823ffc6718c4118c41f8c7e0ffc118fce0882c0883f103ff107ff1,0x21084252842a28425084a10e0380c63089c51146113c3e688a22f98c0300c211be888a227a208fa10212008323e050be250200f80021000630100fa3f188a02,0x67084211842108c85290250902709c84294a5212252962529625084212948429484294a7297e5084a50842429498d6358087452a8ac294a5294a40903188627,0x11010211848300c03214a4380051842320f0300c0318c6328f030842188400084610842108c210846108c2168c2120c2088c2088c2118431184251846c1846a,0x83711c320c2e238232048118483294210943f084a1f8421095e1287e00046108de5087e508461f8c21214a43c2070942157fea08421885e10843108e21f8423,0x3f184214ffe108d207388e20c8e1b86e185c1191c419dc41ddc41a883239c4f80121b9c320cae7b88320dc300c031a86350c8350d8320da368c8e706e400081,0xb72bcaf2918c2318c6318c6158c2908425d4455c8af92ea2148a231846308e7382e287e50843f0912921fff384ae727ff484210c83f00023084650c8230fc61,0x1ef28d4360d8350c330a87755d41192312123127ef7f90a527cb72bcaf2908425d4455c8a22885228845449d5755d57545574a4528846b4846b49fbdfe42949f,0x34240be2002202102309060b8ee0190a527c002bc61784641c4601806318c651bc6409037500170a8730dd411942a08c2a1908d1842119c171dc0719083295e3,0x45294a2300c009ac208aa6a9856118a82a0e8288e22a105108a8020c8283e06014260940028425000630100fa052116f650822508f608ac2d085fb684230802,0x125715c96a5ceabaa429525494a52a525294a5295ce2912a4b1254a5494953f4fd3f4b925495252852a484a54a4b15455f8a9ce894a52a7ff4904d8344429450,0x18b67d6c605616317f5b57f5fd7faaeb55b14bef57d6afabead8c633ab2ad6b2ad4d563eac2bf8561585858c0ad7852d7d5754b295252b52d494a54a4a173521,0x3ff2cbe5f801f1d42b0fc6bffdebaac63faff5594a51946fffc3f095ad2fffffad7f5fd8c1858152c7faf57f6319f5e14ac7dadfd6ad6febffd6b5fb3eb6316c,0x6a5870af856bc7d6b631656b4a52ad75fd7e597cacfb1425b04ce9d7fb096239d603181ffffff5fd6ff800cfb16cefd7ffa1080200f7ab0ac7f0ffffff17c47,0x2eab08220341fad46df8c1f1d40327dab6b48b382cbb00eb6307f5b57f5817f1aeb55a9615f5655b16c581605b06b60d655856c5b16b5ad7f6b71ff801fc0f1f,0x6018423416d5fd02b0960599705b16c00982581665ad6b589a2858421584230802c0962609648344d8104c60be608826b08ab50bab2898b2898b608e1b0942,0x421584230802d0902f881ffd7f0ffe1f108e3a9be6f8fe31ffffafd0840d03ffffff8822095ad2febfffd7f6304c67ecb12fff5ad8c5e31f53d5fc585017e06,0x1454ffe9209b06889014050528460180135841154c6108d047d0c4144c1151f40ac2401064401f030051304a00142128003180807d02d0a17b284112847b0456,0x29abaae6a5a9ab9d57558d2a589216456a5a9916459164e714892a589527e9527e9527e9fa5bf4bba92a7e9bb54a0a5493b42d515a9526258aa2afc54e744b2,0x8a2289f27fed6fff56b6b5ad6b26fe5f97e559565f57d5f57d55fabfd57d5f57d4d57e3f5695fd2b4ad2b4a92bff52949fb6cd6a5a93b4edf95a96a7e50b9a9,0x18003e0ffca007e40030005096c1014059c0015840000c607c0841c4204eb3afc9f24c9327cbf2d4b3290a527d5f57d5f5115f2155f2fd4457c8a2288421085,0x12392d2b4ad2b025094a5495253a4e000fa52a12da24a92bfa5296a52900849024c9fa52920849025250156b00c037fc1f02c0b6000b0280b00100021405001a,0x2b5a50b4250d43f294a5795e5784252b1856318c6042c2b185285a17bc2ff8421084a178581605294812948003]) (hintWords 1024 51 [0x1835f5775c9715c15e56557735cc72dca7244d13418061c871dc6715c470c18708186899963d7c0615d559c1701bf6f9bd6f1646edba18c6318ca729db96e1b7,0x240fc3f789c30904d1f44d1f44d0904d1f47d135e14ede018c6377d3b779dd771db769d9761d7759be755d474dd2745d0709b56b5ab68da073dce6719a65590,0x1d272dc66b9a419d925855b4f1ed7b1eb7a9c17a4237a1e77982378823781d1729d0725c5711b26782364462795655e1735ad6057d5a2c0b0790652c0b0091e3,0x24184247ddf6091e7134241f44d090247d53d7d04d7cdf21844d7c53d7b9e671db37c04d1844d1346113461134612c4b10fcb174cb12c4651953c19def7b867,0x1ff7f9fd78caf7646318c63704637f1fb7e8242d5d818c612d46118c3f2d1d77e465194297bde8721b4185a61859b64c61620615fc615b16818558090246f9f8,0x14f0942516827168250913d08c2381cbc2f0bb2ec374f20881c5f17c1a0681a0693b0605c4e84d81a05812030fc3f12c242e9da184ba2e861184610aa0280600,0x2a20080014050a80501405014050144b0a6090a82a014050142a13424090290140553c2a0bc2a0bc2a0a42f0bc2f0bc2f0bc4d0142f0142f0a82f0a82f0a84d,0xc70140501405014050a4050160f104410a82a0a8291f42a0a4c0838c010441834c00a82a01440014410142a014051000512c29830050160b01405828802002a,0x691a4951bc952542a01405014051bc2a0140501405014050142a0a829848050140501405134050144d1344d6749324c2a0a4240a8c8844c824c938402a01405,0x2108342f0bd3a0602f0bc2f0bc2f0a4c984c290a8050142f0bca62982a0a4a62982a0a82a0a8a6298050a8050a82a0a82a0a8a6298a6298a6298a6298691a495,0x69014690781e1a469078698486908c69844698381e1a41e078691a41e078691a41e4f01e078691a4290aa168544d014057753b060180a82a850180602a314c5,0x5015f10a61786c4d100050161a0a82a135f50781e1a4690781e1a4690782a078691a6190781e1a469078238621708c1e0781e0782307a1507a140781e0141e,0x9501405874691a42a1a42a87095254951a469254b52542a254051a4051a42a1a4691a4691a4b51a42a1a42a1a4951a469254951a4698604d0907d1353d09024,0xcb0602e12c4b0b4b416c180621f0b8ca3282d87c2a0fc3f1a405014691a6031a4691a42a1a4951a469254af254951a4691a4691a469254951a4691a4292561e,0x2e8817c0bc2e1d62488c750ac2d3442d0b4381343813622134381043813621880405ec370dc375e8370dc360d9790d8af1bc6f1bc54150545245b06018060cb,0x2248a44d3384d1344d134388a0380e04d8942f1002f5f82f0bc2f892270d8360d8d43507534c751d4cd0da260da211345f5f44d17c36348d20b82e0622510c43,0xd9364d93662c8ae09604d93662a0e038364d9364d9364d9600d936442108d8360d81d44d1d4d00e4390e6280e4390e6220e44d1697f1345a33cd71d42409039,0x13584108380f8423a18317a318b4360e0381f63139ce739ce739ce712d8239e308be2e1f4d91f62d364d9364d9])) n49_cfg n49_l7 n49_len7 rfl (by decide +kernel)
def n49_d8_2 := [[FE,GO,GS,HN,JP,KL,LU],[FE,GO,GS,HN,KL,LU],[FE,GO,HN,JP,KL,KW,LU],[Z,CE,FE,GO,HN,JP,KL,LU],[GO,HD,HN,JP,KL,LU],[CD,GO,HN,JP,KL,LU],[FE,GO,HN,IT,JP,KL,LU],[FE,GO,HN,JP,KL,LB,LU],[FE,GO,HN,JP,KL,LU,ML],[FE,GO,HN,JP,KL,ML],[CP,FE,GO,HN,JP,KL],[CK,FE,FV,HN,JP,KL,LU],[FE,FV,HN,JP,KL,LU,MN],[BL,FE,FV,GO,HN,KL,LU],[FE,FV,GO,HN,JP,KL,LL,LU],[U,FE,FV,GO,HN,JP,KL,LU],[FE,FV,GO,HN,JP,KL,LU,MQ],[F,FE,FV,GO,HN,JP,KL,LU],[Z,FE,FV,GO,HN,KL,LU],[FE,FV,GO,HN,JP,KL,LU,MY],[BR,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,JZ,KL,LL,LU],[AC,FE,GO,HN,JP,KL,LU],[FE,GO,HN,HV,JP,KL,LU],[FE,GO,HN,JP,KL,KO,LU],[FE,GO,HN,JP,KL,LU,LZ],[AL,BL,FE,GO,HN,KL,LU],[AL,FE,GO,HN,JP,KL,LL,LU],[U,AL,FE,GO,HN,JP,KL,LU],[AL,FE,GO,HN,JP,KL,LU,MQ],[F,AL,FE,GO,HN,JP,KL,LU],[Z,AL,FE,GO,HN,KL,LU],[AL,FE,GO,HN,JP,KL,LU,MY],[CG,FE,GO,HN,JP,KL,LL,LU],[FE,GO,HN,IU,JP,KL,LU],[FE,GO,HN,JP,KL,LU,MM],[FE,GF,HN,JP,KL,LU,MN],[FE,GF,GO,HN,JP,KL,LU,MQ],[F,FE,GF,GO,HN,JP,KL,LU],[ES,GO,HN,JP,KL,LU],[DD,GO,HN,JP,KL,LU],[BL,FE,GO,HN,JP,KL,LD,LU],[BU,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JD,JP,KL,LU],[FH,GO,HN,JP,KL,LU],[ER,GO,HN,JP,KL,LU],[FE,GO,HN,HQ,JP,KL,LU],[FE,GO,HN,JP,KL,LU,LV],[S,FE,GO,HN,JP,KL,LU,MQ],[F,S,FE,GO,HN,JP,KL,LU],[FE,GO,HN,IE,JP,KL,LU],[FE,GO,HN,JS,KL,LU],[FE,GB,GO,HN,JP,KL,LU],[FE,GB,GO,HN,KL,LU],[BL,CK,FE,GO,HN,JP,KL,LU],[FE,GO,HN,IV,JP,KL,LU],[FE,GO,HN,JP,KL,LC,LU],[FE,GN,GO,HN,JP,KL,LL,LU],[FB,GO,HN,JP,KL,LU],[DI,GO,HN,JP,KL,LU],[BL,FE,GO,HN,JP,KL,LU,MN],[FE,GO,HN,JP,KL,LL,LU,MN],[F,FE,GO,HN,JP,KL,MN],[BY,FE,GO,HN,JP,KL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l8_2 : LevelN true n49_T 8 n49_d8_2 :=
  levelStep_fast (nl := 519) (nx := n49_x7) (hintZip n49_h 6109 (hintWords 32 102 [0x2bc652bfe5190ad1b7e419c161d807194a3295e30fca328d8300c0360d8360d832bc6c60d8308d8360cad695ff003f878f1f7ff032e3e550c3f57c231b183,0x4230802c0902608056b4a5294af2bca56b4bffffe57bca5630ac631857b18c2b18c615ad2bdf87ff05c3cafc3f0c63180680a52b46df947f07c7507c65294af,0x20d110a514045294a2300c009ac208be6308462a0a83a0a2388a8414422a008320a060180609826018013040018c04018813445bd942089423d822b0b0217ed8,0x15afabeafabeafabeafabeabfd5fea91f423ff40d03423e8fc11f4204247c68454c818c7f404424150d4211f42d085ad0c5e30843d4841568b205f420ab1104d,0xe40cc2409c2727fe439ce7a84352755ff93eafabe10abeafa881204ea0a8e10842150541507e1bc637ac635bdef77c62fbdef77bdef545513ab4a3ebfa5695a,0x2a4fb56df9167fd976f9d6cf8561ab17f5fd7ffafff5d6abad56a52febfafebfafebfacab0ad8b52d6a5ad4b5695afab4afe95a5694b0e94a0ad7a52d7ffac87,0x42a9a08fa3e828ac22a3e815848020c8803e0fb0011305fea81f02842ea8003180807d02d0a17b284112847b045610856108c200b4240be207ffffd6b5ad6b5,0x252949ce911214b12a4fd2a4fd2a4b7e9ff53f4b93f4fd2a5052a485aa5352a4c5b15455f8a9ce8aa4a925bffc5241360d1120280a0a508c03002660822618d6,0x3eaffd5feabeafabeafa94d547ead2bfa5695a5695257fffea94a4d9ad4b5276fdad4b53f6b42e624296358eab6ae6a5a96d5ceabab26952d495b26b52d4c9b2,0x19d600206002c9d675f97e5a9665fabeafabea2abe5fa88af9144510a451144f93e4f9264990a4293aa27fe421084fb5bfad7edfd6b5ad64d6cbf2fcab2acbea,0x144481a0fd6a06fc00f83e007dadffc00ffc15ad41deb41f6f5a00741f0018c0741d029aac7d4007f00c280ac2b00eabaa0018cf818a60180082a160000633e0,0x1817242963ab5726a9fb9dfad5dffb12c4b3ff4a7ffffffffd5d577d9d4fc9d4a7a9227fd4f7a96319f4f52c60529fb02c52538fab0afe14e7615857d3fe915d,0x16bffd7ffac0b02cbf5afeb2afff5fffffffe007febffd6bfffff5afffffd7ff8fff183e3f807fad7eb60d9f1acab60d8c78d7f1fc6c5258c6253f67d934a7f5,0x160000c6003ff2801f9001f001425d84050167000561000003d0007fe0418ca02800d002007c1ff804701ee01001f07fff5ffebfac0bffd7ffafe0583eb5fd7f,0x17f5ad6b5801f588eb3dd625cd695817f1ad7502d6b5a96b5b16b5a96b2ac5f5acab1682b5a94b58129983eb5fc00f80750006007fe0f8160583e0fb00058140,0x16c4a5694b5294b929695295256d4a4a9595294b5294fd3f4fd254fd294a9290ffed4a7e9245314fc0002fe05ad6b5afe05ad665ad652ad7292d60109605956b,0x3eb5ad6b5afff6ad7f5922b8ad2bffd6bf816bf8d6ba856b5ad4b5ad8b5ad4b5956bfad655af415ad4a5ad6b0253faa4234fd234a7ff4fd2b4afffffffffa549,0x3ff003fffffffffc7ffffe31fffff8fff1ffe3fd41ff8fff1fc6c1b3e31fc6c1b18718fff1ffe34a7ff4ad6b5ffff5ad6b5fd2b6ad6b72d6b2a56b6a56bfad0b,0x1a24a92bfa5296a5290084902509fa529525494e921001a911d248a44907c1fffffff801fffc7ff8fe0183e3ffc7ff8fff1ffe33fc03f83e3f8fe3ffc7ffffff,0x7f0fc230b064fb46df90670587601c65184611bc61084a360d8360c2150d5f08d2948129482a900d3f48d29003eb4ac1f6252b4a92b4a4094a4c94b7e94a84b,0x3ff37cc637c083200330cc0318c0f9946304c131be6f88c2001a0f8461180601cdbf6b7ff003e3084211b06c180601b06c18eac1b3e36307f0b43ff801f08c21,0x2c20885fb04423086208902088648344d81041088e308823388a8b0be82898360983608e1b0942baac2088ce34cdf318c03002635843088df30cc2118c330cc6,0x3ff587eb2ad4b62d4b5a96b52d41507ea0abe10842152c215282b5854b587ebb0a02fc0c330c2610443821a8408481a0c380d836004c10c6c18d8340d8310441,0x3e810441bd942089423d822b082217ec1108c2008224082204fff98661986a1a926d5b7e459ff65dbe75bfe1584255cfebffd7f5fd7f0ac215842bfafebfafeb,0x1a10a9290c54154c217382a0a8290fd241360d1120280a01088c030026388223982610446823e8fa0a2b08a840848020c8803e06014260940028425000630100,0x2bffc610a6cd6a5a93b5a94b58d0b9a90a5a47342e4852d73a6e9c9a54b5256b5a94c9b294a5273a444a92c4a9295252a4fd3f4b7e977d3f4fd376a9414a927,0x4631906fa0063884607c139fd7ffafeb02febfac0b02d6b5afe1f87ff003e1587eb587eb9fc7f98c1f1fc030842b60d835847f1fd7f581605956b5957ffac2b,0x6b584cb5ad6b5ad610ad6a52d615acab17d6b0ac464a666fad6601be6184c6198dff9be6599603016659806328ca31826098df37ca691be63044bb08c132cc2,0x3fffbbee725695b9294a9290fe654a4295b5290a5694a53f4fd2e494a94ffe94a5244c526018cbf996b5ad665ad6631572598425996b5ad6b59c425cd695997f,0x1cb5aff32a56b6a56bfad0b72cab5afeb5ad6b22e2b4afff5afe65afe35ac265ad6b5ad6b0856b5296b0ad655afeb5856b5acc94fc2930d3f48d29fb93f4ad2b,0x3ff1fc601987f1fc7f0fc3ff84c6ffc21f87e1187e3f8fe339866f8fe3f8fff184611ce63fcc6109bff1ffe31b06c18fe11ffe3ffc694fdc95ad6bffdcb5ad6b,0x420000807d0631c420252932529305261a7e91a52637d69580c95a5664a52a4a9290a42637d290896d124295a52949842499284fd294904249be6fcfff9fcc6,0x15a568ead28fa5695a52c3a5282b52f4a52d7ffac0d04c1f0000300fff07c0007c1f6000307403000c03001ff814006001003e0ffc0504815001821d84060060,0x1478a9ce8aa4a927ff4fce739cf5ad6a739ce4fb56df916cf95673b175a8561ad57ffafff59ceb39d75aaeb55a94bfafebfafebafd7feacab52d8b52d6a5ad4b,0x12c6b1ad6b52969da1735214d5d5725a9738ee3c9a54b5256b5a94c9b294a5273a444a92c4a9295252a4fd3f4b7e97753f4fd376a9414a927685aa525496c551,0x129ffd8c6253f65595aa6a9afffffb12967fe94ffffffff5fd7ecea4894a48963195ea7bd4fd3d4b1894b18a4a71f5615fc2b0ac2b0afa48a5112a525a46b12d,0x3585ad4a5ad6bfa40949d274a6a348d3f4ad2bfffff4ad2b4a5296a5a92a52a4ada94952b4a529fa7e9724a54a7ff4a52952538ffd248a58a4fd9f62589633ff,0x27384e70842109c270b02c0a5295ad6bffd6b5fd2b5ad0b6aca95ada95afebfadcb2ad6bfad6b5afff5922b4ace75afe05ac6baad6b5ad6b52d655afeb5956b,0xff6b7e7bdcef6b5e7bdcef7bdec6318c6318c6318c6319853547c2b0756158561585318c611ad205a1204e1391ad21ce73fc21f918c2318c630216318c61024,0x3f0a3ff631054318c4318142bea40700900a31d400183e01ffff000a641900000601800f07c00f80200400d07c006086c103e01804202106300000604205dad,0xc350c2651823fe3f81b1834351ffb5bffa11ffa1a845916423e8fa18c631884318c6318863188fb5b8ffd08fe3f8fe118fa18c630886b5a827ca8523a83a3e8,0x34affd4669bf530cdf19ac3b18643346d310613287d31c6c60fed6ffe637fe3354c3f8ca6f98a360d8360066f8d831b06360c2360d8360d83fb5b8ffcc6fe066,0xe73d421a91592655956421565595102409d4151c210842a0a82a0e4378c4f58c6a7bdcef8c5e7bdcef7bdff57d5f57d5f57d5f57d4a8aa2756be7d2b4ad2b4a,0x1882afff0ac3faafebfad165d90baaeab5297f5fd7f5a17f5fd655a96c5a96b52d6a5ab4ad7d4847f4ad2b4a5874a5056bd296bffd6439c8198481384e4ffc87,0x1a92c20d4a65094212939d222549625494a929525bf4c3a9fa5c9fa7e95402952430825308aa10fc54e745525493ffa7e8fa3ffad6b5fa11f27dab6fc8b3a18b,0x12b4ae10ffd2b4ada94a449163ff2a52a489a9495224a529fa7e9724a9fa529f91298c5295292c6b20d4b12d241b6825a96c02e6a429abaae4b52e741df940a9,0x12b5ad68fad6b42d6b420a95ada95ad0bfadcb5ad6b5afe45ae315ad2b3a162b096b1accb5ad6b5af58589425ad425956bfad6512d6bb244911d274a4c348d30,0xd6b404fa80501c1d07c010041f07dad6b7e738007383ff0318c601800000060000f8180601802818c031803b5b839c003e01838147081400e0f83e00c60129,0x307fe07fc7f036306a19ce1c5eeaf84676b4e168661384f36b66739cf5086ac6318c6318c604356318c61c2d09ce139c210842709c2c0b020680ff0340000004,0x2b568dadf8ce038ce038fed6fce001fe3ad6b5f8d951b18300c0360d8360d8360d8327da36b483e80e30814363065ffc7ff94611b06c1b07f6b707f8007c1c78,0x3e06800000000f8000003005018007c03f800c00ced69fed6fce739d9f6318c6318c6318cfb5bf39cfffffff6318c3b5b839f073e0f83e18c630e7c5cf803407,0x84591655fd7f5fd7f5956a5b1655ad4b595642109f5115f2288a21561228a15ac855ac9f5ffe0f8000f80601801f0000007c0518fe3002a000c1f0140007c01,0xa10940018c0403e811044bb542089423b422b0842b084610044120441008529085292759d4842aca522da52ada52ada50ac252ac845948b2957f2aea5594ab,0xb00840018c07a000f9408001405000401000f8362388041360d110841404421082300c0099a208aa630846220a8fa0a2688a840848020c8203e06014260940,0x1a40b42409c27235a43c8f2f8432231846318c63021fb18c63081204f10c4e10842190621605810252406d6b00c032940502c0b000a002c0b281a00104b68804,0x3fffb123627fff8fe4fa5a9913ffffca57392c6248a512ed6dfed6fef7bde4d6caf2bc9f27c98c6318c6318c6318c6330a6a8f8560eac2b0a92b0abb18c6308d,0xb2294a50140cfb12cefd3fffff7f8be23fcf1fa88ac7c9ffffffffc63ffc1f07fffafc230ffe3aca45f97ee93a4e2b8a5294651febfffebf7ffe1fffe1ffff3,0x3ff8afbf6a57f4fd6d6adad5b9abab97f6afed5afebfadad5b5ab002df1313f6245fffc8d4c93f27edf17c47f9ca5297ff300dff83f277ddf923e8ffe5f97fff,0x320cbf263185290ac6318192a4a9065ffa53fffdc94fdcefbbff97d7f4fd7292ff25fe4b749652a7ff5ffebffd6efad6b5afff4a7ff8c7f1ffe2e77d7292d7f,0x15ad295ad2fffff95b22b4b22c8b22c8b22958c2b18c6318c67d8c2b18c295ad2fe388ff11c4705948ac631849154deb64d21652b4a523ca52]) (hintWords 1024 51 [0x2368d45114451144511445114c5314c5314c5314c5314c5314c2d0e4396205a342320e4d70904d61c4d8d233135860b44d8c84d0b42d0b42f6142d0b42f0b42d,0x18c50c48120380e04812048120481204862c481223e1f47d33c410ac4133ccf3b07d8f4ec3b23c1f63b344ec1087d8ea398e0d1344d1344d13460b628d134637,0xf291840638f28d4410e041104380e041106458fc41104410e2441f6433c4f13c4f13c44b634f10e0380e0f19087d122411f640120488fc4812048120481220c,0x310c8321245b1245b8344963c5b16c495102e0b8310c4490c4490e0f39403893e4e3ec319342f1264c1044d0e24b1364a3ca490e0f2134f2920f291cf20e054,0x238f83710a0e64636330423ca3a10657959003364f956543a0cd9222190e4094e398e19017841240f33ce52944422402e0c6470ba450c431880310c4310c431,0x390e43a0e9030e9030e024090384182493e5e0903a0903a1f42f97503971029565240a4919cd9301928dc7d1065b96a5910442961013b442952514044240501,0x26097d070fc388f441104d09725834041104390ea4b0e4410e8390ea220e43a0e83a0e83a0e83a0e83a0ec3b40c2740c271f50309d931f42709d0309d0309c41,0x396602499e66092650b66498c42092620b42e0b82e0b82b0b82b83d970b84d6584d13661350d434c2d101950684d0b42d1342d0b508101086502d4202d0b42d,0x239a263108429c6700826a9be6e4259a06a6d988249b26b108240b82e1244984049664490b82d0b66a9a42d0c8320c432108320f43d0f42b0f43d0f66809039,0x930e4390e43940d030910366c2440d030e43b0ec3b0ec3b0e83b090249a82409024091030ec4d9da6f9b0c819e64090939d6749cc9310a72428429ba6b10a11,0x10f43d0f43c541510f0f83e0f83e0f83e0f9004027b0d9009ea79108360d8360d8360d8360d84d350d434d0d0d8361019c17c36336789dc3f99c9324e769c893,0x4310c420be811f47d0a838a044219d029f0d940a7a19c67a027f108ed08c23405010dd019e44208c239f8540e054150549f454150541510f9f03843c5443c54,0x285a10050140501405014050140501405104380e03810441a087da0c410bc7d0bc7d0bc2f200d60e08020038108d64487d2007d4491244838108d61f44244a82,0xcd0e28610838455153364440902a144d405018499e0dd0110a8415114451144504d4511444c75134751d4751344d1344d13513108d334cd334cd31344d34cd3,0x1a01f43e0fa8a0dc370dc3712d9f0dc4310d150ba450ba870b82e0e0d1a1a890e0380e0240e03a09288090420e0380e2871082409286090240bc2f0bc2f0bc2f,0x364684d1345f68c4d17c36152930b82ea482e0602ea442e0ba900b82e0ba470b82e0bc2ea2c2e315a20ba8f0b82d0b68e0b8383cc54a368c150e10e28b91a8a,0x249364d9364d91a1a41a068364d9364d9364d939cd9364d90d836a6836a6438400360d836a6036a5c363368da5836a54d43505434c540da940d8540da480d836,0x1369c3e44d928406968e364d9364d9364d9a6c9d364d9364d9a5690364d93667c364d9])) n49_cfg n49_l7 n49_len7 rfl (by decide +kernel)
def n49_d8_3 := [[Z,FE,GO,HN,JP,KL,LU,MN],[FE,GO,HN,JL,JP,KL,LU],[FE,GO,HN,JL,KL,LU],[AW,FE,GO,HN,KL,LU],[FE,GO,HN,JP,KK,LU],[AH,FE,GO,HN,JP,KL,LU],[AH,FE,GO,HN,JP,LU],[E,FE,GO,HN,JP,KL,LL,LU],[FE,GO,HN,IG,JP,KL,LU],[FE,FY,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,KX,LU],[BL,CN,FE,GO,HN,JP,KL,LU],[CN,FE,GO,HN,JP,KL,LL,LU],[F,CN,FE,GO,HN,JP,KL],[Z,CN,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LF,LU],[FE,GO,HN,JP,KL,LU,MO],[FE,GO,HG,JP,KL,LU,MQ],[FE,GO,HG,HN,IX,JP,KL,LU],[Z,FE,GO,HG,HN,JP,KL,LU],[FE,GO,HN,JP,KF,KL,LL,LU],[FE,GO,HN,JP,KF,KL,LU,MQ],[AD,FE,GO,HN,JP,KL,LU],[K,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KF,KL,LU,MY],[FE,GQ,HN,JP,KL,LU],[FE,GC,HN,JP,KL,LU],[FE,GO,HN,JP,KL,KP,LU],[FE,GO,HN,JP,KL,LU,MA],[AZ,BL,FE,GO,HN,JP,KL,LU],[BL,DW,FE,GO,HN,JP,KL,LU],[BL,FE,GO,GT,HN,JP,KL,LU],[AX,BL,FE,GO,HN,JP,KL,LU],[BF,BL,FE,GO,HN,JP,KL,LU],[BL,FE,GO,HN,JP,KL,KU,LU],[FE,GO,HN,JP,KL,KU,LU],[O,BL,FE,GO,HN,JP,KL,LU],[O,FE,GO,HN,JP,KL,LU],[BL,FE,GO,HN,HW,JP,KL,LU],[BI,BL,FE,GO,HN,JP,KL,LU],[BL,FE,GO,HN,JP,KL,LU,MD],[FE,GO,HN,JP,KL,LU,MD],[B,BL,FE,GO,HN,JP,KL,LU],[B,FE,GO,HN,JP,KL,LU],[BL,FE,GO,HN,HY,JP,KL,LU],[BL,FE,GO,HN,JP,KL,LL,LU],[BL,BS,FE,GO,HN,JP,KL,LU],[BL,FE,GO,HN,JP,KL,LU,MQ],[BL,FE,GO,JP,KL,LU,MQ],[F,BL,FE,GO,JP,KL,LU],[BL,BX,FE,GO,HN,JP,KL,LU],[BL,FE,GO,HN,IX,JP,KL,LU],[Z,BL,FE,GO,HN,JP,KL,LU],[BL,FE,GO,HN,JG,JP,KL,LU],[I,BL,FE,GO,HN,JP,KL,LU],[BL,FE,GO,HN,JP,KH,KL,LU],[BL,FE,GO,HN,JP,KL,LU,MY],[L,BL,FE,GO,HN,JP,KL,LU],[AE,BL,FE,GO,HN,JP,KL,LU],[BO,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LU,MP],[ET,GO,HN,JP,KL,LL,LU],[ET,GO,HN,JP,KL,LU],[DE,GO,HN,JP,KL,LL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l8_3 : LevelN true n49_T 8 n49_d8_3 :=
  levelStep_fast (nl := 519) (nx := n49_x7) (hintZip n49_h 5542 (hintWords 32 102 [0x63b7c5f11fe7afcc337fe3ad7ee77fe8fa3ff8420380fffffff5fdfe2088ff0ffffffffffffec48989fdbe2f93e96a7e473bff2ffe5ea6ac633e9c13ea8abe4,0x677587671c6c60e4e74be004be393aae90fe32bbee28d8370d80182a360d8360d8320c2360d8360d838b9d8fc400fe223c3a2ec0d430b94e08e588c86c63263,0x3f6b7f5ab7edffffffc9ad97e5f97e5f9318c6318c67d8c6318c631916b71f8e23fc4711c4b119318c67d8073bf5ad5cd1b6aef8feef8eaef8c357287d6d5c4,0x18c6318c6318c67d8c631916b7078e227c4711c4b119318c64dadfc9ad97e5f9318c6318c6318c6442d0fe218fc320c42c0b0330b43f0d4320d4356058c08421,0x1a287ed11605117ed8108c200b02409820120a1360413182f982209ac22a2c2fa0a267c041318c030470d84a15d56104476b4ff6b7e739cf26b64791e5f97e4c,0x18c8b5b88e238962326318cfb5b6fdbf695bf2fb18c633f88fe38b09b068bf0300c0f9ac2b0be6821a8fa242b0a48020c8801806300c1305ffb0003180803102,0x16e1b87ff8240581650000c00160501600000a02800d008007c1ff83e0f800a12ec20280b38002b0800018c040248000e2103ed6fe4d6cbf2fc98c6318c6318c,0xe9296c9297e909429294842a524290a52fca5f94a529484225294b12c4b12c4952c4b125494a9615244a49ff93ff27c9f214a14a921214852248c48129200ab,0x1831946c1f4934b4619a483382c3b00e3210652fc73994611b06c1b0644a49ff801320c9f1949f20c8c1a867984979abe1191292112927ff3f91252a4a9e90a9,0x12c4b04c1312c00982481264a12c4892225eca1044a11ec115842158423080220902209204a4849907349060f8e601912927c002fc659cc6998d89180601b063,0x3e5297e5097e1210a96a7e4fc21f294b34b18922944210bf48fe9f9083209a968889209222108411929004d61045f318423112947d0515845420424010642529,0xa581605294a028189827f0512048121bfc36007e09208961248524042280c603d052fca547ca7108a59fca5294a5994a328ffffcc63f8005f8ca1a84a3794a5,0x3ebfafebfad6b5aff1247e489224590ab593eb4912449124594854afe54a489214ab295652ae655908bfad6b2aca4594ab295246a609210bbd94a5fce10ffca5,0x3e204270fc21f840701fff0fce1f18e02143e381aa680d10fa3f008841212096a604843f02c3e54c18921210faa042121648be981082ffe7f2957f2afe5594ab,0xc030026b0822f98d610be62bd1f2a0e8088e22a105108a8020c8282406014260940f805610006301007a052116f650822508f608ac2b085fb3c4230802f8902,0x12573beef90a149525294a9494a5294a5738a54a92c495254a5a94b52d4b52e49525494a14a921295292c6318fe3173a25294a96b5241360d110a514045294a2,0x1c1739ce739df77ca5290ae710a5297e52fca52b9c52b9c5ffffffb9df294a52b9c52b9c57fdfffbfee73ca5297fffbca5494ad4b52529529285cd48525739a9,0x16258c6bf84637fc6318d0328e4300c63ffc631fc651afe3fae63f8ce018fe618c6338c651afe31946b30c6b1ac6318c00f80230fc630fc652b8ae714ae7142e,0xc8323e637fe6300df7fde6f98c1304c6f9be2308e818c68f8c634407f19d031584318c6818c6318c6847d01f8c4110ca390d0318cab18fe81acab1d86238c65,0x1cefbbe1719c62b9ce738ae738a5ffdc5739c52b9c5fa5c977cae705f38b9c4338c5314c6348c5098d61182231cc63584611cc6098c637cc6421ff37cc6314c0,0x8055020883610442fd822118401044810440241a26c082084473044131c454585f4144a0304c028470d84a15d561044e719c6285c66a5c1498ae739a9724ae,0x2610b9c128641485a9085276b5366b52470521735242b5326952a4b12c4a9270b42a4dd4d6852280a0601801308223411f47d02b0900419100540010800a98d5,0x46318c642246314c0320c8f98dffa4c937de6f98c1304c6118442b5299942e4852e74dd39152d496459167273a456a52d4a5a96a5a9724a96a4a14a4218c431,0x3e10842128541505412b5a50b4250d43f294a5795e5784252b1856318c6042c2b185285a17bc2ff8421084a178581604ce318c67182633446088df318c94b8c2,0x108003180803d0208837b284112847b045610442fd8221184010448104402ca450c8250d435294a5795e57bc2f097a557645eabaaf842a2aba5285417a82a,0xa92a4a50a549084a9486310c6610b9c1284a1485a9209b06888528a022942111806004c710447304c2088c54150741447115082884540106414120300a1304a,0x2328e4300c0378c7f78c6318c2350c610a4a56a5a9294a94942e6a4292382e4852e74dd3214a92a4a529529294a529665738a52a549624a94a5296a5a96a5c9,0x7f1fc7f98421f87ff0fc23187e1f94320fc0008c211943f08c3f18c64ffc9ffffe1f843fc7fef08c2108d41fbe6308c63180041cc60180631846318c6108c6f,0x318fe3f8c6c18c781fc651c8601807f18eb518c611fc6a18fff1fc6328fe300c031fc631bc6328c2318fe318fe3180030fc7f1fc60180631fc6a18c6c18ea3,0x1f07c070001610fe01a1063000007c4207fe3f8c631801f07fe3f8ce018fe018c7f18c631fc7f194721807f18fff18c631847f1d863ffc7f18c63003e368c03,0x1064401f0300a1304a00042003e637c0807d02f8a17b284112847b045610856108c200be240be20024028c60180631ffff000bf01906400601800f07c00f8020,0x3e3f807610c631986318c7f108651c8601fc63ffc6318c7f08c6ff8c6718c826c1a224050142d611806004c51044f31ac217cd0fa3ff455051044547d02b0900,0x4240d061c07f1804218fe31fc681fc62f8a1615842fdbe21184317c4817c43241a26c082b585fb0ff64286c1306a11c36128575584117fe340c631801f07e03,0x300e431fca318c6308fe368c63183e028c630007fffc00f8001000a0000601801f0003f07c1f00c0700c00b001f0000007c1f00a0281866198421c3e8ffd08,0x1f07c2308c63fbdc50b825fbbeefb8ae2fc7f1fe5fffc3f0ffe4294ad48fe51fffff94ae725bf4fe3f994a328c631800420c7f28c0300c6328c6318c83f8ca3,0xa94942e2a4297b9cd4a7ee77ddf97ca90a4859152d49645917ee7158952589525a94b5296a5a96a5c92a5a9534295242d2a5258c631fc62e744b29152d6a463,0x760346528e4d6a86c1b06a19c2d6a877535a11b9c328c631801f28da918c0300c6370c6318fe388fe300c0328c7390c6318fe118dff18c831b5a9b35a96a4ed,0x3e3fcca1f87e5194841fe1ff94ad2fcbffffff27fe40252570d2370dc32a525900051b9c348d2300c0318c6328da32a5258c400fc46e70cb29146d68dad49c0d,0x1ff07c00014c83200300c00783e007c01003e07941201c00b0861100e019c0015840021063000001c4200c631fc0028c21194bf294a5f942f296a5294bfffca3,0x3ff49231214aff80a02bd1f47ffffffff2ca45297e3406a140c001ffe30ffe12ca4539fe8fa3e7423fffffff3ffe709c3640ea8f9ce30480501400a800307c03,0x3ee217fffffff294bfffff3ffe6528240294a1184a5194a57b8a52fcbf2b8ae294a51fc7ff97ff294320bfe57fca5295a918521210652152d4fc9ffffe52b9c9,0x1ef7382e0b9df77dcffb9ff74dff7bdc5738a5738a50b9c1715ce739cefbbe5738a5738bfffffffb9dff95ce295ce2fff3ffe7f73a7fffe752d4ae0b88527cae,0x210f94a59fffff923120481694722fc84195ce2b9ce73beeffcaefb8bfffffffb9dff95ce2bfefffdff739ffffde42b9c42fffffffe5297ffffffffbfef73dee,0xbf1fc6318c631801f00461f8e63f8ce018fe618c6328c7618de319c6330c6318c23f8ca5294a59967f7cca59000590ca1904a3f94a32fc612c824214b22fc9f,0x63ffc6818c63003e00c07f19c031584318c6618c631844219472180631bca31ffe318c631fc231bfe319c6328c4718ec310ea3180651c86018c7ff8fe318de3,0x6318c63f84637fc6320c6518de31b46318ca308c0300c637386518c6f197e328c6318c6300061f8c8418fee18c0300c6320c6d18de31906370c6318c2388c03,0x3ff28fe39ffff287e1214a43c207210bf28fe5f9083294b3fffff2462428c6300dce1946318c00f8e6418da918c0300c6370c6318c2388c2300c0318de518e72,0x20d1a412000002800300e40015ce320c800c03001e0f801f00400f800d10da207c032252000840420c64800920840014a00024508c23294a52bca5f94a529665,0x2a000de5003e5002a3003e000fe1001ff003e301002f8004188a0015ce715c5fffff225243c207295ce4ffe924624000a5184232ca451ffe30cbe1f8e0dfa7ff,0xe3ffc653fca33fc642b46df906701c6101c6528ca578c3f28d4360d8350c3f50d5f08ca0000a5280c83200000000200a000840420c6000002084028000f8c00,0x1294b52d4b52e49525494a14a921294a96a4b18c6278c5ce894a52a5ad482402947f19c0301c65294a7000a3297e5194721806018fe31fc651bc65948a7f8007,0xc60201f408e285ee711c4710be7388461004712047100a5490ad4b525295a9494a173521495ce4a5ce3b8e429525494a52a525294a5394a5738a54a92c49529,0x31ac043ac6b1a2048139c2738421084e138701c0482fc2c2242c2808f0b1c46018013584117cc6108d0fa3ff41ce83a2c239d004191007c18068581680010800,0x1e8fbd073a0e8b08f7401064401f07c0a1584a00042000c60200f4405711ce717cf710ae23880230902b8802b8887390330902709c8ff90e739fe10bc9ac131a,0x2c28c222fc2c280af0b5c460181f3585617cc6108d0]) (hintWords 1024 51 [0x4da784d13691a3a9f101a70e4390e439a783915054a7039a6cd00e4540e43992c390e4391345a6984d16839150240e4240e4390e08d234d71528da7439134ce,0x11f0e29347c4d1344d1367ea90401344d1344d9f854101aa1344d150e60e29239a4c1344da60406a44d0e04d90438136a3a884d13697a86a09f4406a04013438,0x2af101adabaa60daad0b82e31418aa6a50b82fab0a328ea7aac2d1344daa84daa6a71002f0bc2f0bc4daa04da9ea6a9440481206b120480d4351ab1786f0d838,0x10148d0148d01290a46c8a42912348eb6ad5b1502b4acc426c04c1304dac4390e425096aaaa03935eb210024276b1276afab4d9364d9365206b8d9364d9336b0,0x1b70fcd13ec3e41c4eaf4246d824af423aed3e0dd01af2bb298d13ec36334cd139b506ab8ad9b40bc24ae82f08ab708ab908ab5ad1406cc2f0beb8adeb34f923,0x2bfaf82f10c4343438345240be250bc2d10c2d0b4329342d0b42d0b42d0b42d0b42d0bc2f0bc2d0bc2f0b42e0bc2d0b42f0b42f0b42d0b42f0b5456e42b6e04d,0x1510601850024b3ece6f42fb36cc0becb09024b282fb26c8b1ec64968c9a64e88c18060180b6c50b42d0bec40b42d4942db0ec2089bc0bc3fb05252982f0bec0,0x2d0b5c00b4180b42db582d0b82dab02d9402f0b6136fed50b6cd0b6c10b42d0b6d50bed40bc2d0b6d30b42d0b42d0b6cc0b42d0b6d2b46d0a366a93e24061be,0x2e0bc2f0b5250b4a6358e834cd33a0180602db2ede0602fb75c2062dc0b4f30b4f30b8c90bedb0b42d0fc2d0b42d0e02d49d260b5c1b6c2f0b6da0bed9b62d7,0x251406140d034714340d04310edcb5ad3b46ceb1ec5b090110c43404340d2dfb782e1084240443710340b423b42c608c370dedf3582424018061c306018b002e,0xed4a1283b42db8ee2ab69010d0210d0210e6c949020d034718340d04310c2db4acfb202db0c2d10c2d4082d0d02d4f84310c340d02db86e010d0110d0110e6b,0x2ea0b42fba43f0fee8398180b8f3060180bee7b982d395294a4e50bee50bed40bed9b8ee1722d809024b902fb8ae008abfaf9c70bed7b242f3cd3e0b82d2c4b1,0x12efabe6f8468404eef7b76f6bd6f4bcef21344d4ec2d0b4241f42f0b42d0bc2f0b42d0b42dbc6f0bbeee0beedbb02424018061144502e0b82fbac2d])) n49_cfg n49_l7 n49_len7 rfl (by decide +kernel)
def n49_d8_4 := [[DE,GO,HN,JP,KL,LU],[FE,GJ,GO,HN,JP,KL,LL,LU],[CL,FE,GO,HN,JP,KL,LL,LU],[FE,GO,HN,JP,KL,LL,LU,MQ],[FE,GO,JP,KL,LL,LU,MQ],[F,FE,GO,JP,KL,LL,LU],[BX,FE,GO,HN,JP,KL,LL,LU],[FE,GO,HN,JE,JP,KL,LL,LU],[FE,GO,HN,JE,JP,KL,LU],[AT,FE,GO,HN,JP,KL,LL,LU],[FE,GO,HN,JG,JP,KL,LL,LU],[FE,GO,HN,JP,KL,LL,LU,MX],[I,FE,GO,HN,JP,KL,LL,LU],[AV,FE,GO,HN,JP,KL,LL,LU],[FE,GO,HN,JP,KH,LL,LU],[AE,FE,GO,HN,JP,LL,LU],[FE,GO,HN,JP,KL,LG,LL,LU],[FE,GO,HN,JP,KL,LU,MZ],[M,FE,GO,HN,JP,KL,LL,LU],[M,FE,GO,HN,JP,KL,LU],[FJ,GO,HN,JP,KL,LU],[EP,GO,HN,JP,KL,LU],[FE,GO,HN,JC,JP,KL,LU],[FE,GO,HN,JP,KL,LU,LW],[U,FE,GO,JP,KL,LU,MQ],[FE,GO,HJ,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LU,ME],[BS,FE,GO,HN,JP,KL,LU,MQ],[I,BS,FE,GO,HN,JP,KL,LU],[AE,BS,FE,GO,HN,JP,LU],[BM,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LK,LU],[Z,FE,GO,HM,HN,JP,KL,LU],[FE,GO,HN,IX,JP,KL,LU,MQ],[FE,GO,HN,JP,KL,LT,LU,MQ],[Z,FE,GO,HN,JP,KL,LU,MQ],[AQ,FE,GO,HN,JP,KL,LU,MQ],[FE,GO,HN,JM,JP,KL,LU],[AI,FE,GO,HN,JP,KL,LU],[FF,GO,HN,JP,KL,LU],[FA,GO,HN,JP,KL,LU],[FE,GO,HN,JJ,JP,KL,LU],[FE,GO,HN,JP,KL,KM,LU],[FE,GO,HN,JP,KM,LU],[FE,GO,HN,JP,KJ,LU],[F,FE,GO,HN,IX,JP,KL,LU],[F,FE,GO,HN,JP,KL,LT,LU],[F,Z,FE,GO,HN,JP,KL,LU],[F,AQ,FE,GO,HN,JP,KL,LU],[FE,GO,HI,HN,JP,KL,LU],[FE,GO,HN,JP,KL,KV,LU],[Z,BX,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KA,KL,LU],[FE,GO,HN,JP,KL,LU,MW],[I,FE,GO,HN,IX,JP,KL,LU],[EV,GO,HN,JP,KL,LU],[DF,GO,HN,JP,KL,LU],[FE,GM,HN,JP,KL,LU],[CM,FE,HN,JP,KL,LU],[BW,FE,GO,HN,JP,KL,LU],[N,FE,GO,HN,JP,KL,LU],[Z,FL,GO,HN,JP,KL,LU],[FL,GO,HN,JP,KL,LU],[Z,EM,GO,HN,JP,KL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l8_4 : LevelN true n49_T 8 n49_d8_4 :=
  levelStep_fast (nl := 519) (nx := n49_x7) (hintZip n49_h 5724 (hintWords 32 102 [0xa09018000042000c6020074084a02800d034007c1f11c40bc627fc63f3dee77c62f3dee77bdeffaa2a3aaeafabea7a9ea8aa2a3dceabdceabaaea3aaea5294a,0xffc1f0001f07ec20304000840003ff07c00c030007c1f07c05500001081f000df30008f810210042f8129f83eb580601ffe0f8160583e050976100420001f,0x826a64d488a5291a9924a4294a2908a5294a52980603beef94a57950547cbf294a52fcbf2941f07d3f497ff28a422c5f1247ff23dfffbcbff940d07c1f00000,0x20729ca42fe1027ca529ff029ca52c205294a52ffe52ffe5ffe10ffff087cbff94bff97f087ff087fffffcbff94bff97ff843ffffff087ffffffffffffffa104,0x208294a5417ff2ffe847fff423ff2ffff2fd08ffd08ffffff97ff2bfe847feffbd08ffdfffffffffffffbcbf7a0e77a10f41d0f43d1f47d0ffa1ff43de5214ff,0xc6f9be637cdf11840248b029085deca59c21f2a0a881605297f087df0892048121bfc36844a052088d1148524a0514845280c607ca5017e09084522208214a8,0x6360d4360d43f8fe3ffffffffe637ffff8cc61a861328c11fffff8fff19be6f9be631ac21d846108c030026318423085ff9be631be03010640066180c607cdf,0xc60982637cdf01806f98c6108c2120c0400c03004231be6f986619ac3b18643346d310613147631c76b0fffffffff98dff8cdf30ce3098e628fe3f8c0330c63,0xce1b86637c0e20876138801804200005280a0000a07811f01500180600000007c11000800801f06c47100ce34cdf31ac2304463085ff9be631be0300c607cdf,0xe700ae2000c0b18414982917cc632524b184611cc6314c6318c6298c631a48323ff348c6317e6303f2fa4c91184789a26304c131be6f83ee038840036001805,0x42318cf418df2991f018dff98c7108c06a40999000280053180e1b87ff8240000a018071044009802007c1f31a6003443b080d00ce000ac2000004024800000,0x3ffd94bbfffff294a5def7bb9f703ef67decbb3ecfb2ecbb3ecfb338c436cc6298c6318c6294c5318c52ffe637cdff9a26304c131be6f80df3182235846098c6,0x2d8902d88052edf62884511446118452a04541445008a017ce5108a228b65294bb29772297652eff087f652ef65294bb394bb794a5294bb294a5d94bbffe10,0xb0295e541ca5440a5297ff843e507c1f87c9024082388b0dfe1b116c5288bb300c030846d95052a0e54010646c05003e217c003180801502d8b7610856108c2,0x1064312a1304a4a52948042481264a12d4ddaa1044a11da1109222c44215842308029090268924208b6288426c0a5d885b294bb14045d94009c21f300c0297e5,0x21f84a1281605849a9826308c21f87e10fc3e2110a5294a2b0a10018c041e5083d1007e00808526b525288a2488a5099a208be63252e308466c9054a50810900,0x12d4c12d4b9254b5254a4b18c21f8c5ce896522a5ad4b5a9214a54becd8353f70521735242b5328152a4b12c4a9218292a80536289a9116c5108a52800e83bf0,0x38096522965229ef7394a529cb72bcaf2955229d5757d5f5154f2964a29d5751ceabaae53a8aa52945b152d494ae6a53f73a0efc8a96a4b22c0b2738ad4a5a9,0x6a1b06a1946f196522bfe637fe33186a184ca30465ffca3ffc649488190481384e429487395e72bc212925226358d6021d17582902409ce139c210842509c38,0x29524252a5258c610fc62e744a52952d6a4d2314d21c8c33587630c8668da620c26b0ec638ca5195e5f94bf318a3298c51bc65304c5194721806618fe31fc6c,0x85f94bf294a5294a5294a5294a52a4a56a5a9214a54b5250b9a90a4ae7252e741df214a92a4a529529294a5294ae714a9525892a5294a5a9825a9724a92a4a5,0xe7f9d08f9ce719fff38d07fa1430fd5f08c67f8ca529645294a5294a5294a5294bf843e5294a5294bf843fffffe5294a5294affc21ffffffffffff94a5214a5,0x231420f18b9d144a484b5a941d07f8fe33806838fe8fa108423e347fe327da36fc833a0e30a0a339c614587f4147f1fc601a063f8c7f1a07f1b06a1b06a1fcff,0x882a5a93b4e82a1a9494e50b9a90a7ee7252e72107920a96a4889152d4a11241d08921c862549625496a52d4a5a9425a9725096a6ed53429524ed0b4ad4a625,0xe794aff948e7935039a24d90d0829512414a5294b2914a52a0a8297e5f94b2f94b2917fffffe52a1a993528210a52212d4a0852fdceffcbf4ffe9246246b525,0xe8394e8fa0e8f9d0747ca5f950541508415052a0a541ce5fa0bf2a245414a5fc8a0280bffffff225242946e70c001ffe30c621948e7923e8948a544a48ffff2,0x9f20ca4f9064f8c8468c3f20ce0b0ec038c84194af187e51a86c1b06a1848a1abe11fca5ffd054150547ca5ffffffa0a547ffff9fe7fa3e541fe7fa0a52a3e8,0xf4088225eca1044a11ec11584410bf620846100441204410012010841fc8398060f8c8f2cca478005194bf28c8390c0300c7318fe328de3210847fc0099064,0x8b45902fa10458968fac84421f1420826c1a2210828088421046018013584117cc6108c47a3e541d0511c45420a211500419040480c0284c128001080031808,0x1a9314a32252473bff9fe7f9fffffffe5f97fff97e3f8fe9fa7e1f87ffffff124488fa108441104204240d061a110fcfe81fc6844d1f1044822208423e85a10b,0x3e44202e1352e0a445739c94b84e11ddf338ce739cefb9d0721c8fbbee715c5841cefb9c06bbe977dc977c4e1062e8b9df713f3ffcc731cc330ddffb8a533523,0xce4a5df739c52b9dffb9c977d24745c8408e2398661fdcefc2104411087fff1fc7ff88220fe7ffcca5fb5226a7e528889491ceffcbffc3e52c13ffa7e4fc631,0x651b86018063f8c7f1946a1b06519465195ce2fe2007e6373865185ca70465294a36b46e719c6399c677dce73bee73bfffb9df7381f7383ff95ce0a4cd4b82e,0x4294452904d28be608826288a8208a82894028980288e1288a2ba8a20880e715c5195c370dc30b8a32b8833b8a3b38a369465738a5000a51b8ae19061715c5,0xad5354d53545534a56a8a755d47baaeab96ea2a94a508a5288a601806108c541505408a24010641405002c217c003180801502288b610856108c2008a2409a2,0x1ca704657c4a36b4646b48168481384e42948729caf084a46b48dd374d08745d34a4090278862708421094310e02d095ad295ad2def7b94a52dcb72bcaf2954d,0x4d1000e715cd1b5c370dc30b9a36b8833bac3b38e329465738af000a32b9c51bc65705c41946e1806018fe31fc6c1a86c1a8651b465738af8801f78dce1a861,0x2c208be6f9ac2b0be62a0a83a082388a87a0a2b08a8020c8281a06014260940682c268be0018c0401a813445bd942089423d8227da22b0a22fd9e21184017c48,0x2273c4f1394f12c5ad395ad295ad2fed6f94a52bcb62bcaf295ad2b6cdfb7edf95ed295ad2be368fdf17c5e57c4b16b5e41360d110a51360d114a5288c030026,0x3ebfafffffff12449ff9cff37cdf38cc619c7f2997f37ca35ffe3ffc670fff7ffc256b4a56b4a739ce5294a7394e72bcaf295ad2b4ed3b7edf95ed295ad29e27,0x10b4150b421c89b9a8fad1f42ddf8a22847d04421c8fa10112c224150b3a102b0908720c842008fa02140ae2421c843889491ce4227fffffffffe5faffffafff,0x11f47ffffa11f47c894a108fa17f421055a168fafe442231423e83a102b09081a0c342068f8ce140ae2422c24150bfa10512d0d4a1257210843908439c8423e8,0x8a1848a9046327c68721cefb9dffb9df77fee4a5df721055b9dffb96b77d64745ce71cee37cce738c677dc077dc10b9d7fb9c1338ae5fdce099687211042108,0x4410012010841c88300c03248b229240016432ca43211a30c88338243b0243210612b472914641c8601806318c651c86c1a86c1a8642109ff801320c9f19492,0x5011084208c03002690822f98c211892448a8920a2688a8920521200832080901805098250002100063010092044112f250822508f208ac210ac21184011048,0xe751c2651827398c739ce739ce784e10822089fe1f9c3e84404280cc61fe0387c61108248409087e0587cbf87e042420f8c0842425014a10210441360d11084,0x2529492d6a4c731c866fda627c26298e6398df37cc631826b1826f9bfffffff39cc639ce73ffe637ffffffe7318ecfa8cc32bff31bffffffff9ce739ce731be7,0x1a9218296a4e6335293b4266a429f98cd4a7ee318c6934a96a4ad6a52d918d2918d262549625496a52d4a5a9325a9325a96a54d0a5490b5a94b631318f1898d1,0x81204e709ce108421384e1c070198c6318c03990636a46370c631cc65f8c6318c00980230c46619c031ccc318c6418da31cc6368c7f1cc6318c6708c77f8c6d,0x2270c4330dc277c62f3dee77842f9aa2a3aaeaa842a7a9ea0a82a385413a8210842a0a82a0a8873903309035384e727fe439ce7a843526b04c6b1ac043ac6b1a,0x1a1ffc3ff8421087e1f858c6318c6318c0b02c6318c0b181b7edf0cc330d83f9fff3fdadfa8435eabaaeabaaf842aeabaa50541fa82af84210854150541506f1,0x3f5a8435aa2b547c3f0ffe847c21084280fd1f0fc24437ed412654591641d054042143fe10a148655885542857d48086cd6fc2d0cc360fe6d6cff6b7ea10d7e1,0x209486310c2610b9c190641485a90852483536835247052173525835328152a4b12c4a9210a92a80528fa3e198661423f3fa3ff422c8b211f0a02144eb59fd08,0x20715c42f9ee21184315c4815c43fc2228c2c2bd84738de8b0be8b0943b0be3508e738ad04b5300b9214b9d077e0d4a65094212939d24a5296a6096a5c96a5a9,0x2e77c62f3dee77bdeffaa2a3aaeafabea7a9ea545513aaf751ee751d5755d575294a1405030cc3ffcd611c7047d0810903418701fc6010863f8c7f1a07f18ae2,0x471c11f4204240d061c07f1804218fe31fc681fc620882710442f9c22118431044810443242c2fc0820844738fe8b0be8b0b43c0b03d0ae7b8af189ff18fcf7,0x1405030cc3f84c1]) (hintWords 1024 51 [0xd435023b42ff08c23b7abb0d8370dc42352f7bc9d07242315c38134d4350d3454360d8404b9cf17c36bfafd0d83640100bf2fb3a294899ce1784b12c4010040,0x3f350d415c5735304c0cd4350d4350d4c0ad1c070008c23350d4350d4352fb350233526e35254350d4350d4be057bcc238545781dd17295208c5708c5708c57,0x22be42fbd44c75153c21283b5d34fc36350d4c1ed2c1b0519c67abcd4a54d4352fc350673526f35255350d415ef419c57749cb19c5719c5719c57350d419d3f,0x4b75c20c1f0229c2dbe92f7581a5004c13308c1822c06ff0884c132cbaf2b0a582289c2f1302f132160be08755cc5504c0bc4c0bc4c1302fc2f0ac2705c004c,0x36c570ac0d000e1000d84b4cddb368dac5020c244d394e54004d0804d400cd3c5323344b7681ac4f12c47100d8d4351d90830f350d40d8cd121d806b0ec370c,0x2f0bc2f0bc2f08c233ac233ac423ac422b1e008cac08cac08cac3aceb08d3fc5c2377f170627195c2f778180602f0602f10842c386773716c2f04bd86777155,0x6c1b06c358af2bde32bcaf0f43dc64e834cd32bc23b7cd308c237882308f1808d3f08c370dc3f358d60ff18b002435824090241344d0907d1342f0bc2f7842f,0x2f0bc2308de608c230b4d034039094b0090e70fc387902d0fc2d0e02f0b42f0bc2d0b42d1b06c1b06c1b04d2a04d44c6c1b06c1b06c1b06c1b06c1b0da3686c,0x390e672962187a1e70902408c23b46d0c8c370df22c872050423c7f1e33c37c7501c72170886708c23504232c4220882308ee0adc2308f1b08f1a35cd70dc37,0x67cb8222c02235cd719c2f0bd370907dcb72ccae7596f2aca728c9e807b4679d25a7b042c984210a197a4232c42d08c234d82308c2308f25c903708c23b86b8,0x2d4d867cd6e3ac69b9da5c7bc5919ed23673450439093333673240b31cc0cf088220886719ee20886719f2f19c222749d364d919c677b86719c2308867c9c22,0x1400ff2f08b1bc6822afebeae422134cd134cd134cd134cd134223344d134227c0d009425504392c7373b5280fc4b0bc2f0bc2d0b4672746719c67cd82d36728,0x1806333c7f1e0b4180605c1721b061f41705c1733a0b45c14050140504e040140507cd384e04110441ccb1d104410ae1a7cb31c73380882f0fc3fce43fce03f,0xf321134241f44d4f424090240a84b1002a0a83c0f32033824974ce4f424090242bc18])) n49_cfg n49_l7 n49_len7 rfl (by decide +kernel)
def n49_d8_5 := [[EM,GO,HN,JP,KL,LU],[FE,GO,HN,HS,JP,KL,LU],[FE,GO,HN,JP,KL,LU,LX],[A,FE,GO,HN,JP,KL,LU],[Z,FE,GO,HN,JG,JP,KL,LU],[I,Z,FE,GO,HN,JP,KL,LU],[FE,GO,HN,HX,JP,KL,LU],[FE,GO,HN,JP,KL,LU,MB],[FE,GO,HN,JP,KC,KL,LU],[FE,GO,HN,JP,KL,LR,LU],[BZ,FE,GO,HN,JP,KL,LU],[AJ,FE,GO,HN,JP,KL,LU],[I,FG,GO,HN,JP,KL,LU],[FG,GO,HN,JP,KL,LU],[I,EY,GO,HN,JP,KL,LU],[EY,GO,HN,JP,KL,LU],[FE,GO,HN,HO,JP,KL,LU],[FE,GO,HN,JP,KL,KN,LU],[FE,GR,HN,JP,KL,LU],[FE,FW,HN,JP,KL,LU],[FE,GO,HN,IB,JP,KL,LU],[FE,GO,IB,JP,KL,LU],[FE,GO,HH,JP,KL,LU],[FE,GO,HN,JP,KL,KQ,LU],[FE,GO,HN,JP,KL,LI,LU],[FE,GO,JP,KL,LI,LU],[V,FE,GO,JP,KL,LU],[AA,FE,GO,HN,JP,KL,LU],[FD,GO,HN,JP,KL,LU,MY],[FD,GO,HN,JP,KL,LU],[DJ,GO,HN,JP,KL,LU,MY],[DJ,GO,HN,JP,KL,LU],[CA,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JN,JP,KL,LU],[FE,GO,HN,HP,JP,KL,LU],[FE,GO,HN,JI,JP,KL,LU],[FN,GO,HN,JP,KL,LU],[EH,GO,HN,JP,KL,LU],[FE,GP,HN,JP,KL,LU],[FE,GH,HN,JP,KL,LU],[FE,GO,HN,HT,JP,KL,LU],[FE,GO,HN,JA,JP,KL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l8_5 : LevelN true n49_T 8 n49_d8_5 :=
  levelStep_fast (nl := 519) (nx := n49_x7) (hintZip n49_h 3900 (hintWords 32 102 [0x3ea423ff47ffffffff423fffffffffd480fd5f0a11ffa3ffffc87390330902709c9ff90e739fe10fc9ac131ac6b010eb1ac6881204e709ce108421384e1c0701,0x2952430825308c610fc62e746529492d6a51f47ffffffe847c9f6a1bf220e8b20282a0ff0a03f3a3e8fa11645908ffd1ffa2d647fffffd08ffffffffec42bec,0x6c1306a11c2d1285753441135a9b41a90a490b412d4c02e6a4293b9cd4a7ee741df940a96a4b08253094212939d262549625496a52d4a5a9825a9725a96a550,0xe31906228fe318c6320463fc4631245030d233084382528408481a0c348d230084318c6340da31245088842b084610c521204d10dad4d9a2fb465434524144a,0x7188c6619c031584318c681cc6318c6708c5710c6410da319c63688631c06018c6619c031584318c6347c6318c63180130044110c8418fee18dc318c831b462,0x2108401087e0f8000000000018050180503e0f80e1384e7000e10042057c2050021f84e1004e080c6300c6318c009803f1cc831b5231b8631947f18c631cc23,0x12a4a529481204812e4b52d4ddaa6852a49da10b5290c62001c20738120c8290b520380e10040000004037ed013e70140701c0f0040101413ffffff9ce001fe0,0xa5ffdceffca52948e713ff27fe42942e53824fb9c4290a4f93e4085240352d49c006a527685cd48524705c90a5ce038126952d495ad4a5b2002407380c4a92c,0x97b284112847b045610856108c20088240882011ce205c5715c471dc52d9c52b9ce73beef85cd705c57108e71085297e529084f95ce2948e713ffffca55398e,0x2157d8d67d520855257c21089ae6888e209c221084119c6704cd1045f31ac217cc44391f414561150810900419047380c0284c1280010800f98df0201f409c2,0x361285755841115ad285a1286a1a95a5694b22c8bf08421295ad2b6adab421a964d2942d0fe218fc21084250c8310b4242b5adf90b2fda52f9e45284210bfe1,0x6004c2088d04351f40ac2401064400d002c21540031808035020883610442fd822118401044810440241a26c082084473044131c454585f4144a0304c02847,0x1cd4b46e1b86d4a5b200243738691a4601806318c6d1b46d4a5b18801f88dce1ca5290dad6c46d6a6e068e6068e6d1c9ad1c9ad1a86d1b46a19e2d689b068a06,0x127034730346420e4d68e4d68da368da368ef16b6ed6de6d6cef7bde4d6caf2bc9f27c9aa6a9aa6a9aa6a9aa6a94d544eaba8f755d5755d5255d4aba8094b5b3,0x8dd374d0874dd36440902788627084210c8310e02d081292102e0a48370dc322524900121b9c348d2300c0318c6368da3225218c4009846e70e419046168c21,0x2522b4ad29645916722ca456b5a56b4adfb7ed9b66c6aa4c6aa45934a56b4bf8ce339c6719aa4192a41916522c5ad991ad205a1204e1391ad21e4797c21911ad,0x832200681966014260bb65001610be0018c0401a813450bd942089423d822b0842b08461005f1204d100ad694ad696739cc856b42d214f294ad29488509432,0x9f2fcb5084a46308c6318c6042c6158c290240ffe1ffc21084250fc2c0b02413601112026c1a2835a2300c00988208a663584299a086a3e828ac22a3e815848,0x21094a10a8a1094a10fca10fc3f093ff20661206a1a90a527cbf2d4212f48aef49d5755f08545574a40903f5055f084210942a0a82a091ad205a1206a1f90a5,0xa4094240d435210a529484394a5b14a579421084a5210a529484f94a5f94a5a9421084a50842429495ad6b5a8435a94aa2b0a5294b52d4a5290240ffe1ffc21,0x244ad6b5a84352bde5204817bc2ff8421084a1785e17849ff9033090350d485293e5f96a109495a92b5ad6b5086b52d6a520481ffc3ff8421084a1f86a1a8485,0x454204240106410150300a1304a00042002a6354080550208837b284112847b045610442fd82211840104481044024a440c8240d435214a4795e578425a9255,0xa551585294e739ff3ffca5f97e529484210a509145090e721ce4390e42948439484390e4209b06888420a022102111806004c710447304c2088c44151f41456,0x85ffca739cff9ffe42108521c87390e721c8721c8721085294a4210a5214ad29ca5290a5204bf284a529ce739085294a421084394a5394a5f94a5994a5214a4,0x8a1dd57f8464948849488739ce49488739cff9ffe421087390e721c8721c87210a521ce579caf2bcaf2bca7216e7210a5210e7214e729273217f329ce7393ff,0x7320ce0180e3214a4380051966320fe300c031cc63f8ca3f8c84210ff000e41909f20ca4f9064f8c8468c3320ce038c2068c84194bf1ce651a86c1b06a19c27,0x841104d490e4099a208be63252e30846921a268a482252840848020c86a5a2689a94a52900849024c9425a9bb62212444888423884610044120441240701084,0x42481264a12d49db11404911c42144401184814849134446b48168481384e46b48791e5f086446b48dd374d0874dd36440902788627084210c8310e02d0b5a9,0x1f26a9aa6a9aa6a9aa6a9aa8a9aa39d573aaeabaa4aba94a529ad4b6e2689a969e1f3344d17cc64a5c6108d24344d149104a508109004190d4a84d129294a520,0x1ad2b508fb7edfa24d415ad2fe2847ff1fc7e8949116b7e4435ad410a54111241d124064147e4d6a1486358854828549480caed69fed6fcf7b9e4d6c8f2bc9f2,0xc690cc61fc6537cc51b46e1806618fe31fc6c1a86c1a86d1b47173a3f898dff8cc61a861328c11cbf190dad1950d414a56b4bf423e56a1a542248b211244905,0xb22c8ad6b4ad695b081dbf6fd8d54190548b2694ad694f1840e789e2754830540322ca458b5a7338df3346d30cd61d8c3099a36988309883b18e36b47273a5f,0x6018063f8c7f1b06a1b06a1b46d1c1ce81e2001ce37386a185ca704723c6436b4652c205295ad29e10390ad83604290a529e1287e0190612915a5694a791612,0x2e5795e522a243aaeafaa6a2a9e5210843a88a39144510a4511445100e741cd1b5c33b86e38c2e68dae20cee38c2e20dad1c1ce81c0090dce1fc6577dc51c06e,0x84ffc9ff93e4f90a4f918461087390330902709c85290e72fce5f842526b04c6b1ac043a2eb052048139c2738421084a138701c049189091890f7b9c85290e5,0x264fdadf214a4f96c5a966522ba4eabaaeabaa2aba521084fa88af9144510a4511445108d6908d693f6b7c85293e5b17e59948c6118c6318c6318c630ac61484,0x105291074150d4151f2850129504220a4420a8b211f2a0a541088214a4fa11ffce7f2a145614a8414a821084ffd08f93e4f90a8091450a1042a3e4f909fb1093,0x2668ec638c84190a527cc62fc669987f194d3314641cc601986318c6c1a86c1a8651fc642109ff98d320cc61a861328c11949f20c9f1a0a8210a527d08f9085,0x37cc42186620cd61d8c3219a309883]) (hintWords 1024 51 [0xa635b37c8c24090d6092b235a9d358a6298d6090d635a5e358d6090d68a44e2984e29824298247e024090a6138a6138a62984e2984e138a6138a6cd322b92ba,0x30cb503840438405010e0384044b4e5397e5394e5390b42dcd82dc97240b42d1344d0b44d0b42d0bc24cec240904b0fc242d424298a63582435824298a609024,0x126499ff12d26498240e024c442b12dfe1344dc40401344d7f440cf71947caf3e4f987ae5cf0247ec240b61c7e82d0b42d0b42d0b42d0fc3f0fc380e038cec3f,0xb12c43f0a4290fc3fba43f134381342f0bc2f0bee70bc4d13438cfc38134381344d13438b9ee81344d0e0381342480a01090380933e12c240920012c24c484b,0x2062ecbb2ecbb1bc6f1bc6f12e0515054152ef10054152044451144714bb838bac240907dbac241f4b42d03fd02789803f0fcb42d0b12c4b19de5f0fc3f2c4b1,0xaf2bef1bb43812c2f0bc2f08c23bb6f008c230e03812c23])) n49_cfg n49_l7 n49_len7 rfl (by decide +kernel)
def n49_d8 : List (List Nat) := ((n49_d8_0 ++ (n49_d8_1 ++ n49_d8_2)) ++ (n49_d8_3 ++ (n49_d8_4 ++ n49_d8_5)))
theorem n49_l8 : LevelN true n49_T 8 n49_d8 := (LevelN_append (LevelN_append n49_l8_0 (LevelN_append n49_l8_1 n49_l8_2)) (LevelN_append n49_l8_3 (LevelN_append n49_l8_4 n49_l8_5)))
def n49_x8 := toC16 n49_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len8 : 362 = n49_d8.length := by decide +kernel
def n49_d9 := [[DT,FE,GO,HN,JP,KL,LU],[FE,GO,HF,HN,JP,KL,LU],[CB,FE,GO,HN,JP,KL,LU],[CS,FE,GO,HN,JP,KL,LU],[DV,FE,GO,HN,JP,KL,LU],[FE,GO,HN,IO,JP,KL,LU],[BA,FE,GO,HN,JP,KL,LU],[CV,FE,GO,HN,JP,KL,LU],[EA,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,JX,KL,LU],[AK,FE,GO,HN,JP,KL,LU],[CY,FE,GO,HN,JP,KL,LU],[ED,FE,GO,HN,JP,KL,LU],[ED,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,KZ,LU],[R,FE,GO,HN,JP,KL,LU],[DB,FE,GO,HN,JP,KL,LU],[DB,GO,HN,JP,KL,LU],[EX,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LU,MJ],[D,FE,GO,HN,JP,KL,LU],[DG,FE,GO,HN,JP,KL,LU],[FE,FT,GO,HN,JP,KL,LU],[FE,GO,HN,IW,JP,KL,LU],[BE,FE,GO,HN,JP,KL,LU],[CE,FE,GO,HN,JP,KL,LU],[FE,FV,GO,HN,JP,KL,LU],[FE,GO,HN,JP,JZ,KL,LU],[AL,FE,GO,HN,JP,KL,LU],[CG,FE,GO,HN,JP,KL,LU],[FE,GF,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LD,LU],[S,FE,GO,HN,JP,KL,LU],[CK,FE,GO,HN,JP,KL,LU],[FE,GN,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LU,MN],[E,FE,GO,HN,JP,KL,LU],[CN,FE,GO,HN,JP,KL,LU],[FE,GO,HG,HN,JP,KL,LU],[FE,GO,HN,JP,KF,KL,LU],[AO,FE,GO,HN,JP,KL,LU],[BL,FE,GO,HN,JP,KL,LU],[FE,GO,HL,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LL,LU],[U,FE,GO,HN,JP,KL,LU],[BS,FE,GO,HN,JP,KL,LU],[FE,GO,HM,HN,JP,KL,LU],[FE,GO,HN,JP,KL,LU,MQ],[F,FE,GO,HN,JP,KL,LU],[BX,FE,GO,HN,JP,KL,LU],[FE,GO,HN,IX,JP,KL,LU],[FE,GO,HN,JP,KL,LT,LU],[Z,FE,GO,HN,JP,KL,LU],[AQ,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JG,JP,KL,LU],[FE,GO,HN,JP,KL,LU,MX],[I,FE,GO,HN,JP,KL,LU],[AV,FE,GO,HN,JP,KL,LU],[FE,GO,HN,JP,KH,KL,LU],[FE,GO,HN,JP,KL,LU,MY],[L,FE,GO,HN,JP,KL,LU],[AE,FE,GO,HN,JP,KL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l9 : LevelN true n49_T 9 n49_d9 :=
  levelStep_fast (nl := 362) (nx := n49_x8) (hintZip n49_h 6620 (hintWords 32 102 [0x81384e47fc8739cf5085e4eabec2314c555810f54c5315f2048709d4151c210842a0a83d5302c3b3e4e87e4e84fde84fde86a1f86a1e85fde87fde87bd53181,0x2e77b5af3dee77bdef633ec633ec632ec630ec632ac633ec631ec631ec6318c6318c6318c6318c6318a6ab1756157c2ab8bab0ac2b0ceb18c63187610e720661,0xe73fc21793ec6308c6318c6043f6318c6102409d4151c21386a10a82a0b0ec63181f9181f91813b1813b181f8581a85817b181fb1816319d606ed69ead6fcf7,0x1ef7bd8a6298a6298a6298a62aeac2bf8bab0abe15856158561876319d57f1d57f1d51f1d55f1d5571f5571d53f1d53f1d577aa631846b48168481384e46b487,0x212925226358d6021d17582902409ce139c210842729c2f39f01c07e4387e4384e7384e7387e1386a1386e72f70c0b31d09ce1bc627ac6353dee77c62f3dee7,0x2ea39eeaadeeafddf18bcf7b9def7bce73fd5151d5757d5f5315d5315d53d4f55d5157e3751d573a8ea3deeaba8e779cea529449488190481384e42948729caf,0x98d635808758d634f2048709ce139c210842f39ce738701c05e4385e4384e7384e7385e1385e1386e73f70c0b31d09ce1bc627fc63f3dee7babf1babf13aaf7,0x3eafa8aa794b2516ea3aae751d4779cf751caa5295f2dcbf2dcbf3dcf72fef7b9cbfbdcb5bdca7397aa6158ae96f7510e720661204e1391ef21ce73bc2179358,0x21d6358d102409ce139c2709c35384e138701c07e4387e4384e7384e7386e70bce70fce70f70c0b31d09ce12ca452ca453dee7294a5396e5795e52aa453aaea,0x370beef085f35454755d5fbb15f0b03fbf5550854f53d575055f0dd4155c37b86e1386a70a82a0aaa1ba82439c8198481384e47fc8739cff085e4d6098d6358,0x35384e1384e1387070d701f90e1f90e139ce139ce1b9c2f39c3f39c3dc302cc7c27386f189ee1fc6e1fc4e1fdef7b87e7b9c310cc3709ce70be3179ef73bef7,0x3709c2a0a82a0a83f0dd5f0dd470dd5709d47385e1ba9e1baba162981eaaf7090e720661204e1391ff21ce73d4217935826358d6021d6358d7c8121c27384e7,0x2e7386f8386f8387e4387e4384e73fc270d4270bce70fce70f70c0b31d09ce1bc6270c4330dc277c62f3dee77842f9aa2a3aaeaa842a7a9ea50541ba82ab86a7,0x3e7fffffffffff9fe7ffcff3fcff3fcff3fce439c8198481f9c27391ff21ce7f9cff085e4d6098d635808758d635721c3721c3f39ce709ce7b84e1b84e1b9ce1,0x1e73dd5751ce739cef7bdff5454c5754c5754751d5f57d4f53d4a8aa3f39d4751ce739d4751d4751d4a52be7f9fffffcfffffe7ffffff9ffff9ffffffffffcff,0x3ac6b1a2048139ce739c210842709c380e03721c3721c2739ee1386e1386e7386e7387b860598e87e7386ea3c6ea3c4f189ce73fe31f9cf755d4739ce73be31,0xe7ba8e7ba8e7ba8e7ba8e7ba8eaba8eafc4eafc4ea39cff39d5539d4f39d4f39d5d5314c575473a887390330903f384e723fe439cff39fe10bc9ac131ac6b01,0x3effbceff9feffbfffffcfff9fffffdfffbfe7f9fff3fcff3bcef3fcff39e313fe31f9ce73be3179ce73bdef7fd5151d4757d5f53d4f55d478dd4789ce73abe7,0xbf084a48e098d635808745d60a721c3f390f10c4e109c3f084a70fe21fe038386e721e2709e270fc270d4270bca70fca70f70c0b31d09ce1f9fe7fffff3ffe7,0x15f211ad21ef73bc9755d4f211ad21e5793e4f9309d5315d2114d2354d5354d5354d55ee4b90e4f9c97511572288a2288a2288a2123120621204e1390a521ca7,0x21911ad2374dd3421d374d97ce4390e13c431384210864188701686e721ce709ce70fc270d4270be470fe470f5ac0b1bd09ce139c9721d5751c846b49525d57,0x3ea9a8aa797e725c8725d4455c8af92ea215e4ba8975115f21ce439ee4bdce4fdee4adee4796e4796e4ff6ea613ecbaba4bdc846b48168481384e46b48791e5f,0x14c530bd53d8cf97a5f97a53f7a5ff7a5af7e5af7a5630bdea8b2515ead2bfa5695a2e9455318ae94eababa524624246243dee7214a4396e5795e522a243aaea,0x3ed6bfeffbfefabd9d6318c6318c6318c67d8c6318c631ec63dadc7df87ff0fc3f176318c61d8fc3f0c63185948a5948b5ad6a5294af2bcaf2bca5530ac5314c,0x3aa5695afab4afe95a5695a5694c62bffef7aafffbdea8fdeabfdeaabdfaabdea98c677aa3abaababaafb5bfab5bfffebf633ec633ec633ec630ec632ac633ec,0x1f87ff0fc3f05c3cac6319f2b0bf2b0a7630bf630bffb18c2feac630bd6158c61d8c2dd8c2fffffd6b5ad6b5afdff7fdff7d5f57b14c5314c5558a6754f6318c,0x3fdea98c63fbd57fbd57fea5695afab4afe95a5695a5695f633aaeabfd3abfdbabaa2b5a52b5a5ffebf294a5795e5795e52b1856318c6318c7b18c630a56b4af,0x1930b43ff87ff0dc2c0b027084210fc3f0b02c0fffffd6b5afeb5fd6b5afffffffffffeb5ad6aceabec57d8a6754c67d556319d57d8afffbdeabffef7aa3f7aa,0xfff87fff858c0bfff0ffff0f7ea387e1b87e19b5bf607ec607ec607ec604ec0b4330d43f67c336b67ffffff6302c0bd95086ac6318c6318c6318c606ac6318c,0x19d631ec632ac6318c61d8c65d8c64fff9d4330fe61fd6a1acfff9ffffffea1a86ac5314c5315f63181fa98a62941507ea0abe1084215054150581fffe1fffe1,0x15a5318aea8ea3abaafb5bfab5b5fd6bffb5bffffffad6b56558c6318c632acfb18c6318cab18c67dadc7ff8fff15c571fc7f0c631956558c6558c61d8c6558c,0x317c318c67ce739cf5ad6a739cfffffe739cf5ad6aceabec5319d51d8cab14cea98a62bfdeabfdea98c657bf557bd53fbd57fbd577aa5695a3ab4a3e95a5695a,0x3aa633ec633ecb35a7675956b7f56318c67d87b58ff6b7ff6318c63d87b58ffad7ec6318c6318c630ec6318c6318c65dadc7d976318c67d8767cf83ff17c5f17,0xf5ad6a7b58fffffe7b58f5ad6ac531476318cea98a6298a6295a56bead2bfa5695a5695a5318aff7aaff7aa63195efd55ef54fef55fef55deabe7eabaafdfaa,0x1bf39ce7fd6bf67d8c630ec6318c6318c67d8c631876b7073e0e7c1f07c1f07c318c67d8c67d8c6758cffd8c633f56318c7b18cfb18c63187631876319fb1edf,0x9f2fcb52ccac2755f6318a6298a628aa6158c21dbd27dbd255bf255bd23cbd27cbd277aa21084fa88af9144510a451144613a4392e4e90ed69ead6fce739fed,0x3f5ffd8c6318f64bed6fe5f97e5f9564c6318c633ec6318c67d8c6319f6318c67d976318c67d87645adc7e388ff11c4712c464c6319f611ad211ad24eb3a90a5,0x18a53551fab4afe95a5695a5495f633aa63187ef55fef555efd55ef54f9755f9755dea8eaeaaeaea99d67d9f6318c67d8767dadffd956318c67d9f656adab7ff,0x9ff93ff24c932149f2308c275843b184fb184fb184ab18479584f958463187230972309f6b7f56b6b5ad6b26b65f97e559565f6318ceabec533aaab14cea98a,0x245fd7f5ad6b52bde5617af63fa52ca457bdeffbdef7bcaf796e53beef395ef7bc8d692a46d5a4ffe7f27ca5f93e5f97e5997ec6318c2318c6318c6158c29084,0x2acafc2c0f6b5a8435abeb57bc2f0fde17fc3709c3709c210842f0bc2f0bc25948a5948b5fd7e5797e52bcaf2bdef2d5eff95e5f95e53bde5fbce5fbdef794b2,0x1e1787e5787e5784ef787ef386af0bde5ff5ef607ec7bfe1386e1b84e19fff3a87f3a87f3387f5a84f50cc330d4357bc337fdff7fdf5fd6b5786af7ceb59d6b5,0x3efaffffffffff9ffffffe7fbdefad6bdab3ecff6a7fddf779fe5948a1904a1a86a5294af2bcb57bde1794b2916b5ad6a10d4af794a1905ef0bfe108421285e1,0x3a761fa52ca4539ce739ce739ca7394e539ce7394e739fffffebfafebfaffff7ffeffbfefabdf5abdffafebfafeb5fd6bfabebf7bfefffdff7ffefabfef7bdef,0x2e7ffef739ef7ffce7f9fe73ffff3dcf73dcf73dcf7396522965229ce7394a529ce729de7795e5f94e5f94e539cff39cb539caf394b2914e739fffffcaf79585,0xe72f5ec2b1fd2fcef3dcbfbbee72fedfffedfffec7b7cef7dbffffebffdab6ffcf6b1fff7ffef39ce73bec779feffbfffffd9fed996efcf6b1fffffdfffbee7,0x3a761d87e9ce739ce739cb2914b2914f6b1caf2fca53bcefb1caf2bca5948a7b58fffffe57bca5948af39cff3dcf7394f72dcf73fcaf2fcaf2fdf6fbde5abde5,0xe4b90e4791e4f9ce739fffffce739feffbcef39ce73fdff7fffff9ce73fffffbfff79ce739ce739fe739ce739ce739ce739fe739fe739ce73fce73d4e73fce7,0x1f12c5adf92522125224ff3fbc8f2fde5795e5795e5fbc877bc9f79c9f7bc957bc8f797e497e44ffffffce7f2bde5613af63fa4210847bc8ff91e4790a4792e4,0xe57bcbf29dbf69ca56b4b52fdb56fca56b4bfffffff97e5797ef2ffe5ffcbff97ff2b0bd6b1bd295ad2b7edfb7edf97ed2dca76dda7295ad2fe3f8fff1fc7e5,0x1e5795e57bcbf797ef2bde5f95bf695bf6fdbf6fcaf694ad695f17c7ef8be2f2be258b5affbcbf3bdef2ffef79cbf7bcb57bcaf797ad6158de97e77c6e5fddf1,0xbf2bc9f2fcbf2cca49489ffffff9cfe5ffca42109f791ff23c8f2148f23c8f23de43cbe4fc8e4fcaa4acbe4ffcbd9308c9748725c9721c856b4a56b4bffffff,0xff39ce739fe73fffff9ce73feb5f9cef3fce73febfa9ce73febfab0fd3b0fd3febfa9ce739ce739fe739ce739ce739ce739ce739ce739c92910929127f9ffef,0x27ffcff5786a17d4f6b1ea10d675acff5657e1607f5ed4f6b1eb5086b5ad6b5b86e1fd6e1386e1fd4e1f9c27f8421086e1b86e1b84e739ebfafce739cf53fce7,0x3f5fd7f5b9ee7f9fe73ffff3dcf73dcf73dcf73ffffb7fffb56b639cefffedffbeddab2ccff6df3fcf7bfeffb9cf50fe750fe763d8f5fd8330cce709c35b1ea7,0x2bfa9c2709ce139c210842709c2709c3f39c3f39c2739ea70bce70fce70f4ec0b0ff09c2709c270d8f63d7f5f9ea7ad8e7fffff3dac7fd6bffd7f53dac7afeb5,0x1e5f95e4257e4fd7f5afe73fd584ed59fe90b5f9484213ff27fe499264b90e4b90e4293e4a93e439ce70cc333d4e709cf3ffe6739cf5086bfafe6739cff086bf,0x21931bf0b03d6d5adab5adab6ad086adab65709c3709c310b43f8863f084210c8310c42d093ff2549f9feb39fe7fad487ffc9ff9c9ffcc85293e5f97e5997e4,0x3f38ce3394e328b5b3ad5a79fdbf99dbffcdf2fb7f27b7ad6358deb7e7fc6edfdff13b6bf6fea70d427acdad9d6a1a86adfd661a86bf93c350be526b65f97e55,0x350d43fa90f5a87f5386b50fdf52d43ffd4af0ffb5ab03f656bf09c370dc270cdad9feb3ab7f39fe7f935b2fcbf2fca726b5ad6d5b56cdb56d5b28b5b1fc671,0x3f3ffcbff9484210e721ce4390e4390e4390e4290e4390e427fe4fd6750d481a86a42949f2fcb5084b5256b5256b5ad6a10d6a5ad4a40903ff87ff084210943f,0x1b76ffe78c5ad8fe278fcf13c4f23c6516b4e721cff39fe721ce724e6439ce7393e7a9ce4214a439cbf394e4f9de5f9fe5393e59949ff90ff39ce7613a761fa4,0x1f23b7f23b7ad6358deb4f13b4f13b4e76fff6fd8edf9cf5ffdb56ffff6b7e7b58ff93dbf6be526b64795a5f97e4c6f5ac6f5ad6b5adb34edfb7edfb65ffde27,0x3bffb09f67ffd27cff25c9fbfc8727ce73b4e7fb5bf39ce7935b23c8f2fcbf26b5ad69da76fdbf6fdb28b5b13c4f139e2789e478ca2d69fe769ce7f9ceda9ced,0xf9cffb1c849cc87b58e42949f397f62fcb3293ff21ff6b7cff9cfe5ffca42109f390ff25c972149725c9721ce4ffedf9d4959fc8f2fc9f2bc9f]) (hintWords 1024 51 [0x15454c2b5484b545500e14f538421083812d4d5314b12c4b12c38528401004012c38525480e03812c2b51c38518380e145510380e03850d42100380e0400ac40,0x17e5f57c5ed7a5e5785dd765d5745cd725c5705bd6e5b56c5ad6a5a5684ed5d59d665956458d625856057d5e574385715b5683812d595603855d560ac4b0e155,0x1981004065c40659951004b12d3a5759464c40100240fc4d1344d5743812d926459063d8e4e8240fc4d1344d4ed8d6318b62989621876198561183609816017f,0x1b16c038135af6b9ad1016b0e1ac6ac2b5a8380e1580e1aa6a5a869c3812c4b698386943812c4b0e1a468c4b6884b685a012d9f6784b6759c66d9a101991004b,0x1c67142b6b5c40e1c3709c17002b0ad965b9466fdbe135bd1356d0e0386f1bb6e9b90e07d6e0380e0421f5b76556c6d8386d5b46cc2b0e04d0e04d6c84d0e038,0x380ac2b74c2b0ac2b0add20ac2b0ac2b7442b0ac2b0ac2b134380e1d01342b1344273c4d738401344d5bc42100381f5cd0e0387303872dca0e07d725c81f5c7,0x38791e3109e2784405c8380e1e077c38778387742b770381344d134380e04d109db1342b0e0401344d5c4421002476838765d875c24759d5091d40ac2b65d70,0x4d7ddf60e1de719f57d0405d4401f5f30e1f20adf112d740e0380e1f010838714380e1ef7b9ed7b0380e0387adea0e1985cc387a42b7a1e7798380e03879438,0x3882a094f0421097813608136070e04d81a050e0401344d5dc4081203808380e07d804380e1995d8380e02b0e2007fdfe0e04d7f5fc7ec38135fa135f97e038,0x1d471dae69da566d8e5ed5e541470e2268962488e220e2218821f87a1d8721b86a19862175e83885a15852130ac2484a110e21083c248393c0ad9a5e60d8320b,0x23f8fa3d89e0e81a017ddf38f23b76dd573dc86ddaf8ea398e2376718f5f57c57c388da35134241347d8d2338ca318c22f8ba2d8b22b8aa298a227815f67c1e3,0x2560903f0fe558a0241347d1347d134241347d1f44d5fc38952534f652109d6109c95f8389453d9424f938389364c92c3892a499224791a459124387e4290640,0x2629866092e2597e5e9765c96c380e0380e25594a3e8f62a8a60f82dea77dd77284267590605605655150a5a0fc380e259960380e0380e0380e0380e18095c24,0x20c9b84d1344d1344d135849b43f0e0380fe408b0380e0380e0380e0380e04b60c389b26b0e13e0e26a9a66899c388fe2b81df87ade0761cb6093e99a6599263,0x22e836087e9d9731bd6c99f64587619610e0249f67c090380921f9ec240927a9e6789de760e13f9a25c9d6740ae739ca71679859c03f0e26f4fc3f99e5b0fe2d,0x2450ada0624380e0380e27e0fc380e2830e1400e03f9122f0e2820e0380e0380e0380e04b0fc3f6204b0e26a9784d1344d1344d0e281a002b9fe7e9b6699765a,0x2310e04d0e04d134380e04d090380e02491c4b0902462c4b0e291a428fa3a8da302b0e0389fe7095a468c1a162a7da2c380e225a2a89a2287a1940a1438a1024,0x2a10e038a80380e29f0e29e0e038090388cc240907d1f541a769c0e0380e0380fe7da6c3f0e038a6a4b8ca12769cd6e299a6297a59a2630380e29592294a4e92,0x380e257926340e0380e0380e0380e03812d8d50438a8c380e2a2])) n49_cfg n49_l8 n49_len8 rfl (by decide +kernel)
def n49_x9 := toC16 n49_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len9 : 62 = n49_d9.length := by decide +kernel
def n49_d10 := [[FE,GO,HN,JP,KL,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l10 : LevelN true n49_T 10 n49_d10 :=
  levelStep_fast (nl := 62) (nx := n49_x9) (hintWords 512 56 [0xb8dc2df6eb6db2d76ab4da2cf66b2d92c762b0d82bf5eaed72b75aacd62af56aad52a752a8d429f4ea6d32974aa4d228f46a2d128742a0d027f3e9ecf2773a,0x2ef76badd2e772]) n49_cfg n49_l9 n49_len9 rfl (by decide +kernel)
def n49_x10 := toC16 n49_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len10 : 1 = n49_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 11 :=
  lowSearch n49_B n49_l10 (by decide +kernel)

def raw : Nat := 15948918636883198735
def wit : Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [15, 14]⟩, ⟨.not, [11]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n49_T) (V := 13) (p0 := 0) (p1 := 4) (p2 := 36) (p3 := 53)
    (by decide +kernel) (by decide +kernel) n49_B n49_L h hlt
end PEqualNP.Outside.V_meta_127881__k13
theorem PEqualNP.Outside.V_meta_127881__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948918636883198735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948918636883198735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127881__k13.upper, PEqualNP.Outside.V_meta_127881__k13.lower⟩
