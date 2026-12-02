import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127839__k13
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

def A : Nat := 0xcccccccc
def B : Nat := 0xff00ff00
def C : Nat := 0xffff0000
def D : Nat := 0xa000a000a000a
def E : Nat := 0xc000c000c000c
def F : Nat := 0x22002200220022
def G : Nat := 0x30003000300030
def H : Nat := 0x32003200320032
def I : Nat := 0x50005000500050
def J : Nat := 0x66006600660066
def K : Nat := 0x88008800880088
def L : Nat := 0x8c008c008c008c
def M : Nat := 0xaa00aa00aa00aa
def N : Nat := 0xae00ae00ae00ae
def O : Nat := 0xba00ba00ba00ba
def P : Nat := 0xc400c400c400c4
def Q : Nat := 0xcc00cc00cc00cc
def R : Nat := 0xce00ce00ce00ce
def S : Nat := 0xee00ee00ee00ee
def T : Nat := 0xf000f000f000f0
def U : Nat := 0xf400f400f400f4
def V : Nat := 0xfa00fa00fa00fa
def X : Nat := 0xfc00fc00fc00fc
def Y : Nat := 0x202020202020202
def Z : Nat := 0x20a020a020a020a
def AA : Nat := 0x222022202220222
def AB : Nat := 0x2aa02aa02aa02aa
def AC : Nat := 0x300030003000300
def AD : Nat := 0x303000003030000
def AE : Nat := 0x322032203220322
def AF : Nat := 0x3cc03cc03cc03cc
def AG : Nat := 0x404040404040404
def AH : Nat := 0x40c040c040c040c
def AI : Nat := 0x444044404440444
def AJ : Nat := 0x500050005000500
def AK : Nat := 0x808080808080808
def AL : Nat := 0x80c080c080c080c
def AM : Nat := 0x888088808880888
def AN : Nat := 0x8cc08cc08cc08cc
def AO : Nat := 0xa000a000a000a00
def AP : Nat := 0xa020a020a020a02
def AQ : Nat := 0xa0a0a0a0a0a0a0a
def AR : Nat := 0xa0e0a0e0a0e0a0e
def AS : Nat := 0xa8a0a8a0a8a0a8a
def AT : Nat := 0xaaa0aaa0aaa0aaa
def AU : Nat := 0xace0ace0ace0ace
def AV : Nat := 0xaee0aee0aee0aee
def AW : Nat := 0xb0a0b0a0b0a0b0a
def AX : Nat := 0xc000c000c000c00
def AY : Nat := 0xc040c040c040c04
def AZ : Nat := 0xc080c080c080c08
def BA : Nat := 0xc0c0c0c0c0c0c0c
def BB : Nat := 0xc880c880c880c88
def BC : Nat := 0xcae0cae0cae0cae
def BD : Nat := 0xccc0ccc0ccc0ccc
def BE : Nat := 0xe0a0e0a0e0a0e0a
def BF : Nat := 0xe0c0e0c0e0c0e0c
def BG : Nat := 0xe0e0e0e0e0e0e0e
def BH : Nat := 0xeee0eee0eee0eee
def BI : Nat := 0xf000f000f000f00
def BJ : Nat := 0xf020f020f020f02
def BK : Nat := 0xf0a0f0a0f0a0f0a
def BL : Nat := 0xf0c0f0c0f0c0f0c
def BM : Nat := 0xf0f00000f0f0000
def BN : Nat := 0xf5a0f5a0f5a0f5a
def BO : Nat := 0xfaa0faa0faa0faa
def BP : Nat := 0x1010101010101010
def BQ : Nat := 0x1030103010301030
def BR : Nat := 0x10ba10ba10ba10ba
def BS : Nat := 0x10fe10fe10fe10fe
def BT : Nat := 0x1100110011001100
def BU : Nat := 0x1110111011101110
def BV : Nat := 0x11aa11aa11aa11aa
def BW : Nat := 0x11ee11ee11ee11ee
def BX : Nat := 0x2020202020202020
def BY : Nat := 0x2220222022202220
def BZ : Nat := 0x2222222222222222
def CA : Nat := 0x222a222a222a222a
def CB : Nat := 0x22a222a222a222a2
def CC : Nat := 0x22aa22aa22aa22aa
def CD : Nat := 0x22f222f222f222f2
def CE : Nat := 0x2300230023002300
def CF : Nat := 0x2320232023202320
def CG : Nat := 0x2322232223222322
def CH : Nat := 0x23dc23dc23dc23dc
def CI : Nat := 0x2a222a222a222a22
def CJ : Nat := 0x2a2a2a2a2a2a2a2a
def CK : Nat := 0x2f222f222f222f22
def CL : Nat := 0x3010301030103010
def CM : Nat := 0x3030303030303030
def CN : Nat := 0x3032303230323032
def CO : Nat := 0x3070307030703070
def CP : Nat := 0x30ba30ba30ba30ba
def CQ : Nat := 0x30f030f030f030f0
def CR : Nat := 0x30fe30fe30fe30fe
def CS : Nat := 0x3100310031003100
def CT : Nat := 0x3200320032003200
def CU : Nat := 0x3222322232223222
def CV : Nat := 0x3230323032303230
def CW : Nat := 0x3232323232323232
def CX : Nat := 0x3272327232723272
def CY : Nat := 0x32fa32fa32fa32fa
def CZ : Nat := 0x3300330033003300
def DA : Nat := 0x3302330233023302
def DB : Nat := 0x3322332233223322
def DC : Nat := 0x3330333033303330
def DD : Nat := 0x3332333233323332
def DE : Nat := 0x3333000033330000
def DF : Nat := 0x3333333330303030
def DG : Nat := 0x3366336633663366
def DH : Nat := 0x33aa33aa33aa33aa
def DI : Nat := 0x3b0a3b0a3b0a3b0a
def DJ : Nat := 0x3c3c3c3c3c3c3c3c
def DK : Nat := 0x3f2a3f2a3f2a3f2a
def DL : Nat := 0x40cc40cc40cc40cc
def DM : Nat := 0x4444444444444444
def DN : Nat := 0x444c444c444c444c
def DO : Nat := 0x4454445444544454
def DP : Nat := 0x44c044c044c044c0
def DQ : Nat := 0x44c444c444c444c4
def DR : Nat := 0x44cc44cc44cc44cc
def DS : Nat := 0x44f444f444f444f4
def DT : Nat := 0x4500450045004500
def DU : Nat := 0x4c444c444c444c44
def DV : Nat := 0x4c4c4c4c4c4c4c4c
def DW : Nat := 0x4e4e4e4e4e4e4e4e
def DX : Nat := 0x4f444f444f444f44
def DY : Nat := 0x5050505050505050
def DZ : Nat := 0x50dc50dc50dc50dc
def EA : Nat := 0x50f050f050f050f0
def EB : Nat := 0x5400540054005400
def EC : Nat := 0x5444544454445444
def ED : Nat := 0x5454545454545454
def EE : Nat := 0x54fc54fc54fc54fc
def EF : Nat := 0x5500550055005500
def EG : Nat := 0x5544554455445544
def EH : Nat := 0x5550555055505550
def EI : Nat := 0x5554555455545554
def EJ : Nat := 0x55aa55aa55aa55aa
def EK : Nat := 0x55f055f055f055f0
def EL : Nat := 0x5700570057005700
def EM : Nat := 0x5d0c5d0c5d0c5d0c
def EN : Nat := 0x5f005f005f005f00
def EO : Nat := 0x5f4c5f4c5f4c5f4c
def EP : Nat := 0x6666666666666666
def EQ : Nat := 0x7070707070707070
def ER : Nat := 0x7076707670767076
def ES : Nat := 0x70f070f070f070f0
def ET : Nat := 0x7300730073007300
def EU : Nat := 0x7350735073507350
def EV : Nat := 0x7530753075307530
def EW : Nat := 0x7676767676767676
def EX : Nat := 0x7700770077007700
def EY : Nat := 0x7766776677667766
def EZ : Nat := 0x7770777077707770
def FA : Nat := 0x7788778877887788
def FB : Nat := 0x7878787878787878
def FC : Nat := 0x8080808080808080
def FD : Nat := 0x8088808880888088
def FE : Nat := 0x8800880088008800
def FF : Nat := 0x8808880888088808
def FG : Nat := 0x880c880c880c880c
def FH : Nat := 0x8880888088808880
def FI : Nat := 0x8888888888888888
def FJ : Nat := 0x8888aaaa8888aaaa
def FK : Nat := 0x888a888a888a888a
def FL : Nat := 0x88a888a888a888a8
def FM : Nat := 0x88cc88cc88cc88cc
def FN : Nat := 0x88f888f888f888f8
def FO : Nat := 0x8a0a8a0a8a0a8a0a
def FP : Nat := 0x8a8a8a8a8a8a8a8a
def FQ : Nat := 0x8c008c008c008c00
def FR : Nat := 0x8c8c8c8c8c8c8c8c
def FS : Nat := 0x8f008f008f008f00
def FT : Nat := 0x8f888f888f888f88
def FU : Nat := 0x9090909090909090
def FV : Nat := 0x9898989898989898
def FW : Nat := 0x9900990099009900
def FX : Nat := 0x9988998899889988
def FY : Nat := 0xa0a0a0a0a0a0a0a0
def FZ : Nat := 0xa0a8a0a8a0a8a0a8
def GA : Nat := 0xa0aaa0aaa0aaa0aa
def GB : Nat := 0xa0eca0eca0eca0ec
def GC : Nat := 0xa0f0a0f0a0f0a0f0
def GD : Nat := 0xa222a222a222a222
def GE : Nat := 0xa2a2a2a2a2a2a2a2
def GF : Nat := 0xa6a6a6a6a6a6a6a6
def GG : Nat := 0xa888a888a888a888
def GH : Nat := 0xa8a0a8a0a8a0a8a0
def GI : Nat := 0xa8a8a8a8a8a8a8a8
def GJ : Nat := 0xa8a8aaaaa8a8aaaa
def GK : Nat := 0xa8fca8fca8fca8fc
def GM : Nat := 0xaa00aa00aa00aa00
def GN : Nat := 0xaa0aaa0aaa0aaa0a
def GO : Nat := 0xaa22aa22aa22aa22
def GP : Nat := 0xaa88aa88aa88aa88
def GQ : Nat := 0xaaa0aaa0aaa0aaa0
def GR : Nat := 0xaaa2aaa2aaa2aaa2
def GS : Nat := 0xaaa8aaa8aaa8aaa8
def GT : Nat := 0xaaaaaaaaaaaaaaaa
def GU : Nat := 0xaaaeaaaeaaaeaaae
def GV : Nat := 0xaaeeaaeeaaeeaaee
def GW : Nat := 0xaafaaafaaafaaafa
def GX : Nat := 0xaafeaafeaafeaafe
def GY : Nat := 0xaaff0000aaff0000
def GZ : Nat := 0xab00ab00ab00ab00
def HA : Nat := 0xab54ab54ab54ab54
def HB : Nat := 0xae00ae00ae00ae00
def HC : Nat := 0xae0cae0cae0cae0c
def HD : Nat := 0xae22ae22ae22ae22
def HE : Nat := 0xaeaeaeaeaeaeaeae
def HF : Nat := 0xaeeeaeeeaeeeaeee
def HG : Nat := 0xaf00af00af00af00
def HH : Nat := 0xaf8caf8caf8caf8c
def HI : Nat := 0xafaaafaaafaaafaa
def HJ : Nat := 0xb0b0b0b0b0b0b0b0
def HK : Nat := 0xb300b300b300b300
def HL : Nat := 0xb3a0b3a0b3a0b3a0
def HM : Nat := 0xba00ba00ba00ba00
def HN : Nat := 0xba30ba30ba30ba30
def HO : Nat := 0xbabababababababa
def HP : Nat := 0xbb00bb00bb00bb00
def HQ : Nat := 0xbb88bb88bb88bb88
def HR : Nat := 0xbbaabbaabbaabbaa
def HS : Nat := 0xbbb0bbb0bbb0bbb0
def HT : Nat := 0xbbbabbbabbbabbba
def HU : Nat := 0xbcbcbcbcbcbcbcbc
def HV : Nat := 0xc044c044c044c044
def HW : Nat := 0xc080c080c080c080
def HX : Nat := 0xc0c0c0c0c0c0c0c0
def HY : Nat := 0xc0c4c0c4c0c4c0c4
def HZ : Nat := 0xc0c8c0c8c0c8c0c8
def IA : Nat := 0xc0ccc0ccc0ccc0cc
def IB : Nat := 0xc0eac0eac0eac0ea
def IC : Nat := 0xc0f0c0f0c0f0c0f0
def ID : Nat := 0xc400c400c400c400
def IE : Nat := 0xc444c444c444c444
def IF : Nat := 0xc4c0c4c0c4c0c4c0
def IG : Nat := 0xc4c4c4c4c4c4c4c4
def IH : Nat := 0xc8c0c8c0c8c0c8c0
def II : Nat := 0xc8c8c8c8c8c8c8c8
def IJ : Nat := 0xc8fac8fac8fac8fa
def IK : Nat := 0xcacacacacacacaca
def IL : Nat := 0xcc00cc00cc00cc00
def IM : Nat := 0xcc08cc08cc08cc08
def IN : Nat := 0xcc0ccc0ccc0ccc0c
def IO : Nat := 0xcc40cc40cc40cc40
def IP : Nat := 0xcc44cc44cc44cc44
def IQ : Nat := 0xcc88cc88cc88cc88
def IR : Nat := 0xccc0ccc0ccc0ccc0
def IS : Nat := 0xcccc0000cccc0000
def IT : Nat := 0xcccccccccccccccc
def IU : Nat := 0xcceecceecceeccee
def IV : Nat := 0xccfc0000ccfc0000
def IW : Nat := 0xccfcccfcccfcccfc
def IX : Nat := 0xccfeccfeccfeccfe
def IY : Nat := 0xccff0000ccff0000
def IZ : Nat := 0xcd00cd00cd00cd00
def JA : Nat := 0xcddd0000cddd0000
def JB : Nat := 0xce00ce00ce00ce00
def JC : Nat := 0xce0ace0ace0ace0a
def JD : Nat := 0xcececececececece
def JE : Nat := 0xcf00cf00cf00cf00
def JF : Nat := 0xcf0acf0acf0acf0a
def JG : Nat := 0xcf8acf8acf8acf8a
def JH : Nat := 0xcfcccfcccfcccfcc
def JI : Nat := 0xd0d0d0d0d0d0d0d0
def JJ : Nat := 0xd500d500d500d500
def JK : Nat := 0xd5c0d5c0d5c0d5c0
def JL : Nat := 0xdc00dc00dc00dc00
def JM : Nat := 0xdc50dc50dc50dc50
def JN : Nat := 0xdcdcdcdcdcdcdcdc
def JO : Nat := 0xdd00dd00dd00dd00
def JP : Nat := 0xddccddccddccddcc
def JQ : Nat := 0xddd0ddd0ddd0ddd0
def JR : Nat := 0xdddcdddcdddcdddc
def JS : Nat := 0xe0a0e0a0e0a0e0a0
def JT : Nat := 0xe0c0e0c0e0c0e0c0
def JU : Nat := 0xe0e0e0e0e0e0e0e0
def JV : Nat := 0xe0eee0eee0eee0ee
def JW : Nat := 0xeac0eac0eac0eac0
def JX : Nat := 0xeaeaeaeaeaeaeaea
def JY : Nat := 0xeafaeafaeafaeafa
def JZ : Nat := 0xeca0eca0eca0eca0
def KA : Nat := 0xecececececececec
def KB : Nat := 0xecfcecfcecfcecfc
def KC : Nat := 0xee00ee00ee00ee00
def KD : Nat := 0xee0eee0eee0eee0e
def KE : Nat := 0xee22ee22ee22ee22
def KF : Nat := 0xee88ee88ee88ee88
def KG : Nat := 0xeeaaeeaaeeaaeeaa
def KH : Nat := 0xeecceecceecceecc
def KI : Nat := 0xeee0eee0eee0eee0
def KJ : Nat := 0xeeeeeeeeeeeeeeee
def KK : Nat := 0xefaaefaaefaaefaa
def KL : Nat := 0xefccefccefccefcc
def KM : Nat := 0xefeeefeeefeeefee
def KN : Nat := 0xf000f000f000f000
def KO : Nat := 0xf010f010f010f010
def KP : Nat := 0xf030f030f030f030
def KQ : Nat := 0xf032f032f032f032
def KR : Nat := 0xf0a0f0a0f0a0f0a0
def KS : Nat := 0xf0c0f0c0f0c0f0c0
def KT : Nat := 0xf0f0f0f0f0f0f0f0
def KU : Nat := 0xf0f2f0f2f0f2f0f2
def KV : Nat := 0xf0faf0faf0faf0fa
def KW : Nat := 0xf0fcf0fcf0fcf0fc
def KX : Nat := 0xf0fef0fef0fef0fe
def KY : Nat := 0xf200f200f200f200
def KZ : Nat := 0xf222f222f222f222
def LA : Nat := 0xf2f2f2f2f2f2f2f2
def LB : Nat := 0xf2faf2faf2faf2fa
def LC : Nat := 0xf300f300f300f300
def LD : Nat := 0xf30cf30cf30cf30c
def LE : Nat := 0xf3a2f3a2f3a2f3a2
def LF : Nat := 0xf3c0f3c0f3c0f3c0
def LG : Nat := 0xf3f0f3f0f3f0f3f0
def LH : Nat := 0xf3f3f0f0f3f3f0f0
def LI : Nat := 0xf400f400f400f400
def LJ : Nat := 0xf444f444f444f444
def LK : Nat := 0xf4f4f4f4f4f4f4f4
def LL : Nat := 0xf4fcf4fcf4fcf4fc
def LM : Nat := 0xf500f500f500f500
def LN : Nat := 0xf50af50af50af50a
def LO : Nat := 0xf5a0f5a0f5a0f5a0
def LP : Nat := 0xf5c4f5c4f5c4f5c4
def LQ : Nat := 0xf5f0f5f0f5f0f5f0
def LR : Nat := 0xf5f4f5f4f5f4f5f4
def LS : Nat := 0xf6f6f6f6f6f6f6f6
def LT : Nat := 0xf700f700f700f700
def LU : Nat := 0xf888f888f888f888
def LV : Nat := 0xf8f0f8f0f8f0f8f0
def LW : Nat := 0xf8f8f8f8f8f8f8f8
def LX : Nat := 0xf8fcf8fcf8fcf8fc
def LY : Nat := 0xfa00fa00fa00fa00
def LZ : Nat := 0xfa0afa0afa0afa0a
def MA : Nat := 0xfa32fa32fa32fa32
def MB : Nat := 0xfa50fa50fa50fa50
def MC : Nat := 0xfaaafaaafaaafaaa
def MD : Nat := 0xfabafabafabafaba
def ME : Nat := 0xfac8fac8fac8fac8
def MF : Nat := 0xfaf0faf0faf0faf0
def MG : Nat := 0xfaf2faf2faf2faf2
def MH : Nat := 0xfaf8faf8faf8faf8
def MI : Nat := 0xfafafafafafafafa
def MJ : Nat := 0xfafefafefafefafe
def MK : Nat := 0xfc00fc00fc00fc00
def ML : Nat := 0xfc30fc30fc30fc30
def MM : Nat := 0xfc54fc54fc54fc54
def MN : Nat := 0xfc70fc70fc70fc70
def MO : Nat := 0xfca8fca8fca8fca8
def MP : Nat := 0xfcccfcccfcccfccc
def MQ : Nat := 0xfcdcfcdcfcdcfcdc
def MR : Nat := 0xfcf0fcf0fcf0fcf0
def MS : Nat := 0xfcf4fcf4fcf4fcf4
def MT : Nat := 0xfcf8fcf8fcf8fcf8
def MU : Nat := 0xfcfcf0f0fcfcf0f0
def MV : Nat := 0xfcfcfcfcfcfcfcfc
def MW : Nat := 0xfd00fd00fd00fd00
def MX : Nat := 0xfdccfdccfdccfdcc
def MY : Nat := 0xfdf0fdf0fdf0fdf0
def MZ : Nat := 0xfe10fe10fe10fe10
def NA : Nat := 0xfe32fe32fe32fe32
def NB : Nat := 0xfe98fe98fe98fe98
def NC : Nat := 0xfeaafeaafeaafeaa
def ND : Nat := 0xfeccfeccfeccfecc
def NE : Nat := 0xfeeefeeefeeefeee
def NF : Nat := 0xfef0fef0fef0fef0
def NG : Nat := 0xfefafefafefafefa
def NH : Nat := 0xfefcfefcfefcfefc
def NI : Nat := 0xfefefefefefefefe
def NJ : Nat := 0xff00ff00ff00ff00
def NK : Nat := 0xff08ff08ff08ff08
def NL : Nat := 0xff0aff0aff0aff0a
def NM : Nat := 0xff0cff0cff0cff0c
def NN : Nat := 0xff22ff22ff22ff22
def NO : Nat := 0xff2aff2aff2aff2a
def NP : Nat := 0xff30ff30ff30ff30
def NQ : Nat := 0xff32ff32ff32ff32
def NR : Nat := 0xff44ff44ff44ff44
def NS : Nat := 0xff50ff50ff50ff50
def NT : Nat := 0xff54ff54ff54ff54
def NU : Nat := 0xff66ff66ff66ff66
def NV : Nat := 0xff70ff70ff70ff70
def NW : Nat := 0xff88ff88ff88ff88
def NX : Nat := 0xff8cff8cff8cff8c
def NY : Nat := 0xffa0ffa0ffa0ffa0
def NZ : Nat := 0xffaaffaaffaaffaa
def OA : Nat := 0xffaeffaeffaeffae
def OB : Nat := 0xffbaffbaffbaffba
def OC : Nat := 0xffc8ffc8ffc8ffc8
def OD : Nat := 0xffccffccffccffcc
def OE : Nat := 0xffceffceffceffce
def OF : Nat := 0xffeeffeeffeeffee
def OG : Nat := 0xfff0fff0fff0fff0
def OH : Nat := 0xfff2fff2fff2fff2
def OI : Nat := 0xfffafffafffafffa
def OJ : Nat := 0xfffcfffcfffcfffc
def OK : Nat := 0xffff000033330000
def OL : Nat := 0xffff0000ffff0000
def OM : Nat := 0xffff3222ffff3222
def ON : Nat := 0xfffff0f0fffff0f0
def OO : Nat := 0xffffffff00000000
def OP : Nat := 0xffffffffcccccccc
def OQ : Nat := 0xfffffffff0f0f0f0
def n0_T : Nat := 0x606060606060606
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4]
def n0_QM : List Nat := [1,8,16,32,64,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 63 2 6 64 65 0xfff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[MI,MV],[AQ,BA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 2 = n0_d1.length := by decide +kernel
def n0_d2 := [[GT,KT,MV],[AQ,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 2) (nx := n0_x1) (hintWords 2 512 [2]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 2 = n0_d2.length := by decide +kernel
def n0_d3 := [[GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 2) (nx := n0_x2) (hintWords 4 256 [0xc6]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0x2c2c2c2c2c2c2c2c
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [4,8,32]
def n1_QM : List Nat := [1,2,16,64,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 31 3 5 32 0x421 0x7fff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d1 := [[IT,JU],[JN,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l1 : LevelN true n1_T 1 n1_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 0) rfl rfl (by decide +kernel)
def n1_x1 := toC16 n1_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len1 : 2 = n1_d1.length := by decide +kernel
def n1_d2 := [[IT,KJ,KT],[BZ,IT,KT],[FY,IT,KT],[DY,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 2) (nx := n1_x1) (hintWords 2 512 [2]) n1_cfg n1_l1 n1_len1 rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 4 = n1_d2.length := by decide +kernel
def n1_d3 := [[GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l3 : LevelN true n1_T 3 n1_d3 :=
  levelStep_fast (nl := 4) (nx := n1_x2) (hintWords 4 256 [0xe4]) n1_cfg n1_l2 n1_len2 rfl (by decide +kernel)
def n1_x3 := toC16 n1_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len3 : 1 = n1_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 4 :=
  lowSearch n1_B n1_l3 (by decide +kernel)
def n2_T : Nat := 0x2c002c002c002c
def n2_R : List Nat := [0,1,2,3]
def n2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_s0 : SliceProp true n2_R n2_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n2_B n0_B n0_L (by decide +kernel)
def n2_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by
  simp only [n2_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n2_s0
def n2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [4,8,32]
def n2_QM : List Nat := [1,2,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := [0,1,2,3,4]
def n2_d4 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l4 : LevelN true n2_T 4 n2_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n2_cfg (LevelN_nil true n2_T 3) rfl rfl (by decide +kernel)
def n2_x4 := toC16 n2_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len4 : 1 = n2_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 5 :=
  lowSearch n2_B n2_l4 (by decide +kernel)
def n3_T : Nat := 0x9898989898989898
def n3_R : List Nat := [0,1,2]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := []
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by simp [n3_Z]
def n3_C : List (Nat × List (Nat × Nat × Nat)) := []
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[],[0]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,16,0x80]
def n3_QM : List Nat := [1,2,4,32,64]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 0 0 31 3 5 32 0x421 0x7fff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := []
def n3_d1 := [[CW,GT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l1 : LevelN true n3_T 1 n3_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n3_cfg (LevelN_nil true n3_T 0) rfl rfl (by decide +kernel)
def n3_x1 := toC16 n3_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len1 : 1 = n3_d1.length := by decide +kernel
def n3_d2 := [[GT,IT,MI],[CM,GT,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l2 : LevelN true n3_T 2 n3_d2 :=
  levelStep_fast (nl := 1) (nx := n3_x1) (hintWords 2 512 [0]) n3_cfg n3_l1 n3_len1 rfl (by decide +kernel)
def n3_x2 := toC16 n3_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len2 : 2 = n3_d2.length := by decide +kernel
def n3_d3 := [[GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3 : LevelN true n3_T 3 n3_d3 :=
  levelStep_fast (nl := 2) (nx := n3_x2) (hintWords 4 256 [0x6c]) n3_cfg n3_l2 n3_len2 rfl (by decide +kernel)
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 1 = n3_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 4 :=
  lowSearch n3_B n3_l3 (by decide +kernel)
def n4_T : Nat := 0x8282828282828282
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,0x80]
def n4_QM : List Nat := [1,4,8,16,32,64]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 63 2 6 64 65 0xfff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := []
def n4_d1 := [[AQ,FI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1 : LevelN true n4_T 1 n4_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 1 = n4_d1.length := by decide +kernel
def n4_d2 := [[FI,GT,KT],[AQ,GT,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 1) (nx := n4_x1) (hintWords 2 512 [0]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 2 = n4_d2.length := by decide +kernel
def n4_d3 := [[GT,IT,KT]]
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
def n5_T : Nat := 0x8280828082808280
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n5_B n3_B n3_L (by decide +kernel)
def n5_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n5_s0
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[7,9,15],[0,1,2,3,4,5,6,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [0x80,0x200,0x8000]
def n5_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 5 5 8191 3 13 8192 0x4002001 0x7fffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [0,1,2,3,4]
def n5_d4 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440000]) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 1 = n5_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 :=
  lowSearch n5_B n5_l4 (by decide +kernel)
def n6_T : Nat := 0x9a9a9a9a9a9a9a9a
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := []
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by simp [n6_Z]
def n6_C : List (Nat × List (Nat × Nat × Nat)) := []
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,8,16,0x80]
def n6_QM : List Nat := [1,4,32,64]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 0 0 15 4 4 16 0x1111 0xffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := []
def n6_d1 := [[CM,GT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l1 : LevelN true n6_T 1 n6_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n6_cfg (LevelN_nil true n6_T 0) rfl rfl (by decide +kernel)
def n6_x1 := toC16 n6_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len1 : 1 = n6_d1.length := by decide +kernel
def n6_d2 := [[GT,HX,KT],[GT,IT,MV],[CM,GT,IT],[CM,GT,KT],[CM,GT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l2 : LevelN true n6_T 2 n6_d2 :=
  levelStep_fast (nl := 1) (nx := n6_x1) (hintWords 2 512 [0]) n6_cfg n6_l1 n6_len1 rfl (by decide +kernel)
def n6_x2 := toC16 n6_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len2 : 5 = n6_d2.length := by decide +kernel
def n6_d3 := [[GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3 : LevelN true n6_T 3 n6_d3 :=
  levelStep_fast (nl := 5) (nx := n6_x2) (hintWords 8 170 [0x4688]) n6_cfg n6_l2 n6_len2 rfl (by decide +kernel)
def n6_x3 := toC16 n6_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len3 : 1 = n6_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 :=
  lowSearch n6_B n6_l3 (by decide +kernel)
def n7_T : Nat := 0xacacacacacacacac
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [4,8,32,0x80]
def n7_QM : List Nat := [1,2,16,64]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := []
def n7_d2 := [[GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2 : LevelN true n7_T 2 n7_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 1 = n7_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 3 :=
  lowSearch n7_B n7_l2 (by decide +kernel)
def n8_T : Nat := 0x1e1e1e1e1e1e1e1e
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,16]
def n8_QM : List Nat := [1,32,64,0x80]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 15 4 4 16 0x1111 0xffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := []
def n8_d1 := [[KJ,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l1 : LevelN true n8_T 1 n8_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n8_cfg (LevelN_nil true n8_T 0) rfl rfl (by decide +kernel)
def n8_x1 := toC16 n8_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len1 : 1 = n8_d1.length := by decide +kernel
def n8_d2 := [[GT,KJ,KT],[KJ,KT],[BZ,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2 : LevelN true n8_T 2 n8_d2 :=
  levelStep_fast (nl := 1) (nx := n8_x1) (hintWords 2 512 [0]) n8_cfg n8_l1 n8_len1 rfl (by decide +kernel)
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 3 = n8_d2.length := by decide +kernel
def n8_d3 := [[GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3 : LevelN true n8_T 3 n8_d3 :=
  levelStep_fast (nl := 3) (nx := n8_x2) (hintWords 8 170 [0x5458]) n8_cfg n8_l2 n8_len2 rfl (by decide +kernel)
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)
def n9_T : Nat := 0xa9aca9aca9aca9ac
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n9_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s1 : SliceProp true n9_R n9_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n9_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s2 : SliceProp true n9_R n9_T (0xf0f,4,[1,0,3],false) :=
  mkSlice (w := 0) n9_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s3 : SliceProp true n9_R n9_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n9_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s4 : SliceProp true n9_R n9_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n9_B n8_B n8_L (by decide +kernel)
def n9_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[1,0,3],false),(0xff,3,[0,1,2],false),(0xff00,4,[1,2,0],true)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n9_s0
  · exact n9_s1
  · exact n9_s2
  · exact n9_s3
  · exact n9_s4
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(1,[]),(2,[]),(4,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[2,3,5,7,8,11,13,15],[0,1,4,6,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [4,8,32,0x80,0x100,0x800,0x2000,0x8000]
def n9_QM : List Nat := [1,2,16,64,0x200,0x400,0x1000,0x4000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := [0,2,1,4,3]
def n9_d5 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l5 : LevelN true n9_T 5 n9_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x19921291493481001000000]) n9_cfg (LevelN_nil true n9_T 4) rfl rfl (by decide +kernel)
def n9_x5 := toC16 n9_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len5 : 1 = n9_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 6 :=
  lowSearch n9_B n9_l5 (by decide +kernel)
def n10_T : Nat := 0x98aa98aa98aa98aa
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n10_B n3_B n3_L (by decide +kernel)
def n10_Z : List SliceD := [(0xff00,4,[0,1,2],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n10_s0
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[1,3,5,7,11,12,15],[0,2,4,6,8,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,8,32,0x80,0x800,0x1000,0x8000]
def n10_QM : List Nat := [1,4,16,64,0x100,0x200,0x400,0x2000,0x4000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := [0,1,2,3,4]
def n10_d4 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4 : LevelN true n10_T 4 n10_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_x4 := toC16 n10_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len4 : 1 = n10_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 :=
  lowSearch n10_B n10_l4 (by decide +kernel)
def n11_T : Nat := 0x1a1a1a1a1a1a1a1a
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,8,16]
def n11_QM : List Nat := [1,4,32,64,0x80]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 31 3 5 32 0x421 0x7fff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := []
def n11_d1 := [[GT,HJ],[JX,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l1 : LevelN true n11_T 1 n11_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n11_cfg (LevelN_nil true n11_T 0) rfl rfl (by decide +kernel)
def n11_x1 := toC16 n11_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len1 : 2 = n11_d1.length := by decide +kernel
def n11_d2 := [[GT,KJ,KT],[DM,GT,KT],[GT,HX,KT],[CM,GT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l2 : LevelN true n11_T 2 n11_d2 :=
  levelStep_fast (nl := 2) (nx := n11_x1) (hintWords 2 512 [2]) n11_cfg n11_l1 n11_len1 rfl (by decide +kernel)
def n11_x2 := toC16 n11_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len2 : 4 = n11_d2.length := by decide +kernel
def n11_d3 := [[GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3 : LevelN true n11_T 3 n11_d3 :=
  levelStep_fast (nl := 4) (nx := n11_x2) (hintWords 4 256 [0xe4]) n11_cfg n11_l2 n11_len2 rfl (by decide +kernel)
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 :=
  lowSearch n11_B n11_l3 (by decide +kernel)
def n12_T : Nat := 0xbcbcbcbcbcbcbcbc
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [4,8,16,32,0x80]
def n12_QM : List Nat := [1,2,64]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 7 5 3 8 0x1249 0x7fff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := []
def n12_d1 := [[DV,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1 : LevelN true n12_T 1 n12_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 1 = n12_d1.length := by decide +kernel
def n12_d2 := [[FI,IT,KT],[DM,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2 : LevelN true n12_T 2 n12_d2 :=
  levelStep_fast (nl := 1) (nx := n12_x1) (hintWords 2 512 [1]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 2 = n12_d2.length := by decide +kernel
def n12_d3 := [[GT,IT,KT]]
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
def n13_T : Nat := 0x3c603c603c603c6
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s0 : SliceProp true n13_R n13_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n13_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s1 : SliceProp true n13_R n13_T (0xaaaa,4,[3,1,2],true) :=
  mkSlice (w := 1) n13_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s2 : SliceProp true n13_R n13_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n13_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_s3 : SliceProp true n13_R n13_T (0xff,4,[1,2,0],false) :=
  mkSlice (w := 0) n13_B n6_B n6_L (by decide +kernel)
def n13_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[3,1,2],true),(0xf0f,4,[0,3,1],false),(0xff,4,[1,2,0],false)]
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n13_s0
  · exact n13_s1
  · exact n13_s2
  · exact n13_s3
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[],[1,2,6,7,8,9],[0,3,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,4,64,0x80,0x100,0x200]
def n13_QM : List Nat := [1,8,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := [0,1,3,2]
def n13_d5 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5 : LevelN true n13_T 5 n13_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x55ff5502001000]) n13_cfg (LevelN_nil true n13_T 4) rfl rfl (by decide +kernel)
def n13_x5 := toC16 n13_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len5 : 1 = n13_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 :=
  lowSearch n13_B n13_l5 (by decide +kernel)
def n14_T : Nat := 0x1818181818181818
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [8,16]
def n14_QM : List Nat := [1,2,4,32,64,0x80]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 63 2 6 64 65 0xfff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d2 := [[FI,KJ,KT],[GT,IT,LA],[GT,HJ,IT],[GT,KA,KT],[CJ,IT,KT],[GI,IT,KT],[CW,GT,KT],[AQ,DY,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 1) rfl rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 8 = n14_d2.length := by decide +kernel
def n14_d3 := [[FI,GT,IT,KT],[GT,IT,KJ,KT],[BZ,GT,IT,KT],[FY,GT,IT,KT],[GT,IT,KT,MI],[AQ,GT,IT,KT],[CM,GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 8) (nx := n14_x2) (hintWords 16 128 [0xf76dc3a100]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 7 = n14_d3.length := by decide +kernel
def n14_d4 := [[GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4 : LevelN true n14_T 4 n14_d4 :=
  levelStep_fast (nl := 7) (nx := n14_x3) (hintWords 16 128 [0x6cbad5439210]) n14_cfg n14_l3 n14_len3 rfl (by decide +kernel)
def n14_x4 := toC16 n14_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len4 : 1 = n14_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 5 :=
  lowSearch n14_B n14_l4 (by decide +kernel)
def n15_T : Nat := 0x1ac01ac01ac01ac
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n15_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n15_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0xf0f,4,[1,0,3],false) :=
  mkSlice (w := 0) n15_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s3 : SliceProp true n15_R n15_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n15_B n7_B n7_L (by decide +kernel)
def n15_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,5,[0,2,3],false),(0xf0f,4,[1,0,3],false),(0xff,3,[0,1,2],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
  · exact n15_s3
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(3,[]),(2,[]),(1,[]),(1,[(1,0,1)]),(2,[(3,1,2)]),(0,[(1,1,2)]),(1,[(1,0,2)]),(1,[(1,0,2),(3,1,3)]),(1,[(3,0,2)]),(2,[(1,0,1)]),(1,[(2,0,1)]),(0,[(1,0,2),(1,1,2)]),(0,[(1,1,2),(1,0,2)]),(1,[(3,1,2)]),(1,[(1,1,2)]),(1,[(1,1,2),(3,0,3)]),(0,[(2,1,2)])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[2,3,5,7,8],[0,1,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [4,8,32,0x80,0x100]
def n15_QM : List Nat := [1,2,16,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 19 19 2047 5 11 2048 0x100200400801 0x7fffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [3,2,1,4,6,0,13,7,16,8,5,15,10,14,9,11,12,17,18]
def n15_d2 := [[EH,MK,MV],[X,EH,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l2 : LevelN true n15_T 2 n15_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [13]) n15_cfg (LevelN_nil true n15_T 1) rfl rfl (by decide +kernel)
def n15_x2 := toC16 n15_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len2 : 2 = n15_d2.length := by decide +kernel
def n15_d3 := [[MI,MV,NJ,NZ],[ED,MI,MV,NJ],[GT,MV,NJ,OI],[V,GT,MV,NJ],[GT,LQ,MV,NJ],[GQ,MV,NJ,OG],[EH,GT,MV,NJ],[EH,MV,NJ,OG],[EH,MV,NJ],[GT,MK,MV,OG],[X,GT,MV,OG],[KT,MV,NC,NJ],[EI,KT,MV,NJ],[X,AC,GT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3 : LevelN true n15_T 3 n15_d3 :=
  levelStep_fast (nl := 2) (nx := n15_x2) (hintWords 32 102 [0xa4db49b4ce698c6]) n15_cfg n15_l2 n15_len2 rfl (by decide +kernel)
def n15_x3 := toC16 n15_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len3 : 14 = n15_d3.length := by decide +kernel
def n15_d4 := [[IT,KT,MI,NJ,NZ],[GT,MI,MV,NJ],[GT,IT,MI,NJ,OG],[GT,IT,KT,NJ,OI],[V,GT,IT,KT,NJ],[GT,KT,MV,NJ,NZ],[BK,GT,IT,KT,NJ],[GT,IT,KT,LQ,NJ],[EF,GT,KT,MV,NJ],[GT,KT,MV,NI,NJ],[ED,GT,KT,MV,NJ],[GT,MV,NJ,OG],[GT,KT,MK,MV,NJ],[GT,KT,MV,NJ,OJ],[X,GT,KT,MV,NJ],[AC,GT,KT,MV,NJ],[GQ,IT,KT,NJ,OG],[EH,GT,IT,KT,NJ],[EH,IT,KT,NJ,OG],[EH,IT,KT,NJ],[GT,HI,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l4 : LevelN true n15_T 4 n15_d4 :=
  levelStep_fast (nl := 14) (nx := n15_x3) (hintWords 64 85 [0x21866c644719a0591c760681081d1033df01c0c401e0c310475c6da65560d35410030b1835d71890d54d65460875951000135000c0093]) n15_cfg n15_l3 n15_len3 rfl (by decide +kernel)
def n15_x4 := toC16 n15_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len4 : 21 = n15_d4.length := by decide +kernel
def n15_d5 := [[GT,IT,KT,MI,NJ],[GT,IT,KT,NJ,NZ],[EF,GT,IT,KT,NJ],[GT,KT,MV,NJ],[GT,IT,KT,NJ,OG],[BI,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5 : LevelN true n15_T 5 n15_d5 :=
  levelStep_fast (nl := 21) (nx := n15_x4) (hintWords 64 85 [0x31030db01801d01c0030c050300a6c204208604208309a08408a0810810590d60c81081086020820420414c12025d60835410451051030d40c50530c10c1041,0x830820c34820820c21023c20429c20c30820830834044040c37834269640560630471c35628607c30c3783]) n15_cfg n15_l4 n15_len4 rfl (by decide +kernel)
def n15_x5 := toC16 n15_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len5 : 6 = n15_d5.length := by decide +kernel
def n15_d6 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l6 : LevelN true n15_T 6 n15_d6 :=
  levelStep_fast (nl := 6) (nx := n15_x5) (hintWords 32 102 [0x303b8c842106425883a86811866120481]) n15_cfg n15_l5 n15_len5 rfl (by decide +kernel)
def n15_x6 := toC16 n15_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len6 : 1 = n15_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 7 :=
  lowSearch n15_B n15_l6 (by decide +kernel)
def n16_T : Nat := 0xabfcabfcabfcabfc
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n16_B n8_B n8_L (by decide +kernel)
def n16_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[2,3,4,5,6,7,8,9,11,13,15],[0,1,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n16_QM : List Nat := [1,2,0x400,0x1000,0x4000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 4 4 31 11 5 32 0x4210842108421 0x7fffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0,1,2,3]
def n16_d4 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4 : LevelN true n16_T 4 n16_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x3805]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)
def n17_T : Nat := 0x2e2e2e2e2e2e2e2e
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,32]
def n17_QM : List Nat := [1,16,64,0x80]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 15 4 4 16 0x1111 0xffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := []
def n17_d2 := [[GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2 : LevelN true n17_T 2 n17_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n17_cfg (LevelN_nil true n17_T 1) rfl rfl (by decide +kernel)
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 1 = n17_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 3 :=
  lowSearch n17_B n17_l2 (by decide +kernel)
def n18_T : Nat := 0x35a035a035a035a
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n18_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s1 : SliceProp true n18_R n18_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n18_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s2 : SliceProp true n18_R n18_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n18_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s3 : SliceProp true n18_R n18_T (0xf0f,3,[0,3,1],false) :=
  mkSlice (w := 0) n18_B n17_B n17_L (by decide +kernel)
def n18_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n18_s0
  · exact n18_s1
  · exact n18_s2
  · exact n18_s3
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[(1,0,2)]),(2,[(2,0,2)]),(3,[]),(2,[]),(0,[]),(1,[(1,0,1)]),(2,[(1,0,2),(1,1,2)]),(1,[]),(2,[(1,1,2)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,8,16,64,0x100,0x200]
def n18_QM : List Nat := [1,4,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 9 9 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [3,4,5,2,0,7,6,1,8]
def n18_d3 := [[IT,KT,NZ,OG],[BI,IT,KT,NZ],[HI,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3 : LevelN true n18_T 3 n18_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x16e]) n18_cfg (LevelN_nil true n18_T 2) rfl rfl (by decide +kernel)
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 3 = n18_d3.length := by decide +kernel
def n18_d4 := [[IT,KT,NJ,NZ],[GT,IT,KT,NJ,OG],[BI,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4 : LevelN true n18_T 4 n18_d4 :=
  levelStep_fast (nl := 3) (nx := n18_x3) (hintWords 16 128 [0xa374b378941a9050055050]) n18_cfg n18_l3 n18_len3 rfl (by decide +kernel)
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 3 = n18_d4.length := by decide +kernel
def n18_d5 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5 : LevelN true n18_T 5 n18_d5 :=
  levelStep_fast (nl := 3) (nx := n18_x4) (hintWords 16 128 [0xb2a233337327333244494424423333]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_x5 := toC16 n18_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len5 : 1 = n18_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 :=
  lowSearch n18_B n18_l5 (by decide +kernel)
def n19_T : Nat := 0x782078207820782
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xaaaa,4,[3,1,2],true) :=
  mkSlice (w := 1) n19_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n19_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s2 : SliceProp true n19_R n19_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n19_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s3 : SliceProp true n19_R n19_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n19_B n4_B n4_L (by decide +kernel)
def n19_Z : List SliceD := [(0xaaaa,4,[3,1,2],true),(0xcccc,5,[0,2,3],false),(0xf0f,3,[3,0,1],false),(0xff,4,[0,1,2],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n19_s0
  · exact n19_s1
  · exact n19_s2
  · exact n19_s3
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(1,[(1,1,2)]),(1,[(3,1,2)]),(1,[(2,0,1)]),(1,[(0,0,1)]),(3,[(0,0,1)]),(0,[(0,0,1),(2,2,3)]),(3,[(2,0,2),(0,0,1)]),(1,[(0,0,2)]),(0,[(3,0,1)]),(3,[(0,0,1),(2,0,2)]),(0,[(3,0,2)]),(3,[]),(3,[(0,0,2)]),(0,[(0,0,2)]),(3,[(2,0,2)]),(1,[(2,0,1),(1,2,3)]),(1,[(2,0,2)]),(1,[(1,1,2),(0,0,3)]),(1,[(2,1,2)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[1,7,8,9,10],[0,2,3,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,0x80,0x100,0x200,0x400]
def n19_QM : List Nat := [1,4,8,16,32,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 22 22 2047 5 11 2048 0x100200400801 0x7fffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0,1,2,14,13,7,3,17,5,9,19,12,6,21,8,10,11,16,18,20,15,4]
def n19_d2 := [[FI,LW,NL],[EQ,FI,NL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l2 : LevelN true n19_T 2 n19_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [8]) n19_cfg (LevelN_nil true n19_T 1) rfl rfl (by decide +kernel)
def n19_x2 := toC16 n19_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len2 : 2 = n19_d2.length := by decide +kernel
def n19_d3 := [[FC,GT,LW,NJ],[AQ,FI,LW,NJ],[FI,GT,KT,NK],[FI,GT,KT,NV],[AQ,EQ,FI,NJ],[M,FI,KT,NW],[AQ,FI,KT,NL],[FI,KT,NJ,NL],[FI,KT,NL],[D,FI,KT,NJ],[AQ,FI,KT,LM],[FI,KT,KV,NJ],[M,FI,KT,OG],[FI,GN,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3 : LevelN true n19_T 3 n19_d3 :=
  levelStep_fast (nl := 2) (nx := n19_x2) (hintWords 32 102 [0x6b5ad65ec0626f6]) n19_cfg n19_l2 n19_len2 rfl (by decide +kernel)
def n19_x3 := toC16 n19_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len3 : 14 = n19_d3.length := by decide +kernel
def n19_d4 := [[FC,FI,GT,KT,NJ],[FI,GT,KT,LW,NJ],[AK,FI,GT,KT,NJ],[EQ,FI,GT,KT,NJ],[FI,GT,KT,NJ,NW],[K,FI,GT,KT,NJ],[AQ,FI,KT,NJ],[M,FI,KT,NJ],[FI,GT,KT,NJ,OG],[T,FI,GT,KT,NJ],[GT,IT,KT,NJ,NY],[AQ,GT,IT,KT,NL],[GT,IT,KT,NJ,NL],[GT,IT,KT,NL],[D,GT,IT,KT,NJ],[AQ,GT,IT,KT,LM],[M,AQ,IT,KT,NJ],[GT,IT,KT,KV,NJ],[M,GT,IT,KT,OG],[GQ,GT,IT,KT,NJ],[GN,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4 : LevelN true n19_T 4 n19_d4 :=
  levelStep_fast (nl := 14) (nx := n19_x3) (hintWords 64 85 [0x2335488185106035f34d44d35e48d01175c40136301f0221e21db0007e108224969781f79d70000208b28201b6876420076060805d6585]) n19_cfg n19_l3 n19_len3 rfl (by decide +kernel)
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 21 = n19_d4.length := by decide +kernel
def n19_d5 := [[FI,GT,KT,NJ],[FY,GT,IT,KT,NJ],[AQ,GT,IT,KT,NJ],[M,GT,IT,KT,NJ],[GT,IT,KT,NJ,OG],[T,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l5 : LevelN true n19_T 5 n19_d5 :=
  levelStep_fast (nl := 21) (nx := n19_x4) (hintWords 64 85 [0x249c14c209300e45198004000100070500e3a59238a138000508214104f04104100000e0600410460420400477de1c07400000007000000076da1d9617580080,0x38104134d55f0c1041541081a810010413843813810830830c3024029a0e0de3a800000e980000753000001]) n19_cfg n19_l4 n19_len4 rfl (by decide +kernel)
def n19_x5 := toC16 n19_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len5 : 6 = n19_d5.length := by decide +kernel
def n19_d6 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l6 : LevelN true n19_T 6 n19_d6 :=
  levelStep_fast (nl := 6) (nx := n19_x5) (hintWords 32 102 [0x1dbd384210842108190381805c02102c2]) n19_cfg n19_l5 n19_len5 rfl (by decide +kernel)
def n19_x6 := toC16 n19_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len6 : 1 = n19_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 7 :=
  lowSearch n19_B n19_l6 (by decide +kernel)
def n20_T : Nat := 0xa9cca9cca9cca9cc
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n20_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s1 : SliceProp true n20_R n20_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n20_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s2 : SliceProp true n20_R n20_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n20_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s3 : SliceProp true n20_R n20_T (0xff00,4,[1,2,0],true) :=
  mkSlice (w := 8) n20_B n8_B n8_L (by decide +kernel)
def n20_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[1,2,0],true)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n20_s0
  · exact n20_s1
  · exact n20_s2
  · exact n20_s3
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[2,3,6,7,8,11,13,15],[0,1,4,5,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [4,8,64,0x80,0x100,0x800,0x2000,0x8000]
def n20_QM : List Nat := [1,2,16,32,0x200,0x400,0x1000,0x4000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [0,2,1,3]
def n20_d5 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l5 : LevelN true n20_T 5 n20_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x99aaaf778001400]) n20_cfg (LevelN_nil true n20_T 4) rfl rfl (by decide +kernel)
def n20_x5 := toC16 n20_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len5 : 1 = n20_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 6 :=
  lowSearch n20_B n20_l5 (by decide +kernel)
def n21_T : Nat := 0x2cc02cc02cc02cc
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n21_B n11_B n11_L (by decide +kernel)
def n21_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n21_s0
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,64,0x80,0x200]
def n21_QM : List Nat := [1,2,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n21_C16 := toC16 n21_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n21_PM n21_QM n21_C16 [] := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_h : List Nat := [0,1,2,3,4]
def n21_d4 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4 : LevelN true n21_T 4 n21_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n21_cfg (LevelN_nil true n21_T 3) rfl rfl (by decide +kernel)
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 1 = n21_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 5 :=
  lowSearch n21_B n21_l4 (by decide +kernel)
def n22_T : Nat := 0x3a803a803a803a8
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n22_B n8_B n8_L (by decide +kernel)
def n22_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,32,0x80,0x100,0x200]
def n22_QM : List Nat := [1,2,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 4 4 2047 5 11 2048 0x100200400801 0x7fffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,1,2,3]
def n22_d4 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x3805]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)
def n23_T : Nat := 0xac80ac80ac80ac8
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xaaaa,3,[1,3,2],false) :=
  mkSlice (w := 1) n23_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s1 : SliceProp true n23_R n23_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n23_B n17_B n17_L (by decide +kernel)
def n23_Z : List SliceD := [(0xaaaa,3,[1,3,2],false),(0xcccc,3,[0,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n23_s0
  · exact n23_s1
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[],[0,2]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,64,0x80,0x200,0x800]
def n23_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 2 2 2047 5 11 2048 0x100200400801 0x7fffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0,1]
def n23_d3 := [[Q,GT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3 : LevelN true n23_T 3 n23_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 1 = n23_d3.length := by decide +kernel
def n23_d4 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4 : LevelN true n23_T 4 n23_d4 :=
  levelStep_fast (nl := 1) (nx := n23_x3) (hintWords 4 256 [0x9c]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)
def n24_T : Nat := 0xef00ef00ef00ef0
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n24_B n1_B n1_L (by decide +kernel)
def n24_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[4,5,6,7,9,10,11],[0,1,2,3,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [16,32,64,0x80,0x200,0x400,0x800]
def n24_QM : List Nat := [1,2,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,1,2,3,4]
def n24_d4 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 :=
  lowSearch n24_B n24_l4 (by decide +kernel)
def n25_T : Nat := 0x1898189818981898
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xf0f0,4,[3,0,1],true) :=
  mkSlice (w := 4) n25_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s1 : SliceProp true n25_R n25_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n25_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s2 : SliceProp true n25_R n25_T (0xff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n25_B n14_B n14_L (by decide +kernel)
def n25_Z : List SliceD := [(0xf0f0,4,[3,0,1],true),(0xff,4,[0,1,2],false),(0xff00,5,[0,1,2],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n25_s0
  · exact n25_s1
  · exact n25_s2
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[(0,0,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(0,[]),(2,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[3,4,7,11,12],[0,1,2,5,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [8,16,0x80,0x800,0x1000]
def n25_QM : List Nat := [1,2,4,32,64,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 7 7 2047 5 11 2048 0x100200400801 0x7fffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [0,5,6,1,2,3,4]
def n25_d5 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5 : LevelN true n25_T 5 n25_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x500018002db46000b6d8d1]) n25_cfg (LevelN_nil true n25_T 4) rfl rfl (by decide +kernel)
def n25_x5 := toC16 n25_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len5 : 1 = n25_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 6 :=
  lowSearch n25_B n25_l5 (by decide +kernel)
def n26_T : Nat := 0x88fa88fa88fa88fa
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n26_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := []
def n26_d3 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l3 : LevelN true n26_T 3 n26_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n26_cfg (LevelN_nil true n26_T 2) rfl rfl (by decide +kernel)
def n26_x3 := toC16 n26_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_len3 : 1 = n26_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 4 :=
  lowSearch n26_B n26_l3 (by decide +kernel)
def n27_T : Nat := 0xa9a8a9a8a9a8a9a8
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n27_B n3_B n3_L (by decide +kernel)
def n27_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(1,1,2)]),(0,[(3,1,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[3,5,7,8,11,13,15],[0,1,2,4,6,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [8,32,0x80,0x100,0x800,0x2000,0x8000]
def n27_QM : List Nat := [1,2,4,16,64,0x200,0x400,0x1000,0x4000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0,1,2,3,4]
def n27_d4 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4 : LevelN true n27_T 4 n27_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)
def n28_T : Nat := 0x3c203c203c203c2
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0x5555,5,[1,2,3],false) :=
  mkSlice (w := 0) n28_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s1 : SliceProp true n28_R n28_T (0xaaaa,4,[3,1,2],true) :=
  mkSlice (w := 1) n28_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s2 : SliceProp true n28_R n28_T (0xff,4,[1,2,0],false) :=
  mkSlice (w := 0) n28_B n3_B n3_L (by decide +kernel)
def n28_Z : List SliceD := [(0x5555,5,[1,2,3],false),(0xaaaa,4,[3,1,2],true),(0xff,4,[1,2,0],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n28_s0
  · exact n28_s1
  · exact n28_s2
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[1,6,7,8,9],[0,2,3,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [2,64,0x80,0x100,0x200]
def n28_QM : List Nat := [1,4,8,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 7 7 2047 5 11 2048 0x100200400801 0x7fffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,1,2,3,4,5,6]
def n28_d5 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5 : LevelN true n28_T 5 n28_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x358c000028924a249]) n28_cfg (LevelN_nil true n28_T 4) rfl rfl (by decide +kernel)
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 1 = n28_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 :=
  lowSearch n28_B n28_l5 (by decide +kernel)
def n29_T : Nat := 0x1a801a801a801a8
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_s0 : SliceProp true n29_R n29_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n29_B n14_B n14_L (by decide +kernel)
def n29_Z : List SliceD := [(0x3333,5,[0,2,3],false)]
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n29_s0
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,32,0x80,0x100]
def n29_QM : List Nat := [1,2,4,16,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 13 13 4095 4 12 4096 0x1001001001 0xffffffffffff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12]
def n29_d5 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l5 : LevelN true n29_T 5 n29_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xcba90000000000000876543210000]) n29_cfg (LevelN_nil true n29_T 4) rfl rfl (by decide +kernel)
def n29_x5 := toC16 n29_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len5 : 1 = n29_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 6 :=
  lowSearch n29_B n29_l5 (by decide +kernel)
def n30_T : Nat := 0x7f0820007f082
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0x11111111,5,[2,3,4],false) :=
  mkSlice (w := 0) n30_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s1 : SliceProp true n30_R n30_T (0xaaaaaaaa,5,[4,1,3,2],true) :=
  mkSlice (w := 1) n30_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s2 : SliceProp true n30_R n30_T (0xcccccccc,6,[2,0,3,4],false) :=
  mkSlice (w := 2) n30_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s3 : SliceProp true n30_R n30_T (0xff00ff,7,[0,1,2,4],false) :=
  mkSlice (w := 0) n30_B n19_B n19_L (by decide +kernel)
def n30_Z : List SliceD := [(0x11111111,5,[2,3,4],false),(0xaaaaaaaa,5,[4,1,3,2],true),(0xcccccccc,6,[2,0,3,4],false),(0xff00ff,7,[0,1,2,4],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n30_s0
  · exact n30_s1
  · exact n30_s2
  · exact n30_s3
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(3,[]),(2,[]),(3,[(0,2,3)]),(3,[(1,2,3)]),(3,[(2,2,3)]),(3,[(3,2,3)])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[1,7,12,13,14,15,16,17,18],[0,2,3,4,5,6,8,9,10,11,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [2,0x80,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000]
def n30_QM : List Nat := [1,4,8,16,32,64,0x100,0x200,0x400,0x800,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 8 8 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [1,2,0,3,4,5,6,7]
def n30_d7 := [[GT,IT,KT,NJ,OL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l7 : LevelN true n30_T 7 n30_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x124beb124892492c924904104a041041209]) n30_cfg (LevelN_nil true n30_T 6) rfl rfl (by decide +kernel)
def n30_x7 := toC16 n30_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len7 : 1 = n30_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 8 :=
  lowSearch n30_B n30_l7 (by decide +kernel)
def n31_T : Nat := 0x18aa18aa18aa18aa
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n31_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s1 : SliceProp true n31_R n31_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n31_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s2 : SliceProp true n31_R n31_T (0xff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n31_B n14_B n14_L (by decide +kernel)
def n31_Z : List SliceD := [(0x3333,4,[2,0,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,5,[0,1,2],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n31_s0
  · exact n31_s1
  · exact n31_s2
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[(0,0,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(2,[]),(0,[]),(1,[(1,0,1)]),(2,[(2,0,1),(2,2,3)]),(1,[(3,0,1)]),(2,[(0,0,2),(1,1,3)]),(0,[(2,0,1)]),(2,[(0,0,2)]),(2,[(3,0,1),(2,2,3)]),(2,[(3,0,2)]),(1,[(3,0,1),(2,2,3)]),(2,[(3,1,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[1,3,5,7,11,12],[0,2,4,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,32,0x80,0x800,0x1000]
def n31_QM : List Nat := [1,4,16,64,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 17 17 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0,5,6,7,8,3,2,12,14,16,11,10,9,13,15,4,1]
def n31_d3 := [[BZ,GT,IT,KY],[FY,GT,HK,KT],[GT,HM,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3 : LevelN true n31_T 3 n31_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xfb7]) n31_cfg (LevelN_nil true n31_T 2) rfl rfl (by decide +kernel)
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 3 = n31_d3.length := by decide +kernel
def n31_d4 := [[BZ,GT,KJ,KT,NJ],[GT,IT,JU,KT,NJ],[BP,GT,IT,KT,NJ],[BX,GT,IT,KT,NJ],[BZ,GT,IT,LA,NJ],[BZ,GT,IT,JI,NJ],[GT,IT,JI,KT,NJ],[GT,IT,JI,NJ],[BZ,CM,GT,KT,NJ],[FY,GT,KA,KT,NJ],[GT,IT,KA,KT,NJ],[GT,KA,KT,NJ],[DV,FY,GT,KT,NJ],[DY,FY,GT,IT,NJ],[CM,FY,GT,IT,NJ],[GT,IT,JN,KT,NJ],[GT,HO,IT,KT,NJ],[FP,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4 : LevelN true n31_T 4 n31_d4 :=
  levelStep_fast (nl := 3) (nx := n31_x3) (hintWords 32 102 [0x1259b408335605c8e752949001084201141d0739ce0]) n31_cfg n31_l3 n31_len3 rfl (by decide +kernel)
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 18 = n31_d4.length := by decide +kernel
def n31_d5 := [[GT,IT,KJ,KT,NJ],[BZ,GT,IT,KT,NJ],[FY,GT,IT,KT,NJ],[DY,GT,IT,KT,NJ],[CM,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l5 : LevelN true n31_T 5 n31_d5 :=
  levelStep_fast (nl := 18) (nx := n31_x4) (hintWords 64 85 [0x514e01e19380600000c30c7c078000030514c01e18675471b6860000c30c36461864460c51436175800005540910460820851424c00120821c7443184191186,0x104100000001807d91901454001800224e150038e3802c000078e]) n31_cfg n31_l4 n31_len4 rfl (by decide +kernel)
def n31_x5 := toC16 n31_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len5 : 5 = n31_d5.length := by decide +kernel
def n31_d6 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l6 : LevelN true n31_T 6 n31_d6 :=
  levelStep_fast (nl := 5) (nx := n31_x5) (hintWords 32 102 [0x280a0294a5294a5a8006294a5a001334a26]) n31_cfg n31_l5 n31_len5 rfl (by decide +kernel)
def n31_x6 := toC16 n31_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len6 : 1 = n31_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 7 :=
  lowSearch n31_B n31_l6 (by decide +kernel)
def n32_T : Nat := 0x19aa19aa19aa19aa
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,11,15),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n32_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n32_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n32_B n12_B n12_L (by decide +kernel)
def n32_Z : List SliceD := [(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[2,0,1],true)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(2,[]),(1,[(3,0,1),(2,2,3)]),(1,[(3,0,1)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[1,3,5,7,8,11,12],[0,2,4,6,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,8,32,0x80,0x100,0x800,0x1000]
def n32_QM : List Nat := [1,4,16,64,0x200,0x400,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 6 6 511 7 9 512 0x40201008040201 0x7fffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [0,3,1,4,2,5]
def n32_d3 := [[GT,HP,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3 : LevelN true n32_T 3 n32_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [4]) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 1 = n32_d3.length := by decide +kernel
def n32_d4 := [[FI,GT,IT,KT,NJ],[GT,IT,KJ,KT,NJ],[BZ,GT,IT,KT,NJ],[DM,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4 : LevelN true n32_T 4 n32_d4 :=
  levelStep_fast (nl := 1) (nx := n32_x3) (hintWords 8 170 [0xb99040281]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 4 = n32_d4.length := by decide +kernel
def n32_d5 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5 : LevelN true n32_T 5 n32_d5 :=
  levelStep_fast (nl := 4) (nx := n32_x4) (hintWords 16 128 [0x3033333300001033330000109876]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 1 = n32_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 6 :=
  lowSearch n32_B n32_l5 (by decide +kernel)
def n33_T : Nat := 0x3c2cccc03c2cccc
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,17,21),(3,16,24),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x55555555,7,[1,2,3,4],false) :=
  mkSlice (w := 0) n33_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n33_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s2 : SliceProp true n33_R n33_T (0xf0f0f0f,5,[0,3,1,4],false) :=
  mkSlice (w := 0) n33_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s3 : SliceProp true n33_R n33_T (0xff00ff,5,[1,2,0,4],false) :=
  mkSlice (w := 0) n33_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s4 : SliceProp true n33_R n33_T (0x55005500,4,[1,2,4],false) :=
  mkSlice (w := 8) n33_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s5 : SliceProp true n33_R n33_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n33_B n28_B n28_L (by decide +kernel)
def n33_Z : List SliceD := [(0x55555555,7,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f,5,[0,3,1,4],false),(0xff00ff,5,[1,2,0,4],false),(0x55005500,4,[1,2,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n33_s0
  · exact n33_s1
  · exact n33_s2
  · exact n33_s3
  · exact n33_s4
  · exact n33_s5
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(4,[]),(2,[]),(5,[]),(1,[]),(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[2,3,6,7,10,11,14,15,17,22,23,24,25],[0,1,4,5,8,9,12,13,16,18,19,20,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x4000,0x8000,0x20000,0x400000,0x800000,0x1000000,0x2000000]
def n33_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x2000,0x10000,0x40000,0x80000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 8 8 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [1,3,0,4,2,5,6,7]
def n33_d7 := [[GT,IT,KT,NJ,OL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l7 : LevelN true n33_T 7 n33_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x64161b4da0486db0485f26cb64530854c865321]) n33_cfg (LevelN_nil true n33_T 6) rfl rfl (by decide +kernel)
def n33_x7 := toC16 n33_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len7 : 1 = n33_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 8 :=
  lowSearch n33_B n33_l7 (by decide +kernel)
def n34_T : Nat := 0xbebebebebebebebe
def n34_R : List Nat := [0,1,2]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,16,32,0x80]
def n34_QM : List Nat := [1,64]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 3 6 2 4 0x555 0xfff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := []
def n34_d1 := [[DM,MI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l1 : LevelN true n34_T 1 n34_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n34_cfg (LevelN_nil true n34_T 0) rfl rfl (by decide +kernel)
def n34_x1 := toC16 n34_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len1 : 1 = n34_d1.length := by decide +kernel
def n34_d2 := [[GT,IT,MI],[DM,GT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l2 : LevelN true n34_T 2 n34_d2 :=
  levelStep_fast (nl := 1) (nx := n34_x1) (hintWords 2 512 [0]) n34_cfg n34_l1 n34_len1 rfl (by decide +kernel)
def n34_x2 := toC16 n34_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len2 : 2 = n34_d2.length := by decide +kernel
def n34_d3 := [[GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3 : LevelN true n34_T 3 n34_d3 :=
  levelStep_fast (nl := 2) (nx := n34_x2) (hintWords 4 256 [0xc6]) n34_cfg n34_l2 n34_len2 rfl (by decide +kernel)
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
def n35_d3 := [[GT,IT,KT,NJ]]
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
def n36_T : Nat := 0x358035803580358
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n36_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s1 : SliceProp true n36_R n36_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n36_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s2 : SliceProp true n36_R n36_T (0x3333,4,[3,0,2],false) :=
  mkSlice (w := 0) n36_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s3 : SliceProp true n36_R n36_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n36_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s4 : SliceProp true n36_R n36_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n36_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s5 : SliceProp true n36_R n36_T (0xff,4,[1,2,0],false) :=
  mkSlice (w := 0) n36_B n1_B n1_L (by decide +kernel)
def n36_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,3,2],false),(0x3333,4,[3,0,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false),(0xff,4,[1,2,0],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n36_s0
  · exact n36_s1
  · exact n36_s2
  · exact n36_s3
  · exact n36_s4
  · exact n36_s5
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(0,[]),(3,[]),(2,[]),(4,[]),(0,[(1,0,1)]),(3,[(1,0,2)]),(4,[(1,0,1)]),(5,[(1,0,1)]),(3,[(1,1,2),(1,0,2)]),(1,[(1,1,2),(1,0,2)]),(4,[(1,0,1),(0,2,3)]),(5,[(1,0,1),(0,2,3)]),(3,[(2,0,2)]),(0,[(3,0,1)]),(4,[(2,0,1)]),(3,[(1,1,2)]),(1,[(1,0,2),(1,1,2)]),(3,[(2,1,2)]),(2,[(3,0,1)]),(5,[]),(1,[(1,1,2)])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[],[0,2]],[3,4,6,8,9],[0,1,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [8,16,64,0x100,0x200]
def n36_QM : List Nat := [1,2,4,32,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 24 24 2047 5 11 2048 0x100200400801 0x7fffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := [4,6,3,1,15,0,18,5,22,21,10,7,12,13,2,9,16,17,8,19,23,11,14,20]
def n36_d2 := [[MO,OG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l2 : LevelN true n36_T 2 n36_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n36_cfg (LevelN_nil true n36_T 1) rfl rfl (by decide +kernel)
def n36_x2 := toC16 n36_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len2 : 1 = n36_d2.length := by decide +kernel
def n36_d3 := [[MV,NZ,OG],[KT,MO,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3 : LevelN true n36_T 3 n36_d3 :=
  levelStep_fast (nl := 1) (nx := n36_x2) (hintWords 32 102 [0x1adc39ac6618b]) n36_cfg n36_l2 n36_len2 rfl (by decide +kernel)
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 2 = n36_d3.length := by decide +kernel
def n36_d4 := [[KT,MV,NJ,NZ],[M,KT,MV,NJ],[GT,MV,NJ,OG],[M,BA,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l4 : LevelN true n36_T 4 n36_d4 :=
  levelStep_fast (nl := 2) (nx := n36_x3) (hintWords 32 102 [0x56af7885081a9294a535615394a2a7c0217bc2f087214253852502]) n36_cfg n36_l3 n36_len3 rfl (by decide +kernel)
def n36_x4 := toC16 n36_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len4 : 4 = n36_d4.length := by decide +kernel
def n36_d5 := [[GT,KT,MV,NJ],[M,IT,KT,NJ],[GT,IT,KT,NJ,OG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l5 : LevelN true n36_T 5 n36_d5 :=
  levelStep_fast (nl := 4) (nx := n36_x4) (hintWords 32 102 [0x31ac6b18c62148591b46900601dedeb5ed1b45f57d5fbae5f50000318c637bc642108631b46310a40e4f809c812048409c27]) n36_cfg n36_l4 n36_len4 rfl (by decide +kernel)
def n36_x5 := toC16 n36_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len5 : 3 = n36_d5.length := by decide +kernel
def n36_d6 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6 : LevelN true n36_T 6 n36_d6 :=
  levelStep_fast (nl := 3) (nx := n36_x5) (hintWords 32 102 [0xb1b4621485270b8214191ec0300c0301003]) n36_cfg n36_l5 n36_len5 rfl (by decide +kernel)
def n36_x6 := toC16 n36_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len6 : 1 = n36_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 7 :=
  lowSearch n36_B n36_l6 (by decide +kernel)
def n37_T : Nat := 0x682068206820682
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xaaaa,4,[3,1,2],true) :=
  mkSlice (w := 1) n37_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s1 : SliceProp true n37_R n37_T (0xcccc,5,[0,2,3],false) :=
  mkSlice (w := 2) n37_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s2 : SliceProp true n37_R n37_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n37_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s3 : SliceProp true n37_R n37_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n37_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s4 : SliceProp true n37_R n37_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n37_B n0_B n0_L (by decide +kernel)
def n37_Z : List SliceD := [(0xaaaa,4,[3,1,2],true),(0xcccc,5,[0,2,3],false),(0xf0f,4,[3,0,1],false),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n37_s0
  · exact n37_s1
  · exact n37_s2
  · exact n37_s3
  · exact n37_s4
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(0,[]),(1,[]),(2,[]),(1,[(2,0,1)]),(3,[]),(0,[(0,0,2)]),(4,[(2,0,2)]),(3,[(2,0,2)]),(1,[(1,0,1),(0,0,1)]),(1,[(3,0,1)]),(0,[(0,0,1)]),(1,[(1,0,1)]),(1,[(0,0,2),(1,1,3)]),(1,[(0,0,1)]),(3,[(0,0,1)]),(2,[(1,0,1),(0,2,3)]),(1,[(0,0,1),(1,0,1)]),(1,[(2,0,1),(2,2,3)]),(0,[(0,0,1),(2,2,3)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(1,[(0,0,2)]),(0,[(3,0,1)]),(4,[(1,0,2)]),(4,[(1,0,2),(1,1,2)]),(3,[(0,0,1),(2,0,2)]),(2,[(1,0,1)]),(0,[(3,0,2)]),(1,[(2,0,1),(1,2,3)]),(3,[(2,0,2),(0,0,1)]),(4,[(2,0,2),(2,1,2)]),(4,[(2,1,2)]),(4,[(1,1,2)]),(1,[(0,0,2),(2,1,3)]),(1,[(3,0,1),(2,2,3)]),(0,[(0,0,2),(2,1,3)]),(2,[(3,0,2)]),(2,[(3,0,2),(1,1,3)]),(3,[(0,0,2)]),(3,[(0,0,2),(2,0,1)]),(4,[(2,1,2),(2,0,2)]),(2,[(0,0,2)]),(2,[(2,0,1)]),(4,[(1,1,2),(1,0,2)]),(1,[(0,1,2),(2,0,3)]),(1,[(3,0,1),(1,2,3)]),(3,[(2,0,1),(0,0,2)]),(1,[(1,0,2)]),(1,[(1,0,2),(0,1,3)]),(1,[(1,0,2),(3,1,3)]),(1,[(1,1,2)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(3,[(2,0,1)]),(1,[(2,1,2)]),(1,[(1,1,2),(0,0,3)]),(1,[(0,1,2),(1,0,3)])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[1,7,9,10],[0,2,3,4,5,6,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,0x80,0x200,0x400]
def n37_QM : List Nat := [1,4,8,16,32,64,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 58 58 4095 4 12 4096 0x1001001001 0xffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [0,1,2,3,5,11,7,4,32,23,37,14,6,8,24,42,18,27,53,22,15,52,31,29,28,12,16,51,33,20,36]
def n37_d2 := [[FB,GT,IL],[FI,JC,LW],[EQ,FI,JC],[BE,FI,JC],[BE,CQ,FI],[AN,DW,KT],[GT,IK,IM],[AQ,BB,IT],[AQ,BD,IQ],[AQ,BB,IQ],[AQ,BB],[AQ,BB,BD],[AQ,BB,BO],[AE,AQ,BO],[AQ,HV,IT],[AQ,IA,IP],[AU,BA,HE],[AU,BA,GE],[AS,AU,BA],[GO,JM,KT],[DZ,GT,MR],[DY,GO,MR],[Q,GF,KT],[AS,BA,GV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l2 : LevelN true n37_T 2 n37_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 85 [0x2fb297d3b1f7d3]) n37_cfg (LevelN_nil true n37_T 1) rfl rfl (by decide +kernel)
def n37_x2 := toC16 n37_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len2 : 24 = n37_d2.length := by decide +kernel
def n37_d3_0 := [[FB,GT,IT,NJ],[FC,GT,IL,LW],[GT,IG,LW,NJ],[GT,IT,LW,NK],[AQ,FI,IL,LW],[GT,IT,LW,NL],[GT,IR,LW,NJ],[EQ,GT,IT,NK],[FI,GT,IM,KT],[AK,EQ,GT,IL],[GE,IG,KT,NJ],[GE,IT,KT,LT],[AQ,FI,FS,IT],[AQ,EQ,FI,IL],[FI,GT,KT,MN],[ES,GT,IT,NW],[FA,GT,IT,KT],[FI,MI,MR,NJ],[FI,IL,MI,MR],[CQ,FI,IL,MI],[CY,FI,IL,KT],[FI,GT,JC,KT],[AQ,FI,ID,KT],[AQ,BA,FI,NL],[AQ,FI,IM,KT],[AQ,BA,FI,LM],[FI,JC,KT,NJ],[AQ,FI,JC,KT],[FI,IL,JC,KT],[FI,JC,KT],[Z,FI,IL,KT],[AQ,IL,IQ,KT],[AQ,IT,LU,NJ],[AQ,BD,FI,NJ],[FI,GN,IL,KT],[CC,FI,IQ,KT],[CQ,FI,KG,KT],[BE,FI,IL,KT],[BE,FI,IL],[FI,IL,KT,LB],[CC,FI,KT,MR],[FI,FO,IL,KT],[BD,GT,LK,NJ],[AN,GT,KT,LK],[DW,IT,KT,LM],[AN,AQ,DM,KT],[AQ,BD,DM,NJ],[Q,DV,GV,KT],[Q,DV,GO,KT],[Q,DV,GT,KW],[BA,FY,GO,NJ],[Q,BA,GB,GT],[Q,BA,FY,GV],[Q,BA,FY,GO],[Q,GT,JZ,KT],[FY,GO,IL,KT],[BI,FY,GO,IT],[FY,GO,IT,KW],[M,IT,MI,MR],[CC,II,IL,KT],[GT,II,IL,MR],[CQ,GT,II,IL],[Q,GT,MI,MR],[GT,IL,KT,MA]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_0 : LevelN true n37_T 3 n37_d3_0 :=
  levelStep_fast (nl := 24) (nx := n37_x2) (hintWords 64 85 [0x653668a28a2992899ffff69d5cb6bdf9e77e75c7d077d6bcecb69a05275d71d4d36996532fc2d0e9043beba]) n37_cfg n37_l2 n37_len2 rfl (by decide +kernel)
def n37_d3_1 := [[CC,IT,MI,MR],[GE,IT,KT,LM],[GT,IG,IM,KT],[AN,GT,IG,KT],[P,AQ,BA,GT],[GT,IT,KT,LN],[AQ,BD,GT,NL],[GT,IK,IT,NL],[AQ,GT,HX,IM],[AQ,IQ,KT,LM],[AN,AQ,BA,GT],[AN,BA,GT,KT],[AQ,HX,IQ,NJ],[AQ,IT,LE,NJ],[AQ,BA,IQ,NJ],[AQ,IQ,IT,KN],[AQ,HW,IQ,NJ],[AQ,AZ,IQ,NJ],[AQ,IQ,KN],[AQ,BD,IT,NZ],[AQ,BD,NZ],[AQ,BO,IT],[AQ,BI,IP,IT],[M,AQ,IA,IT],[AU,BA,GT,KT],[N,AQ,BA,IT],[Q,AQ,BA,HE],[Q,AQ,BA,GE],[AU,BA,GT,NJ],[Q,AU,BA,GT],[AQ,AU,BA,GT],[AU,BA,GT],[Q,AP,BA,GT],[Q,AQ,BD,GT],[BE,GT,IT,JC],[AS,AU,IT,KT],[AM,AQ,BD,NJ],[AI,AQ,BD,NJ],[FR,GT,MR,NJ],[FR,GT,IL,MR],[FR,GO,KT,NJ],[Q,FR,GO,KT],[L,FQ,GT,KT],[FQ,FR,GT,MR],[L,FR,GO,KT],[Q,GT,JM,KT],[Q,DY,GT,MR],[DZ,GT,IL,KT],[DY,GO,IL,KT],[L,GT,JM,KT],[DZ,FQ,GT,KT],[DR,GE,KT,NJ],[DP,GT,IT,KT],[DR,GT,IR,KT],[FG,GT,IT,KT],[CJ,IQ,KT,NJ],[BK,GT,IT,JF],[AT,IQ,IT,KT],[BB,GT,IT,KT],[BD,GT,IQ,KT],[AT,IQ,KT],[BB,GT,IQ,KT],[BB,GT,KT],[AT,BK,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_1 : LevelN true n37_T 3 n37_d3_1 :=
  levelStep_fast (nl := 24) (nx := n37_x2) (hintWords 128 73 [0x4f9a627279f3a69f347e63d3e4a5ca533149f3ea659f947d34991264488f120c63070f9f887e2a9567e14188421902060e1f3c42110827882448483c0807c919,0x11082448921c2410674d]) n37_cfg n37_l2 n37_len2 rfl (by decide +kernel)
def n37_d3_2 := [[BD,BK,GT,IT],[BB,BD,GT,KT],[BD,BK,GT],[BB,BO,GT,KT],[AE,BO,GT,KT],[GT,HV,IT,KT],[GT,IA,IP,KT],[GT,HZ,IL,KT],[T,GT,IT,LX],[FM,GT,IN,KT],[Q,BA,GT,LQ],[CB,EF,IT,KT],[CJ,GT,IM,KT],[HE,IT,KT,LT],[GF,IT,KT,NJ],[Q,AK,HE,KT],[BA,GT,HD,KT],[Q,AG,GE,KT],[GT,IT,KT,LD],[GU,IT,KT,LC],[BA,BD,GT,KW],[BA,GT,GV,KP],[Q,AR,BA,GT],[BA,GO,GT,KW],[Q,BA,FZ,GT],[Q,AS,BA,GT],[Q,AS,BA],[GO,GT,KT,MR],[BE,CQ,GT,IT],[AT,AV,IT,KT],[Q,DU,GT,KT],[AS,GV,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3_2 : LevelN true n37_T 3 n37_d3_2 :=
  levelStep_fast (nl := 24) (nx := n37_x2) (hintWords 128 73 [0x28be9ea8fa9987e8923e489514142824a09094941223a08c80845]) n37_cfg n37_l2 n37_len2 rfl (by decide +kernel)
def n37_d3 : List (List Nat) := (n37_d3_0 ++ (n37_d3_1 ++ n37_d3_2))
theorem n37_l3 : LevelN true n37_T 3 n37_d3 := (LevelN_append n37_l3_0 (LevelN_append n37_l3_1 n37_l3_2))
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 160 = n37_d3.length := by decide +kernel
def n37_d4_0 := [[AQ,GT,IT,KT,NL],[AQ,GT,IT,KT,LM],[DV,FI,GT,KT,NJ],[FC,GT,IT,LW,NJ],[FC,FI,GT,IL,KT],[AK,GT,IT,LW,NJ],[AQ,FI,IT,LW,NJ],[BA,FI,GT,LW,NJ],[FI,GT,IL,KT,LW],[FY,GT,IT,LW,NJ],[AQ,GT,IT,LW,NJ],[GT,IT,LW,NJ,OG],[T,GT,IT,LW,NJ],[FI,GT,IG,KT,NJ],[FI,GT,IT,KT,NK],[FI,GT,IT,KT,LT],[AK,EQ,GT,IT,NJ],[AK,FI,GT,IL,KT],[AK,GE,IT,KT,NJ],[AK,GT,IG,KT,NJ],[AK,GT,IT,KT,NK],[AK,GT,IT,KT,LT],[FI,GT,IT,KT,NV],[FI,FS,GT,IT,KT],[AQ,EQ,FI,IT,NJ],[BA,EQ,FI,GT,NJ],[EQ,FI,GT,IL,KT],[DR,FI,GT,KT,NJ],[FI,GT,IT,LV,NJ],[ES,FI,GT,IT,NJ],[FE,GT,IT,KT,NW],[FI,GT,IL,KT,NW],[FI,GT,IP,KT,NJ],[K,EX,GT,IT,KT],[K,FI,GT,IL,KT],[BA,FI,FY,GT,NJ],[FI,FY,GT,IL,KT],[BA,FI,KT,MI,NJ],[FI,IL,KT,MI,NJ],[FI,IL,KT,MI],[FI,GT,IT,KT,NL],[FI,GT,IT,KT,LM],[AQ,BA,FI,GT,NJ],[AQ,FI,GT,IL,KT],[AQ,FI,IG,KT,NJ],[AQ,FI,IT,KT,NL],[AQ,FI,IT,KT,LM],[AQ,BA,FI,KT,NJ],[AQ,BA,FI,NJ],[AQ,FI,IL,KT,NJ],[AQ,FI,IL,KT],[AQ,FI,IT,KN,NJ],[AQ,BI,FI,IT,NJ],[M,FI,GT,IL,KT],[BA,FI,HE,KT,NJ],[BA,FI,GE,KT,NJ],[FI,GT,KT,MR,NJ],[FI,GT,IL,KT,OG],[T,FI,GT,IL,KT],[FI,GT,IL,IQ,KT],[GT,IL,IQ,KT],[FI,IL,KG,KT],[CC,FI,GT,IL,KT],[CC,FI,IL,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 :=
  levelStep_fast (nl := 160) (nx := n37_x3) (hintWords 128 73 [0x16942c00b9524785923c047862e402160a3c6031858b011493d780224523100431f0874382e87c282f47bc003603f00f010b7cec13e02f403c12ec23b7400006,0x56aa0811e3c78387a87cf9e3c0c081074e88304082010408083020a853254a89d3b4008b163e78102047c2386df8b09385cd982c518160659830100840804b80,0x621776c61162c10b162c58b0182f8b162ef0f16505952e2c8100002c8b162c58b042ee80167005c16080cb42081010000f073c7ad87b478f477c1ec8b1742c57,15]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4_1 := [[FI,GT,IL,KT,MR],[CQ,FI,GT,IL,KT],[GT,IT,KT,LU,NJ],[AM,GT,IT,KT,NJ],[AT,FI,IT,KT,NJ],[BD,FI,GT,KT,NJ],[FH,GT,IT,KT,NJ],[EZ,GT,IT,KT,NJ],[FI,GT,IR,KT,NJ],[FN,GT,IT,KT,NJ],[FF,GT,IT,KT,NJ],[FI,GN,IT,KT,NJ],[FI,GT,IN,KT,NJ],[FT,GT,IT,KT,NJ],[FD,GT,IT,KT,NJ],[GT,IT,KN,LK,NJ],[BI,GT,IT,LK,NJ],[GT,IT,KT,LI,LK],[U,GT,IT,KT,LK],[AQ,DW,IT,KT,NJ],[AQ,DM,IT,KT,NL],[AQ,DM,IT,KT,LM],[AQ,DM,IT,KN,NJ],[AQ,BI,DM,IT,NJ],[GT,IT,KT,LJ,NJ],[AT,DM,IT,KT,NJ],[BD,DM,GT,KT,NJ],[GT,HS,IT,KT,NJ],[DS,GT,IT,KT,NJ],[DM,GN,IT,KT,NJ],[DX,GT,IT,KT,NJ],[Q,DV,GT,KT,NJ],[Q,DV,GT,KT],[FY,GT,IT,MF,NJ],[FY,GT,IT,KV,NJ],[M,BI,FY,GT,IT],[Q,BA,FY,GT,NJ],[Q,BA,FY,GT],[GT,IT,JZ,KT,NJ],[Q,FY,GT,IL,KT],[GT,IL,IT,JZ,KT],[GB,GT,IT,KT,NJ],[FY,GO,IT,KT,NJ],[FY,GT,IT,KW,NJ],[Q,BI,FY,GT,IT],[Q,GB,GT,IT,KT],[Q,FY,GV,IT,KT],[Q,FY,GO,IT,KT],[Q,FY,GT,IT,KW],[FY,GT,IA,IT,NJ],[IP,IT,KT,MI,NJ],[M,IL,IT,KT,MI],[M,BI,IT,KT,MI],[GE,IT,KT,MI,NJ],[BA,GT,II,KT,NJ],[Q,BA,GT,KT,MI],[GT,II,IL,KT,NJ],[GT,II,IL,KT],[CC,IT,KT,MI,NJ],[GT,IT,MI,MR,NJ],[CY,GT,IT,KT,NJ],[Q,GT,IL,KT,MI],[CC,IL,IT,KT,MI],[GT,IL,IT,MI,MR]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_1 : LevelN true n37_T 4 n37_d4_1 :=
  levelStep_fast (nl := 160) (nx := n37_x3) (hintWords 128 73 [0x54a1418301a102407901870c190870fa0381cf9b3010c03280019008f46045830170000442c080800000db6150011e143821e49098b43e6de218c5d81733121,0xb16000010800386e860c034e053ebe6037ea01cf8eed21d300da14127e403971d80000be09c2f0e2080f0089528adfb92ed4e953ec060c3864a950214baf569,0x37b7899eba8bf463c79006058df1d258befd8000162fa8b]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4_2 := [[CQ,GT,IL,IT,MI],[CY,GT,IL,IT,KT],[GT,IT,KT,MA,NJ],[Q,GT,IT,KT,MA],[GQ,IT,KT,MI,NJ],[GA,IT,KT,MI,NJ],[AQ,GE,IT,KT,NJ],[AQ,GT,IT,KT,NK],[AQ,GT,IT,KT,LT],[AK,GT,IT,KT,NL],[AK,GT,IT,KT,LM],[GT,IG,IT,KT,NL],[GT,IG,IT,KT,LM],[AQ,GT,ID,IT,KT],[P,AQ,GT,IT,KT],[AQ,BA,GT,IG,NJ],[GT,ID,IG,IT,KT],[P,GT,IG,IT,KT],[BA,GT,IG,KT,NJ],[AQ,GA,IT,KT,NJ],[AQ,GT,IT,MF,NJ],[AO,GT,IT,KT,NL],[GT,IT,KT,LM,NL],[AQ,GT,IT,KN,NL],[AQ,BI,GT,IT,NL],[AQ,GT,HX,IT,NL],[AQ,BA,GT,IT,NL],[AQ,GT,IM,IT,KT],[AQ,BK,GT,IT,NL],[BA,GT,IT,KT,NL],[GT,IM,IT,KT],[AQ,GQ,IT,KT,NJ],[AQ,GT,IT,KV,NJ],[D,GT,IT,KT,LM],[AQ,IT,KT,LM,NZ],[M,AQ,IT,KT,LM],[AQ,AT,IT,KT,LM],[AQ,GT,HX,IT,LM],[AQ,BA,GT,IT,LM],[AN,AQ,GT,IT,KT],[BA,GT,IT,KT,LM],[AN,GT,IT,KT],[AQ,IT,KT,LO,NJ],[AQ,HX,IT,NJ,NZ],[AQ,BA,IT,NJ,NZ],[AQ,IL,IT,KT,NZ],[AQ,IQ,IT,KT,NJ],[AQ,IQ,KT,NJ],[AQ,IT,KN,NZ],[M,AQ,BI,GT,IT],[AQ,IP,IT,KT,NJ],[M,AQ,HX,IT,NJ],[M,AQ,BA,IT,NJ],[M,AQ,IL,IT,KT],[M,AQ,BI,IT,KT],[M,AQ,BI,IT],[AQ,GT,IK,IT,NJ],[Q,AQ,BA,GT,KT],[AQ,BA,HE,IT,NJ],[AQ,BA,GE,IT,NJ],[Q,AQ,BA,GT,NJ],[Q,AQ,BA,GT],[GT,IT,JC,KT,NJ],[Z,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_2 : LevelN true n37_T 4 n37_d4_2 :=
  levelStep_fast (nl := 160) (nx := n37_x3) (hintWords 256 64 [0x7c1d121d7e511c8281070080071c060007077f00002000447c127d007e037e12501d7d00127c00121d7b123f060006007b440018790079184e0b0077134d1308,0x830718018907598886032a591b881f870886031b2b070785122424120585127b0684677d120012845312060607012b2b07837f00001d1000001d422007068252,0x9695039493032525209281099108010790078f08070703071b0308072d1f081f0890070100068f071b07078c07898e1b8d1b1b072b181c07078c071007598b8a,0x20008080002015495940e2502021f1f089b9a7e9998971f1f081f03]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4_3 := [[AQ,CC,IT,KT,NJ],[Q,AQ,GT,IL,KT],[AQ,GT,IT,JC,KT],[GT,IL,IT,JC,KT],[GT,IT,JC,KT],[Z,GT,IL,IT,KT],[AQ,IL,IT,KG,KT],[AQ,CC,IL,IT,KT],[AU,GT,IT,KT,NJ],[AP,GT,IT,KT,NJ],[AQ,GT,IT,KW,NJ],[Q,AQ,GT,IT,KN],[Q,AQ,BI,GT,IT],[Q,AU,GT,IT,KT],[AQ,AU,GT,IT,KT],[AU,GT,IT,KT],[Q,AP,GT,IT,KT],[Q,AQ,GT,IT,KW],[Q,AQ,GT,IT,KP],[AQ,GT,IT,LZ,NJ],[AQ,BD,GT,IT,NJ],[AQ,BD,GT,NJ],[AQ,GT,IA,IT,NJ],[FQ,FR,GT,IT,KT],[L,FR,GT,IT,KT],[FR,GT,IL,KT,NJ],[FR,GT,IL,KT],[Q,FR,GT,KT,NJ],[Q,FR,GT,KT],[FQ,FR,GT,KT,NJ],[FQ,FR,GT,KT],[FR,GT,KT,NJ,NX],[L,FR,GT,KT,NJ],[L,FR,GT,KT],[ET,FR,GT,KT,NJ],[GT,IO,IT,KT],[DL,GT,IT,KT],[GT,IT,JM,KT,NJ],[DY,GT,IT,MR,NJ],[Q,DY,GT,IL,KT],[GT,IL,IT,JM,KT],[GT,IT,JM,KT],[DY,GT,IL,IT,MR],[DZ,GT,IT,KT,NJ],[DY,GO,IT,KT,NJ],[Q,DZ,GT,IT,KT],[DZ,GT,IT,KT],[Q,DY,GO,IT,KT],[GT,IT,KT,LL,NJ],[AH,GT,IT,KT,NJ],[BA,DR,GT,KT,NJ],[DR,GT,IT,KT,OG],[GT,IH,IT,KT,NJ],[Q,GT,IT,KT,MF],[GT,IT,JW,KT,NJ],[GT,HC,IT,KT,NJ],[GE,GM,IT,KT,NJ],[Q,BA,GM,GT,KT],[GM,GT,IT,KT,KW],[EK,GT,IT,KT],[GM,GT,IR,IT,KT],[CJ,IT,KT,NJ,NZ],[DK,GT,IT,KT,NJ],[GT,HX,IQ,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_3 : LevelN true n37_T 4 n37_d4_3 :=
  levelStep_fast (nl := 160) (nx := n37_x3) (hintWords 256 64 [0x121212079d982600970707070800079b170707000006009607070600070807052d2a590805581d9c081d1d000013131d1d571d4f0b080856551312080708052d,0x1012aa12a0b0b0b0017000b0b0b03a000000b0b17000891241f8e1f249b089f9e088003039b088d685b011c01089b170700080007009a129992121212262612,0xa9a80527a0000ba701252317170b0500002a0b0b0b0b251717172021a6170ba4a4a201172a0b0b0b0b0b2aa517a4a403a0251717172021a3170b05171705a2,0x5afaeb0ae2325ad00010d0dafae200305ad03000006a318aa00252317170bac17170517a9aa00a218a9010001a827a105ab000b002a0b0b0b000ba7a805a7aa,0x100086b10100000003b1]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4_4 := [[BK,GT,HX,IT,NJ],[AZ,GT,IT,KT,NJ],[GT,IT,KT,LE,NJ],[BA,GT,IQ,KT,NJ],[BA,BK,GT,IT,NJ],[GT,IL,IT,KR],[BK,GT,IL,IT,KT],[BK,GT,IL,IT],[GT,IT,KT,MT,NJ],[GT,IQ,IT,KN,KT],[GT,HW,IQ,KT,NJ],[GT,IQ,KT,MT,NJ],[AZ,GT,IQ,KT,NJ],[CO,GT,IQ,KT,NJ],[GT,IQ,KN,KT],[AT,IT,KT,NZ],[BD,GT,IT,KT,NZ],[BD,GT,KT,NZ],[BO,GT,IT,KT],[BK,GT,IT,KN],[GT,HY,IT,KT,NJ],[AZ,BK,GT,IT,NJ],[BK,GT,HY,IT,NJ],[GT,IT,KT,MS,NJ],[AY,GT,IT,KT,NJ],[BI,GT,IP,IT,KT],[GT,HZ,IT,KT,NJ],[GT,IL,IT,KT,KV],[GT,IB,IT,KT,NJ],[M,CJ,IT,KT,NJ],[BC,GT,IT,KT,NJ],[M,GT,IT,KT,MR],[M,GT,IA,IT,KT],[GT,IT,KT,LX,NJ],[AL,GT,IT,KT,NJ],[BA,FM,GT,KT,NJ],[T,FM,GT,IT,KT],[GT,HX,IT,LQ,NJ],[BA,GT,IT,LQ,NJ],[GT,IF,IT,KT,NJ],[Q,GT,IT,KT,LQ],[GT,IT,JK,KT,NJ],[EM,GT,IT,KT,NJ],[EF,GE,IT,KT,NJ],[Q,BA,EF,GT,KT],[EF,GT,IN,IT,KT],[CJ,GT,IT,KT,NO],[CJ,GT,IT,JJ,KT],[BA,GT,IT,KT,NK],[BA,GT,IT,KT,LT],[AK,HE,IT,KT,NJ],[Q,AK,BA,GT,KT],[BA,GT,HB,IT,KT],[N,BA,GT,IT,KT],[Q,BA,GT,HE,KT],[AG,GE,IT,KT,NJ],[Q,AG,BA,GT,KT],[Q,BA,GE,GT,KT],[BA,GT,IA,KT,NJ],[AX,GT,IT,KT,NM],[Q,AX,BA,GT,KT],[BA,GU,IT,KT,NJ],[BA,GR,IT,KT,NJ],[BA,GT,IR,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_4 : LevelN true n37_T 4 n37_d4_4 :=
  levelStep_fast (nl := 160) (nx := n37_x3) (hintWords 256 64 [0x60606b61006060630003001208b0f0000302100108ab101b510b489b302210000000b0b0b0b1bb21b1b1d00002a0b0b0b20080000880f00000000872000001b,0xb91b06060600008f1b0606060000bfbeb8b4bd061bbc201b202020248e1b2424242020b820bbba20b58db4b9071b07070707b607b3072b0000b810b710108c10,0xc7c88545c72000c612c5c3b025c42b2412c41212c401c2c3b0200101120000c29101c0bf742e2100202dc1c10390c0bf20000221001b2008000000bc1bba1b1b,0x2020cd00332a2acc200095020ecbcb04cbc8020e94c9ca20932025c90c2085c9]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4_5 := [[E,GT,IT,KT,LC],[Q,BA,GT,KT,LC],[BA,GO,GT,KT,NJ],[Q,BA,BI,GT,KT],[Q,BA,BD,GT,KT],[Q,BD,GT,KT],[Q,BA,GT,GV,KT],[Q,BA,GO,GT,KT],[Q,BA,GT,KT,KW],[Q,BA,GT,KW],[Q,BA,GT,KP],[GT,IT,KT,LB,NJ],[CC,GT,IT,KT,OG],[GH,GT,IT,KT,NJ],[Q,GT,KT,MR],[GO,GT,IL,KT],[GQ,GT,IL,IT,KT],[GN,GT,IL,IT,KT],[CQ,GT,IT,KG,KT],[GT,IL,IT,JS],[BE,GT,IL,IT,KT],[BE,GT,IL,IT],[K,CC,GT,IL,KT],[GT,IL,IT,KT,LB],[CC,GT,IT,KT,MR],[GH,GT,IL,IT,KT],[FO,GT,IL,IT,KT],[GT,IT,KT,MG,NJ],[BI,GO,GT,IT,KT],[FZ,GT,IT,KT,NJ],[Q,IT,KT,MC],[Q,AT,GT,IT,KT],[Q,AT,IT,KT],[Q,GA,GT,IT,KT],[GT,GV,IT,KP,KT],[Q,AR,GT,IT,KT],[GO,GT,IT,KT,KW],[Q,GT,IT,KT,MG],[Q,FZ,GT,IT,KT],[Q,AX,GT,KT,KW],[Q,IT,KT,MD],[Q,AS,GT,IT,KT],[Q,AS,IT,KT],[GT,IE,IT,KT,NJ],[AM,AT,IT,KT,NJ],[AT,IE,IT,KT,NJ],[GD,GT,IT,KT,NJ],[AM,BD,GT,KT,NJ],[BD,GT,HF,KT,NJ],[AI,BD,GT,KT,NJ],[BD,GD,GT,KT,NJ],[DN,GT,IT,KT,NJ],[CA,GT,IT,KT,NJ],[DQ,GT,IT,KT,NJ],[CB,GT,IT,KT,NJ],[DU,GT,IT,KT,NJ],[CI,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_5 : LevelN true n37_T 4 n37_d4_5 :=
  levelStep_fast (nl := 160) (nx := n37_x3) (hintWords 256 64 [0xd425d325252137252020cf2a209ad220022520d12020ce20212520256f9a25d136d0256ecf20249b252021202520242a202002ce2a202003036c20033620cccd,0xb7a620b210bc1610f0b360b17080b0b60320b0b0b089cd6085f1d17272a0b0b0bd610135e1d5c1c3836d5aa7136360b0200000520a87821212121d5210d0b0b,0x7079dd307d912171825390b1821212025d2d8020d0036d1731725d0000712cf241226d9d8252d07252d0707d7070606171825390b18723617000863221d380d,0x361200d8c50b000b00000520369f20242064200534039e0f052036000307050f0507122dd4252d2d2d07252d]) n37_cfg n37_l3 n37_len3 rfl (by decide +kernel)
def n37_d4 : List (List Nat) := ((n37_d4_0 ++ (n37_d4_1 ++ n37_d4_2)) ++ (n37_d4_3 ++ (n37_d4_4 ++ n37_d4_5)))
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := (LevelN_append (LevelN_append n37_l4_0 (LevelN_append n37_l4_1 n37_l4_2)) (LevelN_append n37_l4_3 (LevelN_append n37_l4_4 n37_l4_5)))
def n37_x4 := toC16 n37_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len4 : 377 = n37_d4.length := by decide +kernel
def n37_d5_0 := [[AQ,GT,IT,KT,NJ],[FC,FI,GT,IT,KT,NJ],[FI,GT,IT,KT,LW,NJ],[GT,IT,KT,LW,NJ],[AK,FI,GT,IT,KT,NJ],[AK,GT,IT,KT,NJ],[EQ,FI,GT,IT,KT,NJ],[FE,FI,GT,IT,KT,NJ],[FI,GT,IT,KT,NJ,NW],[K,FI,GT,IT,KT,NJ],[EX,FI,GT,IT,KT,NJ],[FI,FY,GT,IT,KT,NJ],[FI,IT,KT,MI,NJ],[AQ,FI,GT,IT,KT,NJ],[AQ,FI,IT,KT,NJ],[FI,GM,GT,IT,KT,NJ],[M,FI,GT,IT,KT,NJ],[BA,FI,GT,KT,NJ],[FI,GT,IL,KT,NJ],[FI,GT,IL,KT],[FI,GT,IT,KN,KT,NJ],[FI,GT,IT,KT,NJ,OG],[T,FI,GT,IT,KT,NJ],[BI,FI,GT,IT,KT,NJ],[GT,IT,KT,LK,NJ],[AQ,DM,IT,KT,NJ],[DM,GT,IT,KN,KT,NJ],[DM,GT,IT,KT,NJ,OG],[T,DM,GT,IT,KT,NJ],[BI,DM,GT,IT,KT,NJ],[DV,GT,IT,KT,NJ],[FY,GM,GT,IT,KT,NJ],[M,FY,GT,IT,KT,NJ],[BA,FY,GT,IT,NJ],[FY,GT,IL,IT,KT,NJ],[FY,GT,IL,IT,KT],[Q,FY,GT,IT,KT,NJ],[Q,FY,GT,IT,KT],[BI,FY,GT,IT,NJ],[M,IT,KT,MI,NJ],[BA,GT,IT,KT,MI,NJ],[GT,II,IT,KT,NJ],[GT,IL,IT,KT,MI,NJ],[GT,IL,IT,KT,MI],[Q,GT,IT,KT,MI,NJ],[Q,GT,IT,KT,MI],[GT,IT,KT,MI,NJ,OG],[BI,GT,IT,KT,MI,NJ],[AK,AQ,GT,IT,KT,NJ],[AQ,GT,IG,IT,KT,NJ],[GT,IG,IT,KT,NJ],[AO,AQ,GT,IT,KT,NJ],[AQ,GT,IT,KT,NJ,NL],[AQ,GT,IT,KT,NL],[GT,IT,KT,NL],[D,AQ,GT,IT,KT,NJ],[AQ,GT,IT,KT,LM,NJ],[AQ,GT,IT,KT,LM],[GT,IT,KT,LM],[AQ,GM,GT,IT,KT,NJ],[AQ,IT,KT,NJ,NZ],[M,AQ,GT,IT,KT,NJ],[M,AQ,IT,KT,NJ],[AQ,GT,HX,IT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_0 : LevelN true n37_T 5 n37_d5_0 :=
  levelStep_fast (nl := 377) (nx := n37_x4) (hintZip n37_h 1068 (hintWords 32 102 [0x3ff1ffe11083939c84f8000f933f3fd7ffffffffd6b20004fffe7ce4411073908822fffe117c41ffffff8fff39da339ce73182108c27213e0003e4084e211c23,0x3ff39ce630fff1843ff843f108e310847ffc210847ffffe25884709f39fff220843fcb9c1f8c610ffff11c7f11c4ba7c82083ff07e73107ff07e84fffffe83ff,0x3ff2d3ffffca0ffff410854ffe82153e5f969ff8681a068007c1fa040000442ffffffa103ffc621528217c21f8c2108fe1203e298040a7c44008009ffe73ffe7,0xc618421387ff084420fc8007c0427fff084e711c4739c21084210869f01054f93e4f9003ffc5f0fc1f00bfff801f0107fa7c5ff84801ffe3fd3f42ffff2fcbf,0x17f12c4338fff58c211ffe40187f18080f8fe4010001ffeb5ad6318d7f200040884158d6109fe400fe127c20c7c2107c1f0002407c5ff840c1fc61f87ff39ce7,0x6d18c7ff8423ffd4b5ad2a52529fad421096b3a95f5ffff503e0fabff2000af887ff8460f816bfbd7f2bde55fca55884b23fef3bfefffc64001e41fc7ffad6b,0xb9f94a4ffd3f294a5794a5fe4bf2940027c5ff84241ffe5ffc39cfff9fe48001047c882108421084213fc5ff88213fc2e0b9df704cefb9c170ddf77ffff8060,0x427c41088ff3fc270affff84ff08fff3fc5fffcfffffe2011bf00404f8420010040fdc938929cff294a52a4a73f02405fb9c90009f73be0081ce29c45114bf,0x210fffed6847ff8cdff901f07fff20000000000001f05ff788000063f88e2f8ffffffffe6347188ffe4fff18fdeff8c423ffcc63189f07c9ffffe039fe72001f,0x66f84c12007f20060318c61986637cd131be6f9bfff9be437cc6705a3f98801800467c9f87c902121f87d842119f67d9f6419f637ffffffffb19fffc1ffb19f,0x39da338fff39c6108fff10b3f58fe6f98c6fffe6f98ce098c3318df318c3]) (hintWords 256 64 [0x69524068676665644463624761605f0a5e5d3c435b5c5b5a591558585756555453524a51504f4e3f4d4c4b4a3f49484746453f44434241400a3f3d3e3d3c3b3a,0x8c8b8a896e888774468685848382738180457f6d7e7d7c7b7a6c65615e797877544b423e5c76757473726f6b605c596a69645f5d534171706f5a556e6d6c6b6a,0xb05fafaeadaca6279d27ab27279f9aaaa1a9a8a7a6a19e99a5a4a327a15ea227a127a09f9e5d27270a9d9c279b9a993c918a98979695949093899291908f8e8d,0xd1c8d5d4d38e67d03bc5c3d2d1d0cfcf3bcecdcccbca4d47c9c8c766c6c54dc4c34dc2c144c0aebfbeb1bdb7b7bcb3bbbab9b761b8b7b2b6b5ad60b4b3b2b0b1,0xede5dfd3f2f1f0efeeedddecebdaeae9e8e7e6e5e4dcce2b2be3e22b2b3b2b63e1c7e0dfdedc2b2b8f68d03ac6c42b2bdddcdbd0db3adad9d8d73a62d6])) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_d5_1 := [[AQ,BA,GT,IT,KT,NJ],[AQ,BA,GT,IT,NJ],[AQ,GT,IL,IT,KT,NJ],[AQ,GT,IL,IT,KT],[Q,AQ,GT,IT,KT,NJ],[Q,AQ,GT,IT,KT],[AQ,GT,IT,KN,NJ],[AQ,GT,IT,KT,NJ,OG],[AQ,BI,GT,IT,KT,NJ],[AQ,BI,GT,IT,NJ],[FR,GT,IT,KT,NJ],[FR,GT,KT,NJ],[GT,IT,KT,NS],[GT,HG,IT,KT],[DY,GT,IL,IT,KT,NJ],[DY,GT,IL,IT,KT],[Q,DY,GT,IT,KT,NJ],[Q,DY,GT,IT,KT],[DR,GT,IT,KT,NJ],[GT,IT,KT,MF,NJ],[GM,GT,HX,IT,KT,NJ],[BA,GM,GT,IT,KT,NJ],[Q,GM,GT,IT,KT],[GM,GT,IT,KT,OG],[GT,HX,IT,KT,NJ,NZ],[BA,GT,IT,KT,NJ,NZ],[GT,IL,IT,KT,NZ],[GT,IQ,IT,KT,NJ],[GT,IQ,KT,NJ],[GT,IT,KN,KT,NZ],[GT,IT,KR,NJ],[BK,GT,IT,KT,NJ],[BK,GT,IT,NJ],[GT,IP,IT,KT,NJ],[GT,IT,KT,KV,NJ],[M,GT,HX,IT,KT,NJ],[M,BA,GT,IT,KT,NJ],[M,GT,IL,IT,KT],[M,BI,GT,IT,KT],[FM,GT,IT,KT,NJ],[GT,IT,KT,LQ,NJ],[EF,GT,HX,IT,KT,NJ],[BA,EF,GT,IT,KT,NJ],[Q,EF,GT,IT,KT],[T,EF,GT,IT,KT],[CJ,GT,IT,KT,NJ],[AK,BA,GT,IT,KT,NJ],[BA,GT,HE,IT,KT,NJ],[AG,BA,GT,IT,KT,NJ],[BA,GE,GT,IT,KT,NJ],[GE,GT,IT,KT,NJ],[AX,BA,GT,IT,KT,NJ],[BA,GT,IT,KT,NJ,NM],[E,BA,GT,IT,KT,NJ],[BA,GT,IT,KT,LC,NJ],[Q,BA,GT,KT,NJ],[Q,BA,GT,KT],[BA,GT,IT,KT,NJ,OG],[BA,BI,GT,IT,KT,NJ],[CC,GT,IT,KT,NJ],[GT,IT,KT,MR,NJ],[Q,GT,IL,KT],[GT,IL,IT,KT,OG],[T,GT,IL,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_1 : LevelN true n37_T 5 n37_d5_1 :=
  levelStep_fast (nl := 377) (nx := n37_x4) (hintZip n37_h 1359 (hintWords 32 102 [0x3e039dad3fde52bce7f9ffff94a7108e427fffffc8b7b5bf68fffffc2400084ffc9ff9ce7ffce7f9fed69c7f087ffffc423ac6110441f9c631ffe1fffe208827,0x231fc7f090010008d0fcc1000840347f6fc7f18d86f998118461ffda0003e3f8c7ff9ce75252a39d29388475abff3fcc6f83e0fffe0fffff318800107f31be0,0x210842108c631842108461084210fffffffe31fc610843fffffffffff1fc630842108424003e0213ff10961084210fdbf37ccdffc63fb5a10b5a007c6308000,0x9f8be1083e07fd3f794a529565ffca5108a5210a5ffca5297e3f90002fc440fc3f1fc6318c7f27fe420421084210842108420000000001f07c7f1800000461,0x4027c24ffc8400c9f184000908427c82f8bfffb9c10041ff93f399093fcd299fc2004c0148fff1cc800840afa9294ad3ffa52212529497ff4a40907d3f07c80,0x3e10842108421f83e007c0f1004007c1f0763100005f94a5297e317d1ff801f203e317fe000c11ffc20203e107c0418fe4003f3513ea988530001f98001203ff,0x61084210843f04400f82200001f07ff1fc62067e2c633f1631800001f0000007c1ffffe000001007e10842108420f8000003e0ffffff80000081f1ffe300001,0x7ff8c00283ffefc3d0cc00003e00000008021087e000000fffff084210000007c1107fffffc0108421044000000007c42f8421080000000007c1f1fc6000001,0x3fffffe007c81204830001f0101f2009f003ffefc21783e0e80020001f04c08f808847c1f0101ff8460f8000000000001f17c5f09024fffe000000e80000081d,0x3ff527e9fa449003e028120483e3ffc4407c21ffc20f8fe30fc2407c042109f27c21f905f17fff304c100401087e4ffc84fffe10843f003e09907ff8c2108001,0xb5fffffad64000811082b08567fffff12c43ffc3ff84ff3ffff12c43ffd61ffffffff3f09ce33ffe319ce427c0007c8208447084eb1e3ffc000c07c1807f00,0x801001217d020024402bffffd4210bfffffea47fe8fa3e827d1ffa3e842be847fff47d08223fc121031a108fa10818d1f1a3e4023e097fff92108a83ff27f7f,0xfefff21084f909ffffe42108000002003e000000101e010b64791e497f9be6c401037bf903f0ffffdfc9fef4842949fff7a2174002887ff8c0108264fcbe2,0xf7801ffe31507c0206c1f0140090800d83e318005]) (hintWords 512 56 [0x75240dad186bdde70c85bee14c884c220f0682beded0481c09f66c32c0600c77fbf9fafc7dbbdce6b7d3e5f0f77b3b9cc6a323d5e8e06a325e66960389aecc,0x93c862b2692c9243140548e45219044e3e2311c7846238e8b85d1c8dc6a33188b82815168a828151489828140a89444150678bad226e88349e0cd6cc161f0e,0x3b0c0613d184e4613ba13a283409f9d860e79f4f5cd3c9dcea733872cde6d3596cce5f3499cb2652b98cc25f2b970341ace4dcb6585595ca81516054865328,0xacbbd5a6faa8c1dd52ac3b6af56aad4aa8da4e54ea551762b0b541a6d406432a7d3680329f0ca754e9dcfc6231a6d329143a5d29d549a41da8f46a2d11d343,0x385b2da4cb65aed4ccabcded36815d7acf35b3056c41515d9ac15db2d72c82bafd8c562b15d8ab961b057ebc150a856ba150a856b95b78bc1d6ae4ed6aa74c,0x7ce16fb74bcbdde6b14fdcee570b6e130782c0e02ed7fbf5f6cd337b27af776be5eef57abcde2ef75bb5d6e965993015e4cb9bd4e371265cae2b0b85bedcf4,0x1b9d06f8b1be28e786c4485f6b750e2711597ce1e40b539619f4b4])) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_d5_2 := [[GT,IL,IT,KG,KT],[CC,GT,IL,IT,KT],[GT,IL,IT,KT,MR],[CQ,GT,IL,IT,KT],[GO,GT,IT,KT,NJ],[GT,IT,KT,KW,NJ],[Q,GT,IT,KN,KT],[Q,BI,GT,IT,KT],[Q,GT,GV,IT,KT],[Q,GO,GT,IT,KT],[Q,GT,IT,KT,KW],[Q,GT,IT,KP,KT],[IT,KT,MC,NJ],[AT,GT,IT,KT,NJ],[AT,IT,KT,NJ],[BD,GT,IT,KT,NJ],[BD,GT,KT,NJ],[GQ,GT,IT,KT,NJ],[GT,IR,IT,KT,NJ],[GN,GT,IT,KT,NJ],[GT,IN,IT,KT,NJ],[GA,GT,IT,KT,NJ],[GT,IA,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l5_2 : LevelN true n37_T 5 n37_d5_2 :=
  levelStep_fast (nl := 377) (nx := n37_x4) (hintZip n37_h 692 (hintWords 32 102 [0x40dbfe52bc921005bdedff791e4fec85f97fffefff213fd27ffdeffbf210a523fff7f442e9400f94b3217ff297ef288a2017e5ffc85ea49f294a52ffe529485,0x2bf527eaffd495014a05400600000000a000005000090a4294a40f87e1fffff0001f04ff348000ffe730240000003ffc730866007fe4791eff91ffffc9fabfe2,0x3ea0280000240f83f3ffe7357fea989330001ffcc000240907fe9fa549127e9fa7e007c050240900000fcbff002429089227d2920c1207c040000aa8beaa8aa2,0x3ff21080030800841f10be3185ce08dce1842e0843ffb9c4204210fc7f1801f556b517d5515455fa93f57fea4a80050140a801f00044fc85214bff94a49fa7ff,0x64fa10420c7547ffff8c75fa2a8212b51d464ffc7fad7f5002a091002102a3f843f18cc330fff31884f8fe3210df3106319bffffc63f908461be66106318fff,0x30001fc000018fff06000000030847f10be0001e00001bfec0000040d8a5b10000fefe1f87e0003e007ffff8000004840fc42f80031a06819088fa083f8c63,0x52a522125f94800902aa10002913e4ffc3f0ffe4213ff1800308001f885f2106000000ffc600000207fe215400f83ff0fc3f]) (hintWords 512 56 [0xbec194d9bcb5fe0b9acce626903cbc114b96c4df24ca481e546e371bae86e7bc60df2837c43ff27245c9eb259280ae0f2787fe47218fc7634ec30c6400ee30,0xa5439287fd41f45b9a168b693a7168b74d99a4a4c5a2d3f694fa39cc0e47384bfc3349a3d16734383c142b410b5567b032954c2b3f9ec4e002b9d0aaa02b9c,0x174ad44157b24466d9abfd8a206e371b8dece37436c1098b4ba175e84bccd905ae40629b2be1c0e35a80a5c3effacd5eab537f])) n37_cfg n37_l4 n37_len4 rfl (by decide +kernel)
def n37_d5 : List (List Nat) := (n37_d5_0 ++ (n37_d5_1 ++ n37_d5_2))
theorem n37_l5 : LevelN true n37_T 5 n37_d5 := (LevelN_append n37_l5_0 (LevelN_append n37_l5_1 n37_l5_2))
def n37_x5 := toC16 n37_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len5 : 151 = n37_d5.length := by decide +kernel
def n37_d6 := [[FI,GT,IT,KT,NJ],[DM,GT,IT,KT,NJ],[FY,GT,IT,KT,NJ],[GT,IT,KT,MI,NJ],[AQ,GT,IT,KT,NJ],[DY,GT,IT,KT,NJ],[GM,GT,IT,KT,NJ],[GT,IT,KT,NJ,NZ],[M,GT,IT,KT,NJ],[EF,GT,IT,KT,NJ],[GT,HX,IT,KT,NJ],[BA,GT,IT,KT,NJ],[GT,IL,IT,KT,NJ],[GT,IL,IT,KT],[Q,GT,IT,KT,NJ],[Q,GT,IT,KT],[GT,IT,KN,KT,NJ],[GT,IT,KT,NJ,OG],[T,GT,IT,KT,NJ],[BI,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l6 : LevelN true n37_T 6 n37_d6 :=
  levelStep_fast (nl := 151) (nx := n37_x5) (hintZip n37_h 1074 (hintWords 32 102 [0x421084108421f84210882108421204010042118421f842110421087ffffc421085ff8842f8842107e1f87fff87e1088420849f07c1f27c7ffffff1fc2108842,0x3f9ffc4108421f873fc8c3f08421084210842308421087e1f8c6318d7ffafff5fc6b18c3f0fc2118c6108561f90601806318421f8c4b12c63f8c7ffffe210842,0x21084610ffe1084221042108421ffc7ff8cfff9fff3ffe7f8c3fffc3f1842108c7f09c3fffc9ff83ff07fe4f8421ffc4711fff18c61080200903f1fc61f873f,0x200fc21084210848407c049fc002127f9fc2100001007e1f8661f842119084f9064f905314c840000318c7ffffffffc7f1842108c210842108421f9021007e0,0xf83bfefc0100000007fff87e1e87e000060003e0003e0000400008000000f83e000000f806000000f804010000003e0f8000003e0fffff0040000000,0x4210862108441806018c621084317ffff8fe318c62108411fc6118c64f800427fe00109ffffe00800008421084210848108c210fc210fc210882108000f8000,0x8427c8320000213e0f8084fffff10842f8824f9024213e3f8c5ff8842108421084218bffffc7ffffe310842f889f07c1f27c4210862ffc3f0ffff18c6310842,0x40003e01005f10842f8000003e0fffff10842000030001f00002003e0000200004210be4f905f17ffff884217c44ffc8427c1f0108217c02000401084210843,0x7fdefe3180001808318000afc00212a3a8c55f8fe310c5518c8407c041fc6318c23f8fe3f8c2318ff5afc5f10842fffff10842f83e017c5f07c1f0000007c00,0x801800000000003e0f8fe3f80000006318fffffc0000c00f800010000f800008000000002000000003008000001f0000007c1bfec610000007c000001f00fff,0x3000031cbe001092fc864f800420fffffc7f94be318c0007c8290a4427c8120484]) (hintWords 256 64 [0x4774737271706f6e6d6c6b3f6a69683a6766656463626146605f5e5d5c5b5a5945583a57565554535251504f4e4d4c4b4a494847464544434241403f3e3d3c3b,0xa3a2a1a09f9e9d7877615a4a9c9b9a999897969594309330927691908f8e7559498d8c0a8b8a0a89880a0a87868584838281807f7e7d7c7b7a79787776755348,0x908a7e665ebfbebdbcb7897d655d4dbbbab9b8b7b69f94887c645c4cb5b4b3b2b1a49e938f7b7a625b4bb0afaeadacabaaa93fa8a39d928e79a7a615a515a415,0xc1b4a0838269605751d0cfb93737a656373750cecdccb8b3cb918168554fc0cac99780c8c7c6544eb28b7f675fc5c4b7c3c2c1c0b7b1a5])) n37_cfg n37_l5 n37_len5 rfl (by decide +kernel)
def n37_x6 := toC16 n37_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len6 : 20 = n37_d6.length := by decide +kernel
def n37_d7 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l7 : LevelN true n37_T 7 n37_d7 :=
  levelStep_fast (nl := 20) (nx := n37_x6) (hintWords 128 73 [0x26cc9728149900a3c60514144870a0c07ef9ebc760813a]) n37_cfg n37_l6 n37_len6 rfl (by decide +kernel)
def n37_x7 := toC16 n37_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len7 : 1 = n37_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 8 :=
  lowSearch n37_B n37_l7 (by decide +kernel)
def n38_T : Nat := 0x8e8e8e8e8e8e8e8e
def n38_R : List Nat := [0,1,2]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,4,8,0x80]
def n38_QM : List Nat := [1,16,32,64]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 15 4 4 16 0x1111 0xffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := []
def n38_d3 := [[GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3 : LevelN true n38_T 3 n38_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n38_cfg (LevelN_nil true n38_T 2) rfl rfl (by decide +kernel)
def n38_x3 := toC16 n38_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len3 : 1 = n38_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 4 :=
  lowSearch n38_B n38_l3 (by decide +kernel)
def n39_T : Nat := 0x189a189a189a189a
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n39_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n39_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0xf0f0,4,[3,0,1],true) :=
  mkSlice (w := 4) n39_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n39_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s4 : SliceProp true n39_R n39_T (0xff00,5,[0,1,2],false) :=
  mkSlice (w := 8) n39_B n14_B n14_L (by decide +kernel)
def n39_Z : List SliceD := [(0xaaaa,4,[2,3,1],true),(0x3333,4,[2,3,0],false),(0xf0f0,4,[3,0,1],true),(0xff,4,[0,1,2],false),(0xff00,5,[0,1,2],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
  · exact n39_s4
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(4,[]),(3,[]),(4,[(2,0,1)]),(4,[(0,0,2)]),(1,[(0,1,2)]),(2,[(0,0,1)]),(1,[(0,1,2),(1,0,3)]),(4,[(3,1,2)]),(1,[(1,0,1)]),(1,[(3,0,1)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[]],[1,3,4,7,11,12],[0,2,5,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,8,16,0x80,0x800,0x1000]
def n39_QM : List Nat := [1,4,32,64,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 13 13 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := [0,1,3,2,4,10,7,8,5,6,9,11,12]
def n39_d3 := [[GT,HN,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3 : LevelN true n39_T 3 n39_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [9]) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
def n39_d4 := [[BX,GT,IT,KT,NJ],[GT,IT,JI,KT,NJ],[BZ,CM,GT,KT,NJ],[GT,IT,KA,KT,NJ],[CM,FY,GT,IT,NJ],[CM,GM,GT,IT,KT],[FP,GT,IT,KT,NJ],[CM,GT,IT,JE,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4 : LevelN true n39_T 4 n39_d4 :=
  levelStep_fast (nl := 1) (nx := n39_x3) (hintWords 16 128 [0xcb3474d102043]) n39_cfg n39_l3 n39_len3 rfl (by decide +kernel)
def n39_x4 := toC16 n39_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len4 : 8 = n39_d4.length := by decide +kernel
def n39_d5 := [[BZ,GT,IT,KT,NJ],[FY,GT,IT,KT,NJ],[GM,GT,IT,KT],[CM,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5 : LevelN true n39_T 5 n39_d5 :=
  levelStep_fast (nl := 8) (nx := n39_x4) (hintWords 32 102 [0x4a504210882a90a2f0915418c6a5042114c006c8e838000000000110821c8438060888000080030c660002d80402784000000128c657084d00001]) n39_cfg n39_l4 n39_len4 rfl (by decide +kernel)
def n39_x5 := toC16 n39_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len5 : 4 = n39_d5.length := by decide +kernel
def n39_d6 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6 : LevelN true n39_T 6 n39_d6 :=
  levelStep_fast (nl := 4) (nx := n39_x5) (hintWords 32 102 [0x4310c611860110403181e30080e03401]) n39_cfg n39_l5 n39_len5 rfl (by decide +kernel)
def n39_x6 := toC16 n39_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len6 : 1 = n39_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 7 :=
  lowSearch n39_B n39_l6 (by decide +kernel)
def n40_T : Nat := 0x9ac09ac09ac09ac
def n40_R : List Nat := [0,1,2,3]
def n40_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x5555,4,[1,3,2],false) :=
  mkSlice (w := 0) n40_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n40_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n40_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s3 : SliceProp true n40_R n40_T (0xcccc,4,[2,3,0],true) :=
  mkSlice (w := 2) n40_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s4 : SliceProp true n40_R n40_T (0xf0f,4,[1,0,3],false) :=
  mkSlice (w := 0) n40_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s5 : SliceProp true n40_R n40_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n40_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s6 : SliceProp true n40_R n40_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n40_B n34_B n34_L (by decide +kernel)
def n40_Z : List SliceD := [(0x5555,4,[1,3,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,5,[0,2,3],false),(0xcccc,4,[2,3,0],true),(0xf0f,4,[1,0,3],false),(0xff,3,[0,1,2],false),(0xff00,4,[2,0,1],true)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
  · exact n40_s3
  · exact n40_s4
  · exact n40_s5
  · exact n40_s6
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(1,[]),(0,[]),(5,[]),(2,[]),(2,[(1,1,2)]),(2,[(2,1,2)]),(4,[]),(2,[(1,0,1)]),(6,[]),(0,[(1,1,2)]),(0,[(1,1,2),(1,0,2)]),(0,[(1,0,2)]),(2,[(3,0,2)]),(6,[(1,0,2)]),(0,[(2,1,2)]),(2,[(3,1,2)]),(2,[(2,0,1)]),(0,[(2,0,2)]),(2,[(0,0,2)]),(2,[(0,0,2),(1,1,3)]),(4,[(3,1,2)]),(6,[(3,0,1)]),(2,[(0,0,1)]),(4,[(1,1,2)]),(6,[(3,0,2),(1,0,1)]),(2,[(0,1,2),(1,0,3)]),(6,[(1,0,1)]),(4,[(0,1,2)]),(0,[(1,0,2),(1,1,2)]),(0,[(2,1,2),(2,0,2)]),(2,[(3,0,1)]),(6,[(3,0,2)]),(2,[(2,0,1),(1,2,3)]),(6,[(3,0,1),(1,0,2)]),(2,[(2,0,1),(2,2,3)]),(2,[(1,0,2),(3,1,3)]),(0,[(2,0,2),(2,1,2)]),(2,[(3,0,1),(1,2,3)]),(2,[(3,0,1),(2,2,3)]),(2,[(0,0,2),(2,1,3)]),(2,[(1,0,2)]),(2,[(1,0,2),(0,1,3)]),(2,[(2,0,2),(3,0,2)]),(2,[(3,0,2),(2,0,2)]),(2,[(2,0,2)]),(2,[(1,1,2),(3,0,3)]),(2,[(1,1,2),(0,0,3)]),(2,[(0,1,2)]),(2,[(2,1,2),(3,1,2)]),(2,[(0,1,2),(2,0,3)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[2,3,5,7,8,11],[0,1,4,6,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [4,8,32,0x80,0x100,0x800]
def n40_QM : List Nat := [1,2,16,64,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 51 51 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,1,2,3,7,9,4,21,12,18,14,32,10,24,28,5,15,13,16,8,6,41,11,46,22,17,27,29,19,48,34]
def n40_d2 := [[IT,LQ,MM],[LQ,MM,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2 : LevelN true n40_T 2 n40_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n40_cfg (LevelN_nil true n40_T 1) rfl rfl (by decide +kernel)
def n40_x2 := toC16 n40_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len2 : 2 = n40_d2.length := by decide +kernel
def n40_d3 := [[GT,LQ,MV,NJ],[M,BI,MI,MV],[M,AJ,KT,MV],[M,AJ,BA,KT],[KT,LM,MV,NZ],[BA,KT,LM,NZ],[GT,LM,MV,OG],[ED,IT,KT,LM],[ED,KT,LM,MV],[GT,LM,LQ,MV],[AQ,EH,MV,NJ],[EH,GM,KT,MV],[BA,EH,GM,KT],[EF,EJ,KT,MV],[BA,EF,EJ,KT],[M,EF,LQ,MV],[M,IT,LQ,MV],[M,KT,LQ,MV],[M,LQ,MV],[M,BA,KT,LQ],[M,CM,IT,LQ],[M,EF,KB,KT],[M,EF,GC,MV],[EF,IT,KT,MM],[EF,KT,MM,MV],[M,EV,IT,KT],[EH,LQ,MV,NJ],[GI,LQ,MV,NJ],[ED,LQ,MV,NJ],[GT,LQ,MK,MV],[X,GT,LQ,MV],[EH,IT,KT,MK],[EH,KT,MK,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3 : LevelN true n40_T 3 n40_d3 :=
  levelStep_fast (nl := 2) (nx := n40_x2) (hintWords 64 85 [0x38b2e22d5895334cdd5552d52d55742d555d75d54bcd55555552dd5552cc55d56279d55c60b]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 33 = n40_d3.length := by decide +kernel
def n40_d4_0 := [[GT,IT,KT,LQ,NJ],[EF,GT,KT,MV,NJ],[BG,GT,IT,KN,NJ],[BG,BI,GT,IT,NJ],[GT,IT,KT,NF,NJ],[GT,IT,KC,KT,OG],[BH,GT,IT,KT,NJ],[GT,IT,KI,KT,NJ],[GT,IT,KD,KT,NJ],[GT,IT,JV,KT,NJ],[GT,IT,LA,NJ,OG],[T,GT,IT,LA,NJ],[GT,IT,KT,MY,NJ],[T,GT,IT,JO,KT],[GT,IT,KT,KZ,NJ],[BZ,IT,KT,MC,NJ],[GT,IT,JQ,KT,NJ],[BZ,EH,IT,KT,NJ],[CD,GT,IT,KT,NJ],[CK,GT,IT,KT,NJ],[EF,IT,KT,LO,NJ],[IT,KT,LO,NJ],[EO,GT,IT,KT,NJ],[EG,FY,IT,KT,NJ],[BL,FY,GT,IT,NJ],[GT,HL,IT,KT,NJ],[KT,MI,MV,NJ,NZ],[BA,KT,MI,NJ,NZ],[IT,KT,MB,MI,NJ],[IT,KT,MB,NJ],[M,KT,MI,MV,NJ],[M,BA,KT,MI,NJ],[M,BI,IT,KT,MI],[M,AJ,IT,KT],[GI,KT,MI,MV,NJ],[ED,KT,MI,MV,NJ],[BI,GT,MI,MV,NJ],[GT,KT,LY,MV,NJ],[AJ,GT,KT,MV,NJ],[BA,GT,MI,NJ,OG],[BA,GT,KT,LY,NJ],[AJ,BA,GT,KT,NJ],[GT,IT,KT,ME,NJ],[GT,IT,LG,MI,NJ],[GT,IJ,IT,KT,NJ],[GT,IT,KT,LY,OG],[GT,IT,KT,MV,NL],[GT,KT,MV,NL],[BA,GT,KT,NL],[IT,KT,LM,NZ],[GT,KT,LM,MV,NJ],[BA,GT,KT,LM,NJ],[GT,IT,KT,LM,OD],[GT,IT,KT,LM,OG],[GT,IT,KT,LM,MV],[GT,KT,LM,MV],[BA,GT,KT,LM],[GT,IT,KT,LM,MX],[GT,IT,KT,LM,LQ],[AQ,KT,MV,NJ,NZ],[AQ,BA,KT,NJ,NZ],[AQ,ED,IT,KT,NJ],[AQ,ED,KT,MV,NJ],[AQ,GT,MV,NJ,OG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_0 : LevelN true n40_T 4 n40_d4_0 :=
  levelStep_fast (nl := 33) (nx := n40_x3) (hintWords 64 85 [0x1549a712499d731f43004b6d4a0553c13f405c63665c4b5d1c1c16dc6dc70105a1d91d80800020825955550840430400c10030840830c150204004c1f30f3281,0xf5dcf933be87615e22895dfc542292e1548c8d28e3495f3b30cdd554c30c8fa095e5508a4b8495e73337315083595e37820492321852855043576]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_d4_1 := [[AQ,BA,BI,GT,NJ],[GT,IT,KT,LP,NJ],[AQ,BL,GT,IT,NJ],[DI,GT,IT,KT,NJ],[AQ,HR,IT,KT,NJ],[AQ,EH,IT,KT,NJ],[AQ,HI,IT,KT,NJ],[GT,HG,IT,KT,OD],[GT,HG,IT,KL,KT],[GT,HH,IT,KT,NJ],[EU,GT,IT,KT,NJ],[DY,GT,IT,LG,NJ],[GT,KT,MF,MV,NJ],[BA,GT,KT,MF,NJ],[BA,GT,MF,NJ],[EE,GT,IT,KT,NJ],[ED,GM,IT,KT,NJ],[EE,GT,KT,MV,NJ],[ED,GM,KT,MV,NJ],[GM,GT,KT,MV,OG],[BI,GM,GT,KT,MV],[BA,GM,GT,KT,OG],[BA,BI,GM,GT,KT],[GT,HN,IT,KT,NJ],[EK,GT,IT,KT],[EH,GM,IT,KT],[GT,IT,KT,MK,NZ],[GT,IT,KT,MO,NJ],[BK,GT,KT,MV,NJ],[GT,KT,MK,MV,NZ],[GT,KT,MO,MV,NJ],[BA,BK,GT,KT,NJ],[BA,BK,GT,NJ],[GT,IT,JG,KT,NJ],[BO,GT,IT,KT],[GT,IT,KV,MV,NJ],[GT,KT,KV,MV,NJ],[GT,KV,MV,NJ],[BA,GT,KT,KV,NJ],[CM,GT,IT,KV,NJ],[EF,EJ,IT,KT],[M,EF,IT,JP,KT],[M,EF,IT,KT,LQ],[M,IT,KT,LQ],[M,EF,GC,IT,KT],[M,EF,IT,KT,MV],[M,EF,KT,MV],[M,BA,EF,KT],[M,CM,EF,IT,KT],[GT,IT,KT,MM,NJ],[GT,KT,MM,MV,NJ],[M,BI,GT,KT,MV],[M,BA,BI,GT,KT],[CP,GT,IT,KT,NJ],[M,HO,IT,KT,NJ],[M,GT,IT,JE,KT],[BI,BO,GT,IT,KT],[EF,GT,LQ,MV,NJ],[EH,IT,KT,LQ,NJ],[GT,IT,LQ,MV,NJ],[GT,KT,LQ,MV,NJ],[GT,LQ,MV,NJ],[BA,GT,KT,LQ,NJ],[CM,GT,IT,LQ,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_1 : LevelN true n40_T 4 n40_d4_1 :=
  levelStep_fast (nl := 33) (nx := n40_x3) (hintWords 128 73 [0x2448000203049524180153f7c5450a0254a9514245250e9df9c2a1ce077c74a9d50a001232709000048a12384890c060008102041957a28a8906084810695024,0x2c564a4b58b1214b1854a8c183200c570e5022b255c81454a8202063c68b121952a2850a2a2850a8404a822a060c02a54101183020c0410c181e6018f4a94c20,0x23b32519733a340abc08122a216885cf9d34a8c2a5620e2a540848624acd2d08587440c1810295b2530d1a87301064b012a38c0330ab68c315952504912]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_d4_2 := [[EF,GT,KB,KT,NJ],[EF,GC,GT,MV,NJ],[GK,GT,IT,KT,NJ],[EB,GT,KT,MV,NJ],[GK,GT,KT,MV,NJ],[EF,GI,KT,MV,NJ],[ED,EF,KT,MV,NJ],[EF,GT,KT,MK,MV],[X,EF,GT,KT,MV],[EV,GT,IT,KT,NJ],[EF,EK,GT,IT,KT],[GQ,IT,KT,MV,NJ],[EH,IT,KT,MV,NJ],[GT,IT,KT,MK,OG],[EL,GT,KT,MV,NJ],[GT,GZ,KT,MV,NJ],[GQ,KT,MV,NJ],[EH,GT,KT,MV,NJ],[EH,KT,MV,NJ],[GT,KT,MK,MV,OG],[GT,HI,KT,MV,NJ],[BI,GT,KT,MK,MV],[X,BI,GT,KT,MV],[GT,KT,MV,NC,NJ],[GT,GX,KT,MV,NJ],[BA,GQ,KT,NJ],[BA,EH,GT,KT,NJ],[BA,EH,KT,NJ],[BA,GT,HI,KT,NJ],[GT,IT,KT,LR,NJ],[AW,GT,IT,KT,NJ],[CU,IT,KT,MC,NJ],[EH,IT,JR,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l4_2 : LevelN true n40_T 4 n40_d4_2 :=
  levelStep_fast (nl := 33) (nx := n40_x3) (hintWords 128 73 [0x205cb872e40fd320404890c5e443b1001c7531d4c70e2a38aae5cf87159a5473e7a547335e48385a4269155cbc14ca230600014004f1c0064e081c38401259c8,0x12020604c274880abf]) n40_cfg n40_l3 n40_len3 rfl (by decide +kernel)
def n40_d4 : List (List Nat) := (n40_d4_0 ++ (n40_d4_1 ++ n40_d4_2))
theorem n40_l4 : LevelN true n40_T 4 n40_d4 := (LevelN_append n40_l4_0 (LevelN_append n40_l4_1 n40_l4_2))
def n40_x4 := toC16 n40_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len4 : 161 = n40_d4.length := by decide +kernel
def n40_d5_0 := [[GT,IT,KT,MI,NJ],[EF,GT,IT,KT,NJ],[GT,KT,MV,NJ],[BI,GT,IT,KT,NJ],[BG,GT,IT,KT,NJ],[GT,IT,KC,KT,NJ],[GT,IT,KJ,KN,KT,NJ],[GT,IT,KJ,KT,NJ,OG],[T,GT,IT,KJ,KT,NJ],[BI,GT,IT,KJ,KT,NJ],[GT,IT,KT,LA,NJ],[GT,IT,JO,KT,NJ],[BZ,GT,IT,KN,KT,NJ],[BZ,GT,IT,KT,NJ,OG],[T,BZ,GT,IT,KT,NJ],[BI,BZ,GT,IT,KT,NJ],[GT,KA,KT,NJ],[EN,GT,IT,KT,NJ],[EF,FY,IT,KT,NJ],[FY,GT,IT,KT,NJ,OD],[CZ,FY,GT,IT,KT,NJ],[IT,KT,MI,NJ,NZ],[M,IT,KT,MI,NJ],[GT,IT,KT,MI,MV,NJ],[GT,KT,MI,MV,NJ],[BA,GT,KT,MI,NJ],[CW,GT,IT,KT,MI,NJ],[GT,IT,KT,MI,NJ,OD],[CZ,GT,IT,KT,MI,NJ],[GT,IT,KT,MI,NJ,OG],[BI,GT,IT,KT,MI,NJ],[GT,IT,KT,LY,MI,NJ],[GT,IT,KT,LY,NJ],[V,GT,IT,KT,MI,NJ],[AJ,GT,IT,KT,NJ],[GT,IT,KT,NL],[GT,IT,KT,LM,NJ],[GT,IT,KT,LM],[AQ,IT,KT,NJ,NZ],[AQ,GT,IT,KT,MV,NJ],[AQ,GT,KT,MV,NJ],[AQ,BA,GT,KT,NJ],[AQ,GT,IT,KT,NJ,OD],[AQ,CZ,GT,IT,KT,NJ],[AQ,GT,IT,KT,NJ,OG],[AQ,BI,GT,IT,KT,NJ],[GT,JN,KT,NJ],[GT,IT,KT,NS],[GT,HG,IT,KT,NJ],[GT,HG,IT,KT],[DY,GM,IT,KT,NJ],[DY,EF,IT,KT,NJ],[DY,GT,IT,KT,NJ,OD],[CZ,DY,GT,IT,KT,NJ],[GT,IT,KT,MF,NJ],[GM,GT,IT,KT,MV,NJ],[GM,GT,KT,MV,NJ],[BA,GM,GT,KT,NJ],[CM,GM,GT,IT,KT,NJ],[GM,GT,IT,KT,OG],[BI,GM,GT,IT,KT],[GT,IT,KT,MV,NJ,NZ],[GT,KT,MV,NJ,NZ],[BA,GT,KT,NJ,NZ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_0 : LevelN true n40_T 5 n40_d5_0 :=
  levelStep_fast (nl := 161) (nx := n40_x4) (hintZip n40_h 1121 (hintWords 32 102 [0xa51842000006064410886518e4480c6378cc300c4108c000008a5100607d0a400000110441471f88610842218481f84c100421094230880109a641042108441,0x310c2208c6528fff0000698001002600002208842100a3f93e108fe1094c00943f2fc22f903f08cc01047f08483f8c60e006000c2108823ffc190000108123,0x22108473fc5f20c8410c6320de130c031042321084000000180000042108421080000003f8fe527cc0017e0f8be02809f3005f19460f8fe318c83f8c6088020,0x273fa95f30006f9273423ffffc842208808022018069845f18423fe842ffc21ffc4410441090210846108424d3422ffcc010fe3f93e2f8002300e739c4211441,0x10842108c220847f1d04319803ffc2318423110611b9c10942e104a3ffc4108c41088222ffe116be108c9f104200fc2137d6bf93e94ffe4f91242266602493,0xfffffff1885f10ce2108421084218c67f8c34f8c7ff8c6600fff18862f8c430886218467114a5297e5fb7fffffe21084210842108471ffff1842109c61f84c1,0x17cbf227e44a528ca73ffa53f5a5334a52606524fe528ffd0422108ffd08fa9083000822108cfc44ffcc0088c002042c130dffff817c6210c2119fe31ffe3,0x6f19860186011844119585297e5f909f213e50b0256048c205816058421080000003000000501405014040107e02f8ca11147ff899f1047f28be328c5f1fc9f,0xa6013e11fc2117c200fca601ce73882109c21094a110421084a10b9ce70422738a52b84273be27109f213e41907f1fc6180601806018046321063ffc6420422,0x1832a060f8fff4a5697262921129ffd294a51c4f126e27ffe2508523e8723e8f8008223e84239f17c60198004068f18c63180c037fffffc5a704411084e10843,0x94fd7f5ac8b22dab8ad2b4fff5354d5aaaa840140fabff5288a6d6aafa90a47fe0087e5f80c0357ff7408318e0360c6108c6120c631ffff2842c733e56118c]) (hintWords 256 64 [0x605b585753605a5f5e5d5c5b5a524e1f595857514d565554535251504f4e4d4c4b4a49484746403e4544433d4241403f3e3d363c3b3a38353938373635343433,0x277b277a262626267379727833687776757467736f6b6663726e716a65627069616f6e48646d236c6b236a69236468332367666564212163216261215c595433,0x93926f4e91908f346e4d8e8d898788868c8b8a8988818087868534847f83828180147f147e7d7c7a502727])) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
def n40_d5_1 := [[CM,GT,IT,KT,NJ,NZ],[GT,IT,KN,KT,NZ],[BK,GT,IT,KT,NJ],[GT,IT,KT,KV,NJ],[M,EF,IT,KT],[M,GT,IT,KT,MV,NJ],[M,GT,KT,MV,NJ],[M,BA,GT,KT,NJ],[M,CM,GT,IT,KT,NJ],[M,BI,GT,IT,KT],[EF,GT,IT,JP,KT,NJ],[EF,GT,IT,KT,LQ,NJ],[GT,IT,KT,LQ,NJ],[EF,GC,GT,IT,KT,NJ],[EF,GT,IT,KT,MV,NJ],[EF,GT,KT,MV,NJ],[BA,EF,GT,KT,NJ],[CM,EF,GT,IT,KT,NJ],[EF,GT,IT,KN,KT],[T,EF,GT,IT,KT],[ED,GT,IT,KT,NJ],[GT,IT,KT,MV,NJ,OG],[BI,GT,IT,KT,MV,NJ],[GT,IT,KT,MK,NJ],[GI,GT,KT,MV,NJ],[ED,GT,KT,MV,NJ],[GT,KT,MV,NJ,OG],[BI,GT,KT,MV,NJ],[GT,KT,MK,MV,NJ],[X,GT,KT,MV,NJ],[BA,GT,KT,NJ,OG],[BA,BI,GT,KT,NJ],[GT,HO,IT,KT,NJ],[GT,IT,JE,KT,NJ],[EG,GT,IT,KT,NJ],[BL,GT,IT,KT,NJ],[GT,HR,IT,KT,NJ],[GT,IT,KT,LG,NJ],[GT,IT,KT,MC,NJ],[IT,KT,MC,NJ],[AT,IT,KT,NJ],[GT,KT,MP,NJ],[GQ,IT,KT,NJ],[EH,GT,IT,KT,NJ],[EH,IT,KT,NJ],[GT,GW,IT,KT,NJ],[GT,IW,KT,NJ],[BI,GT,HI,IT,KT,NJ],[GT,HI,IT,KT,NJ],[BI,GA,GT,IT,KT,NJ],[BI,GT,IT,JH,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l5_1 : LevelN true n40_T 5 n40_d5_1 :=
  levelStep_fast (nl := 161) (nx := n40_x4) (hintZip n40_h 1104 (hintWords 32 102 [0x3e1ffc3f0fc27108421084217c42194232944201806ffffff846110845295bffffff840211b442114610980030821134bf2b4a56b5ad18dad1344d17c2102841,0xc10fff0fb0bf08c2324063ffe1ff9502f93e017c1f5fd694a53f47ea9227e94a4c9fa7eafa7ea42108fa91f001042211ffa10847fff00044f980047ffffffff,0x11ff9ce847c00f909ffffff229451c7e117c20093e6000c3ffc251c7e11043f1d0ef10fe338ce1080c037fffffff866185f8441388e109ca31ffe1105840871f,0x4130401080010842739ce7394a3194a228845ffca519ce319ce21886318ce318c431947f27fe107c273fd695a4e74a49ff92ab8c7f18c62689bff39e31fa90a,0x3fffa95f0210631000027e84000047fe852008220c8000631fc7430c6318063000601f403f84411947230c0330006198062fc80300cffffe00ffe100421184a1,0x15f5029f50000510c65215f401400000057fe0e994627fff47d1ffa88a24a5ff93e42180032948ffd0a500c032bea22944511effabe857d4857fe407fff00008,0x2120c6330de31824018003f8c2208e60094230882608020f84240042122c8b27fff2748f5a7ff4ca44900d232e8b92d6b27d7f4afeb4afe4fbcc033dea78000,0x3f0fc7478c6318de0019e0000007800008822ffea0088230fc240802008fe100421294120480007fe331860000600181210422880a10fc01184c1207e100401,0x6a50cc0000001a943000002108420f04c0c7fc0c84f909f10c4210c42108421083a08c7ad0c810907fd0fe10fc84f909f0882310425004262103a08c2109024,0x2120425294a7296e5b9ff7ffeff284a509c3f0dc3f094fff84a5087e5087e1387e1b8c2129421107e130401084a5294bf2fddffffff10842108421084218003,0x30c6380c630b5bff844109061094220802608461f842180c6d10465294a00000030000014a52908420000010812846110481004c5]) (hintWords 256 64 [0x6db2b1b0afae9eadac9d9ca7a6535495aba3aaa99aa8a7a2522d992da62da151a598972da0a496a3a22ba1a02b9f549e9d2b9c9b9a999897969392248f249594,0xba90b6cac9c8a6875759c7c6c5c4c386721fb9857156c2b6b855c1c08dc0bfbe1f83708bbda3b234bca25cb134bbbaa1b9b8b7b6b459b0afaca0b5aeb49fb333,0xcfc779cec5bf8cadd3cdc48c7844332f2fcc2fc3be2f3232321ad21a1a1a421a7e5ed177754b4ad0aaa9a789735ccfcecdcc885ac9bbcbc8c6])) n40_cfg n40_l4 n40_len4 rfl (by decide +kernel)
def n40_d5 : List (List Nat) := (n40_d5_0 ++ n40_d5_1)
theorem n40_l5 : LevelN true n40_T 5 n40_d5 := (LevelN_append n40_l5_0 n40_l5_1)
def n40_x5 := toC16 n40_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len5 : 115 = n40_d5.length := by decide +kernel
def n40_d6 := [[GT,IT,KJ,KT,NJ],[BZ,GT,IT,KT,NJ],[FY,GT,IT,KT,NJ],[GT,IT,KT,MI,NJ],[AQ,GT,IT,KT,NJ],[DY,GT,IT,KT,NJ],[GM,GT,IT,KT,NJ],[GT,IT,KT,NJ,NZ],[M,GT,IT,KT,NJ],[EF,GT,IT,KT,NJ],[GT,IT,KT,MV,NJ],[GT,KT,MV,NJ],[BA,GT,KT,NJ],[CM,GT,IT,KT,NJ],[GT,IT,KT,NJ,OD],[CZ,GT,IT,KT,NJ],[GT,IT,KN,KT,NJ],[GT,IT,KT,NJ,OG],[T,GT,IT,KT,NJ],[BI,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6 : LevelN true n40_T 6 n40_d6 :=
  levelStep_fast (nl := 115) (nx := n40_x5) (hintZip n40_h 1037 (hintWords 32 102 [0x3ffffc0000006000001084210842008000001f00005000040001f000000004007ffff80250003f0003f0002400000000c0000000002208822088060802000040,0x3e4f904217e7f983e608026993f3ffe61f8be1110812044220841104442109ffffe427c84ffc4210842108441084210be2108a210882118c21005f0084210842,0x221044117fe42143f29084088423189f007e0210c1f903f27c9fcff24fe7ffc8842f8844108421084210bff10842f944210be2118401004210842f84bf287ff,0x3ffa97e12844228841f8be11044117c65f9463e147fff3ffe086211442f88421084210be2190421fc4219840180421884221084fffff213e427fe1107e220844,0x3e409a20083e6094a1f94a5294bf2ffffffffff9442108421085f10842108a21104217c421184010042108421085f29425090a5294bf280a608026a96a5afff5,0x800140007c1f27c803000030000300000000630006003fffffe0000001009ff90c0000003007f297e31c4a3ffe3ffc7e5108a110fe1107e20882210864ffc3f,0x3fff800001084200000180000000fffff2108400000f8000280003001f000020001f0001f27c9ffffe4ffc86318df318c63181f07fe4f90c637fffffc00f93ff,0x821f7ffe8ca51980000003018000006528fffffc00000c0190001fc001800010003f80030181f0000001005294a000000000c0000c00001f0000000805294bf,0xa52140533c0533caf2bc9f7ffeff97e5114a5f9445294a5f949ff91fffbc83294a42fc83294a3e946427484e806621bbf200861fc65f9464210841fc8227c9f,0x7f297e327fe497ff221065294d200c1f30c5ff8fff10ca4294a529685a10942129f294a529084253ffa14a5214a6316802fc0529a82294bf288a5294bf294a5,0x5214a520c7228c9f97ff2]) (hintWords 256 64 [0x653469681f671f1f1f66656463621f6133605f5e5d5c5b5a59585756335554535251504f4e4d4c4b4a49484717461717174544434241403f3e3d3c3b3a393837,0x35908f8e8d8279716b8c8b5b4b8a89888178706a875a4a86858483828177664580557f7e7d7c2d2d7b7a2d79782d7749767574737271703459486f6e6d6c6b6a,0x7c6f6051423ca5a455a3a286413ba1a036918d889f9e9d6e5f50403a369c85749b9a993f39685e4f4798979695675d4e46847b736d9435939291837a726c5c4c,0x928e89])) n40_cfg n40_l5 n40_len5 rfl (by decide +kernel)
def n40_x6 := toC16 n40_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len6 : 20 = n40_d6.length := by decide +kernel
def n40_d7 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l7 : LevelN true n40_T 7 n40_d7 :=
  levelStep_fast (nl := 20) (nx := n40_x6) (hintWords 128 73 [0x2345890e104821203f08f9e8478edd3970ddb3508d1984]) n40_cfg n40_l6 n40_len6 rfl (by decide +kernel)
def n40_x7 := toC16 n40_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len7 : 1 = n40_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 8 :=
  lowSearch n40_B n40_l7 (by decide +kernel)
def n41_T : Nat := 0x198019801980198
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n41_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s1 : SliceProp true n41_R n41_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n41_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s2 : SliceProp true n41_R n41_T (0xf0f,5,[0,1,3],false) :=
  mkSlice (w := 0) n41_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s3 : SliceProp true n41_R n41_T (0xf0f0,4,[3,0,1],true) :=
  mkSlice (w := 4) n41_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s4 : SliceProp true n41_R n41_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n41_B n3_B n3_L (by decide +kernel)
def n41_Z : List SliceD := [(0x5555,4,[2,3,1],false),(0x3333,4,[2,3,0],false),(0xf0f,5,[0,1,3],false),(0xf0f0,4,[3,0,1],true),(0xff,4,[0,1,2],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n41_s0
  · exact n41_s1
  · exact n41_s2
  · exact n41_s3
  · exact n41_s4
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[]),(4,[]),(0,[(1,1,2)]),(3,[(1,0,2)]),(2,[]),(1,[(2,0,2)]),(2,[(1,0,1)]),(3,[]),(1,[(1,0,2),(1,1,2)]),(0,[(1,0,2),(1,1,2)]),(4,[(1,1,2)]),(1,[(1,0,2)]),(4,[(1,0,2),(3,1,3)]),(4,[(1,0,2)]),(2,[(1,0,2)]),(1,[(1,1,2)]),(2,[(1,0,2),(3,1,3)]),(0,[(2,0,2),(2,1,2)]),(0,[(2,1,2)]),(0,[(1,1,2),(1,0,2)]),(0,[(2,1,2),(2,0,2)]),(2,[(0,0,1),(1,0,1)]),(2,[(1,0,1),(0,0,1)]),(2,[(0,0,1)]),(2,[(0,0,2)]),(2,[(1,1,2),(3,0,3)]),(3,[(1,0,1)]),(4,[(3,1,2)]),(4,[(1,1,2),(3,0,3)]),(1,[(1,1,2),(1,0,2)]),(3,[(3,0,1),(1,0,2)]),(3,[(1,0,2),(3,0,1)]),(3,[(3,0,1)]),(2,[(3,1,2)]),(2,[(2,0,1),(1,2,3)]),(2,[(3,0,1),(1,2,3)]),(2,[(3,0,1),(2,2,3)]),(2,[(2,0,1),(2,2,3)]),(2,[(2,0,1)]),(2,[(1,1,2)]),(3,[(1,0,1),(3,0,2)]),(2,[(2,0,2)]),(2,[(2,0,2),(3,0,2)]),(3,[(3,0,2)]),(2,[(0,1,2),(2,0,3)]),(2,[(1,1,2),(0,0,3)]),(1,[(2,1,2)]),(3,[(3,0,2),(1,0,1)]),(4,[(3,0,2)]),(2,[(0,0,2),(1,1,3)]),(2,[(3,0,1)]),(2,[(3,0,2)]),(2,[(0,1,2),(1,0,3)]),(2,[(2,1,2)])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[[],[0]],[3,4,7,8],[0,1,2,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [8,16,0x80,0x100]
def n41_QM : List Nat := [1,2,4,32,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 57 57 4095 4 12 4096 0x1001001001 0xffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [0,3,4,10,7,2,1,14,16,5,21,6,13,12,15,18,17,30,9,22,19,42,35,20,41,11,8,44,29,36,33]
def n41_d1 := [[MZ,NW],[NB,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l1 : LevelN true n41_T 1 n41_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n41_cfg (LevelN_nil true n41_T 0) rfl rfl (by decide +kernel)
def n41_x1 := toC16 n41_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len1 : 2 = n41_d1.length := by decide +kernel
def n41_d2 := [[S,NI,NW],[J,NI,NJ],[BP,KC,NW],[BP,KF,NJ],[KJ,LS,NU],[FU,KJ,NU],[EP,NI,NU],[NI,NJ,NU],[KJ,NI,NU],[KT,NI,NU],[NI,NU],[BG,KT,NU],[BP,KJ,NU],[EP,FW,NI],[EY,NI,NJ],[FI,MZ,NJ],[FV,KC,NJ],[BT,FV,NJ],[ER,KJ,NJ],[GT,NA,NZ],[BP,KE,NZ],[KJ,NA,NZ],[NA,NZ],[BR,KJ,OD],[DB,MI,NR],[CZ,HO,NN],[HO,NI,NN],[DB,HO,NN],[CW,DH,KT],[CW,DH,MI],[CW,NA,NZ],[CW,DH,NZ],[CW,DH],[DG,MI,NJ],[CZ,II,MB],[GT,ND,NQ],[GT,HA,IT],[DB,HM,HO],[O,DB,HO],[CH,GT,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l2 : LevelN true n41_T 2 n41_d2 :=
  levelStep_fast (nl := 2) (nx := n41_x1) (hintWords 64 85 [0x521520eb9e8c5cc596596e94e4ceb9]) n41_cfg n41_l1 n41_len1 rfl (by decide +kernel)
def n41_x2 := toC16 n41_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len2 : 40 = n41_d2.length := by decide +kernel
def n41_d3_0 := [[CW,IT,NJ,NZ],[KJ,NI,NJ,NW],[BP,KJ,NJ,NW],[KC,KJ,KT,NW],[S,KJ,KT,NW],[KF,KJ,KT,NJ],[J,KJ,KT,NJ],[EP,KJ,LS,NJ],[EP,FU,KJ,NJ],[EP,KJ,KT,NU],[KJ,KT,NJ,NU],[KJ,KT,NU],[EP,FW,KJ,KT],[EP,KJ,NI,NJ],[EP,KT,NI,NJ],[EP,NI,NJ],[BG,EP,KT,NJ],[BP,EP,KJ,NJ],[EW,KJ,KT,NJ],[EW,KJ,NI,NJ],[EW,KJ,NJ],[FI,NI,NJ,OF],[S,FI,NI,NJ],[FV,KJ,NJ],[BP,FI,KC,NJ],[BP,BT,FI,NJ],[FI,KJ,NF,NJ],[EY,KJ,KT,NJ],[FI,KJ,KX,NJ],[FX,KJ,KT,NJ],[FI,KI,KT,NJ],[BU,FI,KT,NJ],[FT,KJ,KT,NJ],[CW,KJ,NJ,NZ],[M,KJ,MV,OD],[S,GT,MV,OD],[CW,HO,KJ,NJ],[GT,KJ,MA,NJ],[HO,KJ,NJ,OD],[GT,JN,NJ,OF],[S,GT,JN,NJ],[CP,IT,KJ,NJ],[M,CM,KJ,OD],[CR,GT,IT,NJ],[M,IT,NI,OD],[NI,NJ,NZ,OD],[M,NI,NJ,OD],[KE,KJ,KT,NZ],[M,KJ,NI,OD],[M,NI,OD],[M,BP,KJ,OD],[GT,KC,NI,OD],[S,GT,NI,OD],[BV,IT,KJ,KT],[BP,GT,KE,NJ],[M,Q,NI,NJ],[M,CZ,IT,NI],[GT,KJ,NA,NJ],[M,IT,NI,OF],[GT,NA,NJ],[BR,IT,KJ,NJ],[M,BP,BT,IT],[GT,JP,NI,NJ],[CW,ED,KJ,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_0 : LevelN true n41_T 3 n41_d3_0 :=
  levelStep_fast (nl := 40) (nx := n41_x2) (hintWords 128 73 [0x16ed34a9f1633a16385870f971c29494ede48932a48232e643a8e300c502062018cea1c07e60142820a3058b121c28301fbe7a05f017ae82bc72ecabc76e9c8b,0x1294078f9e3e60c9c5c61f163078b3f3470e187c616eb43ba2]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_d3_1 := [[BS,GT,IT,NJ],[GT,IT,MZ,NJ],[BW,GT,IT,KT],[S,GT,MQ,NJ],[GT,JP,LK,NJ],[GT,MV,NN,OD],[GT,JN,NJ,NR],[CM,CZ,GT,NN],[DB,GT,KT,NR],[DC,GT,KT,NN],[GT,MV,NN,OF],[GT,JN,NR],[CM,DB,GT,NN],[DD,GT,KT,NN],[CW,GT,HP,KT],[CW,GT,HP,MI],[CW,GT,HP],[CW,EW,GT,NJ],[BZ,EG,MV,NJ],[BZ,HO,NI,NJ],[BZ,CZ,HO,NJ],[CW,IL,KT,NZ],[CY,IT,KT,NZ],[DH,IT,KT,MI],[M,CW,CZ,KT],[CW,KG,KT,NJ],[CW,GT,IL,NZ],[CW,DB,GT,NJ],[CY,GT,IT,NZ],[GT,IT,MA,NZ],[AB,IT,MV,OD],[GT,MV,NT,OD],[CW,IL,MI,NZ],[V,CW,IT,NZ],[CW,IT,NQ,NZ],[CW,IT,IZ,NZ],[CW,IL,NZ],[CW,IQ,NJ,NZ],[CW,DB,NJ,NZ],[CY,IT,MI,NZ],[CY,IT,NZ],[DH,IT,MI,NZ],[DH,IT,MI],[GT,MM,NJ,OD],[GT,MM,MV,OD],[M,EG,MV,OD],[CX,IT,NJ,NZ],[GP,MV,NJ,OF],[F,EG,MV,NJ],[AB,MV,OD],[AF,GT,MV,OD],[V,IT,MC,NZ],[GI,GT,ML,NJ],[GT,ML,MV,NZ],[CZ,IT,MB,MI],[V,IT,MB,NJ],[M,IT,MI,OC],[M,CZ,II,MI],[M,CW,CZ,MI],[M,CW,IT,OD],[M,CW,CZ,IT],[M,CW,CZ],[M,IT,MA,NJ],[CZ,GT,IT,MM]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_1 : LevelN true n41_T 3 n41_d3_1 :=
  levelStep_fast (nl := 40) (nx := n41_x2) (hintWords 256 64 [0x5b3283791c82820c0c0c595620202058140b0b59580b4f20570b0b320b20562b26210b1413144c5555552b52135307190c791c547c0c167b7951521c7a0c7948,0x590f140b14165617215b0b]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_d3_2 := [[GI,JP,MV,NJ],[GT,IT,LY,NQ],[CW,KG,MI,NJ],[CW,HR,MI,NJ],[V,CW,CZ,GT],[CW,GT,ND,NJ],[CW,GT,IX,NJ],[CT,GT,IT,NQ],[CW,CZ,GT,NQ],[H,GT,IT,IZ],[CW,IT,KK,NJ],[CW,GT,NA,NJ],[CW,GT,KG,NJ],[CW,KG,NJ],[CW,HR,IT,NJ],[CW,GT,HR,NJ],[V,HR,IT,MI],[H,GT,ND,NJ],[M,HE,KT,OD],[DB,GT,HO,NJ],[GP,JN,NJ,OD],[DB,HO,IT,NJ],[DB,HO,NJ,NZ],[DB,HO,NJ],[GT,JL,JN,OD],[O,HO,IT,NZ],[GT,GV,JN,NJ],[M,HO,IT,OD],[M,CZ,HO,IT],[GT,HO,ND,NJ],[GT,HM,IT,OB],[DD,GT,HO,NJ],[O,DT,GT,IT],[GT,JN,JP,NJ],[GT,HN,NH,NJ],[GT,HN,IT,OD],[CP,GT,IT,OD],[CP,CZ,GT,IT],[CW,KG,NG,NJ],[DG,GT,KT,NJ],[GT,IT,KQ,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l3_2 : LevelN true n41_T 3 n41_d3_2 :=
  levelStep_fast (nl := 40) (nx := n41_x2) (hintWords 256 64 [0x5a140c1c880f0f88170b165f860c5f5e0b5420021c17165c14140b5785855c255c140f0f5c25]) n41_cfg n41_l2 n41_len2 rfl (by decide +kernel)
def n41_d3 : List (List Nat) := (n41_d3_0 ++ (n41_d3_1 ++ n41_d3_2))
theorem n41_l3 : LevelN true n41_T 3 n41_d3 := (LevelN_append n41_l3_0 (LevelN_append n41_l3_1 n41_l3_2))
def n41_x3 := toC16 n41_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len3 : 169 = n41_d3.length := by decide +kernel
def n41_d4_0 := [[GT,KJ,KT,NJ,OD],[GT,IT,KJ,NI,NJ],[GT,IT,KT,NJ,OF],[S,GT,IT,KT,NJ],[GT,MV,NJ,OD],[CW,GT,IT,NJ],[GT,IT,MI,NJ,OD],[DB,GT,IT,KT,NJ],[KJ,KT,NJ,NW],[EP,KJ,KT,NJ],[FI,KJ,KT,NI,NJ],[FI,KJ,NI,NJ],[BG,FI,KJ,KT,NJ],[BP,FI,KJ,NJ],[FI,KC,KJ,KT,NJ],[FI,KJ,KT,NJ,OF],[S,FI,KJ,KT,NJ],[BT,FI,KJ,KT,NJ],[FI,KJ,KT,NJ,OG],[BI,FI,KJ,KT,NJ],[EZ,GT,IT,KT,NJ],[DC,FI,GT,KT,NJ],[FT,GT,IT,KT,NJ],[CW,GT,KJ,KT,NJ],[GT,KJ,MV,NJ,OD],[GI,IT,KJ,MV,NJ],[CW,GT,IT,KJ,NJ],[CW,GT,KJ,MI,NJ],[CW,GT,KJ,NJ],[GT,KJ,MI,NJ,OD],[M,IT,KJ,MV,NJ],[GT,IT,MI,NJ,OF],[S,GT,IT,MI,NJ],[GT,HO,IT,KJ,NJ],[GT,JN,KJ,NJ],[CM,IT,KJ,NJ,NZ],[M,CM,IT,KJ,NJ],[CM,GT,KJ,NJ,OD],[CM,GT,IT,NJ,OF],[S,CM,GT,IT,NJ],[M,IT,KJ,KT,OD],[DB,GT,KJ,KT,NJ],[GT,IT,NI,NJ,NZ],[S,GT,IT,KT,NZ],[KJ,KT,NJ,NZ,OD],[M,KJ,KT,NJ,OD],[M,KJ,KT,OD],[GP,KJ,KT,NJ,OD],[DB,KJ,KT,NJ,NZ],[GT,KJ,NI,NJ,OD],[GT,NI,NJ,OD],[BP,GT,KJ,NJ,OD],[GT,KC,KJ,KT,OD],[S,GT,KJ,KT,OD],[GT,KE,KJ,KT,NJ],[M,Q,KJ,KT,NJ],[M,CZ,IT,KJ,KT],[M,IT,KJ,NI,NJ],[M,IT,NI,NJ],[M,BP,IT,KJ,NJ],[M,IT,KJ,KT,OF],[M,BT,IT,KJ,KT],[GT,JP,KJ,KT,NJ],[CZ,GT,IT,NI,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_0 : LevelN true n41_T 4 n41_d4_0 :=
  levelStep_fast (nl := 169) (nx := n41_x3) (hintWords 512 56 [0x251249047231147e442190882400000000001f8f87a3c1d8e82600030141e0e010e404020082804020180c0e0d03034180c710180e0a010081001000180005,0x164000a2c00000592c15ca4152b13c7a182a8fc004e2a014a218298f0003e29144043b2500802182800832490093c9c1801004744d260049046008609647,0x38040308040060c0101004040201414360e00014025b838040006000141e0f011681c0201028045d05000000e01008020e0102002012e0340c012dc0c1400,0x29ac426a109a4060502816220500010ce00000480a000199a0a008700426150000000653196c060585008c8138480804630317cc60101188060309074c260,0xe8063a23009ccd2028d804e2050a848e00509000de0034000da053645c0a02011ac0c5f070380c0603018d46706198180671004da6c009a60615018000a04,0x3ce20600c80ee0002800ec050a9b8e61501814ec6b0080630023a9c4e06a339944602]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4_1 := [[S,CZ,GT,IT,KT],[CW,GT,KJ,NI,NJ],[GT,IT,KC,NI,NJ],[GT,IT,NI,NJ,OF],[S,GT,IT,NI,NJ],[BT,GT,IT,NI,NJ],[BP,GT,IT,KC,NJ],[BP,GT,IT,NJ,OF],[S,BP,GT,IT,NJ],[BP,BT,GT,IT,NJ],[GT,IT,KJ,NF,NJ],[GT,IT,KC,KT,OF],[S,GT,IT,KT,OF],[DB,GT,KT,NJ,OF],[GT,IT,KJ,KX,NJ],[S,BT,GT,IT,KT],[S,GT,IT,KX,NJ],[S,GT,IT,KO,NJ],[GT,IT,KI,KT,NJ],[BU,GT,IT,KT,NJ],[GT,JH,KJ,KT,NJ],[GT,IT,KM,KT,NJ],[GT,IT,JV,KT,NJ],[GT,LK,NJ,OD],[GT,IT,LA,NJ,OD],[CZ,GT,IT,LA,NJ],[GT,IT,MI,NJ,NR],[CM,GT,IT,NJ,NN],[GT,IT,KT,NN,OD],[CZ,GT,IT,KT,NN],[GT,IT,KT,NN,OG],[BI,GT,IT,KT,NN],[GT,IT,KT,MI,NR],[GT,IT,MI,NR],[CM,GT,IT,NN],[GT,IT,KT,NN,OF],[DB,GT,IT,KT,NN],[GT,IT,KT,NN,OH],[BJ,GT,IT,KT,NN],[GT,HP,IT,KT,MI],[GT,HP,IT,MI],[CM,GT,IT,JO],[GT,HQ,KT,NJ,OD],[BZ,IT,MV,NJ,NZ],[BZ,CM,IT,NJ,NZ],[BZ,ED,IT,KT,NJ],[BZ,ED,IT,MV,NJ],[BZ,ED,IT,NJ],[BZ,GT,MV,NJ,OD],[BZ,HO,IT,NJ],[BZ,CM,CZ,GT,NJ],[BZ,EG,IT,KT,NJ],[BZ,HR,IT,KT,NJ],[GT,HS,IT,KT,NJ],[BZ,DC,GT,KT,NJ],[CK,GT,IT,KT,NJ],[BZ,HI,IT,KT,NJ],[V,GT,IT,KT,NZ],[CW,IT,KT,NJ,NZ],[GM,GT,KT,MV,OD],[M,GT,KT,MV,OD],[M,CW,IT,KT,NJ],[M,IT,KT,MI,OD],[M,CZ,IT,KT,MI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_1 : LevelN true n41_T 4 n41_d4_1 :=
  levelStep_fast (nl := 169) (nx := n41_x3) (hintWords 512 56 [0x3e49414073d80802020415400003d80802538f9d8a461851e4261c304240408289e81e1f3bc80db16279e81c018e1cc9c793603c1c018a87c020e3c0040212,0x9008040112808052d010941c0e02cb04c05028384c004104900003f4a82680094a000059383c2a00930180a030183018e2030081402050000058010080857,0x122c180d3f0a80d320f804020104006660100cc415300500c241e1c80c240d0e80c041e008a0040244a201c0e0705420270a85420870189d0c1242a0e5485,0x48a40422110a4446001083043379cce11c1d02000141d000101400002082615010124c8b02ca8381446a00260f46838048c0100a5b2801038041a]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4_2 := [[V,EF,GT,IT,KT],[GT,IT,KT,NJ,NQ],[H,GT,IT,KT,NJ],[CW,GT,IL,KT,NJ],[CW,CZ,GT,KT,NJ],[GT,KH,KT,MV,NJ],[CY,GT,IT,KT,NJ],[V,GT,IT,KT,OD],[GT,IT,KT,ME,NJ],[GT,IT,KT,MA,NJ],[GT,JP,KT,MV,NJ],[GK,GT,IT,KT,NJ],[V,CZ,GT,IT,KT],[GT,GX,IT,KT,NJ],[CW,GT,IT,NJ,NZ],[GM,GT,IT,MV,OD],[M,GT,IT,MV,OD],[DB,GT,IT,MI,NJ],[GT,IT,LY,MI,NZ],[V,GT,IT,MI,NZ],[GI,GT,MV,NJ,OD],[CW,IT,MI,NJ,NZ],[CW,IT,NJ,NZ],[GM,GT,MV,OD],[GT,MV,NJ,NZ,OD],[M,GT,MV,NJ,OD],[M,GT,MV,OD],[GP,GT,MV,NJ,OD],[GT,MV,NJ,OD,OF],[F,GT,MV,NJ,OD],[DB,IT,MI,NJ,NZ],[GT,MK,MV,OD],[V,IT,MI,NJ,NZ],[V,IT,MI,NZ],[GT,MP,MV,NJ,OD],[GT,ML,MV,NJ],[M,II,IT,MI,NJ],[M,CW,IT,MI,NJ],[M,CW,IT,NJ],[M,IT,MI,NJ,OD],[M,IT,MI,OD],[M,Q,GT,MV,NJ],[M,CZ,IT,MI],[M,V,IT,MI,NJ],[GT,HR,IT,MV,NJ],[CW,EF,GT,IT,NJ],[M,CZ,GT,IT,MV],[V,EF,GT,IT,MI],[GT,IT,MI,NJ,OC],[CZ,GT,II,MI,NJ],[GT,IT,MI,NJ,NQ],[H,GT,IT,MI,NJ],[CW,GT,IL,MI,NJ],[CW,CZ,GT,MI,NJ],[CW,GT,IT,LY,NJ],[V,CW,GT,IT,NJ],[CW,GT,HO,IT,NJ],[CT,CW,GT,IT,NJ],[CW,GT,IT,NJ,NQ],[H,CW,GT,IT,NJ],[CW,GT,IT,IZ,NJ],[CW,GT,IL,NJ],[CW,GT,IT,NJ,OD],[CW,CZ,GT,IT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_2 : LevelN true n41_T 4 n41_d4_2 :=
  levelStep_fast (nl := 169) (nx := n41_x3) (hintWords 512 56 [0x32830b6039f83278319f00d280e49808b411070400604038000603070b80004180280c03478bc0003000000f3b002441e1305239242e030000625098b85a10,0x619d480609030cd46a10582c16a652c194aa48582c160603004024fa781e0b4e83c169c4d8743a294d2643a10a0830180c7104000000850000940acd00010,0x20100582c20100801c00ab068181aaa068301a0c0ad4a9e9f05801527e15018b812542a0194706032a00d530302c16350842c03062942c160b030180d,0xb00b820155a084d421328140b57028140a1033ad81eb55a03c02231c8080402010096623590416202ab5645c070380c0758570b95a1e06d54060d082b1341d,0x5d0397a0f5983d780a05265762e03039740a175041eb2035881cb1168403a71062e0240f078387203900403ab003ad966b538ac80a105785546100a9c01812,0x131c1eb40303c1c0f07a741e93070398c0e629d01cc40783c1c9c0130d84c2032fc140e60a6d802e602f8042901028ba07012f53410072fc040e07af80429,0x381cb5]) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4_3 := [[CW,CZ,GT,NJ],[GT,IT,KG,MI,NJ],[GT,KH,MV,NJ],[CY,GT,IT,MI,NJ],[CY,GT,IT,NJ],[DB,GT,IT,MV,NJ],[GT,IT,LY,MI,OD],[V,GT,IT,MI,OD],[GT,IT,ME,MI,NJ],[GT,GV,IT,MI,NJ],[GT,IT,MA,MI,NJ],[GT,IT,MA,NJ],[GT,HR,IT,MI,NJ],[GT,JP,MV,NJ],[GK,GT,IT,MV,NJ],[V,CZ,GT,IT,MI],[GT,IT,MI,ND,NJ],[GT,MI,ND,NJ],[AB,IT,MV,NJ],[GT,GX,IT,MV,NJ],[GT,JD,KT,NJ,OD],[M,HE,IT,KT,NJ],[GT,IT,KT,NJ,OA],[N,GT,IT,KT,NJ],[GT,HE,KT,NJ,OD],[GM,GT,IT,KT,NM],[M,GT,IT,KT,NM],[DA,GT,IT,KT,NJ],[GT,KT,LF,NJ,OD],[AQ,IL,IT,KT,NZ],[M,BA,GT,KT,OD],[GT,HC,IT,KT,NJ],[AQ,IT,KG,KT,NJ],[GT,IT,KT,LE,NJ],[AU,GT,IT,KT,NJ],[DI,GT,IT,KT,NJ],[AQ,HR,IT,KT,NJ],[GT,HO,IT,NJ,NZ],[GT,JN,NJ,OD],[M,HO,IT,NJ],[CZ,GT,IT,JN,NJ],[GT,HO,IT,NI,NJ],[GT,HM,HO,IT,NJ],[GT,HO,IT,NJ,OB],[O,GT,HO,IT,NJ],[CE,GT,IT,JN,NJ],[GT,HO,IT,NJ,OD],[CZ,GT,HO,IT,NJ],[GT,HN,IT,NJ],[CM,GT,IT,KH,NJ],[CM,GT,KH,NJ],[CM,GM,GT,IT,OD],[CM,GT,IQ,NJ,NZ],[CM,DB,GT,IT,NJ],[CM,DB,GT,NJ,NZ],[CM,DB,GT,NJ],[CP,GT,IT,NJ],[CM,GT,IT,IU,NJ],[M,CM,GT,IT,OD],[M,CM,CZ,GT,IT],[CM,GT,IT,JP,NJ],[CM,EG,GT,IT,NJ],[CM,GT,HR,IT,NJ],[GT,IT,KG,NG,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_3 : LevelN true n41_T 4 n41_d4_3 :=
  levelStep_fast (nl := 169) (nx := n41_x3) (hintZip n41_h 312 (hintWords 32 102 [0x181f85846326c9ffffffd4a538e7394ff37ffffe8e7f9fe7fe8e8f8d6748d674d0c73a11f47ca6d7ce7ffc8008485318ccffcc6368ffd7dd775ce773bee77dc3,0xa41fff5ffca6814bff975a213ffffffffb5bf5fce52a3e13bce0303d3fabe1a02c11857f5d803e7cc302d26c07ec67d9ff94c631908fad08ffcdf5fd1f5103f,0x3e1f9597fddfffcfe1f94dfffca52fca6296f77fe94a53ffa52970fdef2fe9ff867f2c4a537ca5298d1f94a6f94b1294a777fe5facbfffff5ffc85f9ffff97ff,0x35fd3c34]) (hintWords 512 56 [0x46355a97c0ddeda379bc5dcc0cd713305ccb1032d97685525c5eca1a0cd7cbd64dc86365b81dd72c8175856f4d4b1785d4e182852a2f500bedf6462ad990c1,0x317061c6ab78c6d46edf1bcdd31215a0cc67b3aec316e0d1b8db6aa3707096a17f04d969361ae366bb5af435])) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4_4 := [[BQ,GT,IT,KH,NJ],[GT,KH,KT,NH,NJ],[GT,KH,NH,NJ],[BE,IT,KG,KT,NJ],[BQ,GT,KH,NJ],[CV,GT,IT,NJ],[DH,GT,IT,KT,NZ],[DH,GT,IT,KT],[DB,GT,KT,NJ,OD],[GT,IU,KT,NJ,OD],[GT,IT,KV,NJ,OD],[M,EG,IT,KT,NJ],[M,EG,IT,KT,OD],[GT,IT,MH,NJ,OD],[GP,IT,KT,NJ,OF],[GT,IT,KU,NJ,OD],[F,EG,IT,KT,NJ],[DC,GT,KT,NJ,OD],[GS,IT,KT,NJ,OD],[DD,GT,KT,NJ,NZ],[M,GV,IT,KT,NJ],[GT,GV,IT,MJ,NJ],[CL,GT,IT,IU,NJ],[CN,GT,IT,NJ],[M,GT,IT,KW,NJ],[M,EH,IT,KT,NJ],[GT,HT,IT,KT,NJ],[CG,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4_4 : LevelN true n41_T 4 n41_d4_4 :=
  levelStep_fast (nl := 169) (nx := n41_x3) (hintZip n41_h 90 (hintWords 32 102 [0x280028b4f8edf1b9c529865298dfd6ac3a7160fffff5ffec4fc5f5816003dea57fea53c4a17c058986529626f94a7633e5333ff318dff80c6]) (hintWords 512 56 [0x19e2af8a99507312a8c4a9838a3482886834b7e20693b])) n41_cfg n41_l3 n41_len3 rfl (by decide +kernel)
def n41_d4 : List (List Nat) := ((n41_d4_0 ++ n41_d4_1) ++ (n41_d4_2 ++ (n41_d4_3 ++ n41_d4_4)))
theorem n41_l4 : LevelN true n41_T 4 n41_d4 := (LevelN_append (LevelN_append n41_l4_0 n41_l4_1) (LevelN_append n41_l4_2 (LevelN_append n41_l4_3 n41_l4_4)))
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 284 = n41_d4.length := by decide +kernel
def n41_d5_0 := [[GT,IT,KJ,KT,NJ],[GT,IT,MI,NJ],[GT,IT,KT,NJ,NZ],[GT,IT,LW,NJ],[GT,IT,KT,NJ,NW],[FI,KJ,KT,NJ],[FI,GT,IT,KT,NJ,OG],[BI,FI,GT,IT,KT,NJ],[GT,IT,KJ,KT,MI,NJ],[GT,IT,KJ,MI,NJ],[CM,GT,IT,KJ,NJ],[GT,IT,KJ,KT,NJ,NZ],[GT,KJ,KT,NJ,OD],[M,IT,KJ,KT,NJ],[CZ,GT,IT,KJ,KT,NJ],[GT,IT,KJ,KT,NI,NJ],[GT,IT,KJ,NI,NJ],[GT,IT,NI,NJ],[BG,GT,IT,KJ,KT,NJ],[BP,GT,IT,KJ,NJ],[GT,IT,KC,KJ,KT,NJ],[GT,IT,KJ,KT,NJ,OF],[GT,IT,KT,NJ,OF],[S,GT,IT,KJ,KT,NJ],[S,GT,IT,KT,NJ],[BT,GT,IT,KJ,KT,NJ],[GT,IT,KJ,KT,NJ,OG],[BI,GT,IT,KJ,KT,NJ],[GT,IT,LA,NJ],[GT,IT,KT,NJ,NN],[GT,IT,KT,NN],[GT,HP,IT,KT],[BZ,IT,KT,NJ,NZ],[BZ,GT,IT,KT,MV,NJ],[BZ,GT,IT,MV,NJ],[BZ,CM,GT,IT,NJ],[BZ,GT,IT,KT,NJ,OD],[BZ,CZ,GT,IT,KT,NJ],[BZ,GT,IT,KT,NJ,OG],[BI,BZ,GT,IT,KT,NJ],[GT,IT,KT,MI,NJ,NZ],[GT,KT,MV,NJ,OD],[M,IT,KT,MI,NJ],[CZ,GT,IT,KT,MV,NJ],[CW,GT,IT,KT,NJ],[GM,GT,IT,KT,MV,NJ],[GT,IT,KT,MI,NJ,OD],[M,GT,IT,KT,MV,NJ],[CZ,GT,IT,KT,MI,NJ],[V,GT,IT,KT,NJ],[GT,IT,MI,NJ,NZ],[GT,MV,NJ,OD],[M,IT,MI,NJ],[CZ,GT,IT,MV,NJ],[GI,GT,IT,MV,NJ],[CW,GT,IT,MI,NJ],[CW,GT,IT,NJ],[GM,GT,IT,MV,NJ],[GT,IT,MI,NJ,OD],[M,GT,IT,MV,NJ],[CZ,GT,IT,MI,NJ],[GT,IT,LY,MI,NJ],[V,GT,IT,MI,NJ],[GT,HE,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_0 : LevelN true n41_T 5 n41_d5_0 :=
  levelStep_fast (nl := 284) (nx := n41_x4) (hintZip n41_h 1473 (hintWords 32 102 [0x2108420000000000000000000102409f0fc2f7c3e2008000001f8001f40c6841fe7f8ce319c0007c002000000002ffc4424a4397c81f8420003e00040100000,0xe038000010320906327c3207c8300be0f87e0ffc030107fffffffffffffffff8000f80000000007c00000641902108421084000000000000f840318c6108421,0x220004017c5ffafebffc00f83ff4fd3ff84220fc3f143ff0fc1ff8011ffe21f94bff842128425912441fe450ca52ffe48ffd04248e31fc9ffffffffc0007e40,0x631ffe7ffce3f8fff37fe61fc6737cdffffe494bfffffe637fffffce739be73124397ffff8bbf0fc2017c1f07c5ff8bf6fdbfffffffffc00f8000f802000001,0x3e318fe40800100420fffffffff2f8801083ff19064ffdeffffff4a7ff17ffffffffffc5fffe5fffc20f803ffffffffca5fff5ad17fa28ff2ffe5ffca43ffc83,0x19064ffffff87e1fbfefffc0000000000000006318fe7f9fe338c670001f00000000000000020fff17c41f83ff18fe41ffe2ffffffffffffffffffffffc84,0xc6098c6c7c01ffc809008619800085effffe0108000001fe03e00842108442108210882affd5ffa82a0a84a12bfffffeffbfff7ffef00000000000000000000,0x3e0f87e01805f20fea07c5fefc40f83ff02440f805faffff097e1294a6c14bf2e3f1297ff2942529484297f82943fc14dfffcc63042631bec31bff3188431863,0x21c48602101f17482a888c1b2a2123764001fffedbb5b7007c04200000002111042209625ac9522ea46556c087fffaeab5d44480be2190640400017c8307c02,0x620ffe101080f8be1ff7e2188881a01ffec1635be0180861987f1ffe2190640ad6bfd7fff83e0180861983f1e078fff1838f033fff828cbff8bff104e028003,0x11fffd1ffdbf6ffc00f80000000108584aac9f67febfb3ffffd9ffffecffd7f5fc0041064fffe7f9fffffd004000000200f83e01a37b47ffb1fffb1c06240000,0xbff97ffffc631949827ca3f8ffff8ce318cfffe31ffa3ff41ce31808407fff2fcc630cc6fb0df37c660988631bec08581e87ecffc212306cf858667cc8fd91f,0x2c637fe6ffcc618cc609be6318e71fc7fffd0841d07fafebffc1f07fe9fa6b5ffd8cfb3ff298cc37fe631986ffcc618cc6084c6ffcc631bff3ffe7ffcbff97e7,0x37b18d083ffe70109b2001f420681a103423ff1a3e83fd1f3a11f47fff4010022080fa10741ffffffff4290aefce7fa068fa000423ff403ffffffb2b0c6318df,0x1f8422ffc4004a4390c010003ffca4390c210846818d1fffc7ffffff]) (hintWords 1024 51 [0x3a5dc5a164580e97315855150530e96e5b4501304f1396a12c4d1301812c181284912047118181144410c1810442104400ed5b565550fc3e5643c0ec3a0e555,0x1716596f110505b0431e4781c43b0e5931d8751d0731c8711c06719861174575558b1b86d1b06b1a9851a067198655e0560ec6418c625f57a5b46017c5e1745c,0x626457e1d4482107f1ec830f06d62447208812007f6406c1d1881183a16d765dc5a1143a1e18f1ad7f0f9941cd8718d5a0e87e1f47c1ed8e1a8551e8531c986,0x4c23c8e235a92308b12c882087e648761283b1dd931e58018175654645f0590ec8522889220852047d1b98a124872143c2184017d746895c5ec58214842007c,0x392aca52a8a226c940f8a9290a829dbd6d9af299bc6d4a5291bf6b1556f827284a027c25278252749c26c256d9b52602525c251003b25895251af248910f9ac,0xbb788c52f4b8781df2d5de2ecc1300b72d01b761db2f8bd2f0b62cdc2140bb2e9d52e0b72d81b2d4b473cb2260b12c0af728972acad25892100a92b03b25491,0x20614a0556a0439e021e03d394e438dfe384e037cde1ccdd565f836df67d4d87ccd6354d434cd2344d07adea1accd330cb32858795e431c637156d314c02e4b2,0x101400ff3dc6b5fe1a160e1381ed70056340c806e1282619860fb858f93e0f73d8e637ccf31dc4154533d4f43ccf23c4f03bcee3b4de339c3150ec3adf93341a,0x1114410f43a29421003c0e8390da364cc3b228390ff3be27429097d0cb06c33420f93b8f81e0ea38c3388c3f8890539ce234cd23247315d5b8821f878ec])) n41_cfg n41_l4 n41_len4 rfl (by decide +kernel)
def n41_d5_1 := [[GT,IT,KT,NJ,NL],[AQ,IT,KT,NJ,NZ],[AQ,GT,IL,IT,KT,NJ],[AQ,GT,IT,KT,NJ,OD],[M,BA,GT,IT,KT,NJ],[AQ,CZ,GT,IT,KT,NJ],[GT,HO,IT,NJ],[CM,GM,GT,IT,NJ],[CM,GT,IT,NJ,NZ],[M,CM,GT,IT,NJ],[CM,EF,GT,IT,NJ],[CM,GT,IT,NJ,OD],[CM,CZ,GT,IT,NJ],[GT,IT,KG,KT,NJ],[GT,KH,KT,NJ],[CC,IT,KT,NJ],[GT,IT,MF,NJ],[GM,GT,IT,KT,OD],[GT,IT,KT,NJ,NZ,OD],[M,GT,IT,KT,NJ,OD],[M,GT,IT,KT,OD],[GP,GT,IT,KT,NJ,OD],[GT,IT,KT,NJ,NZ,OF],[F,GT,IT,KT,NJ,OD],[DB,GT,IT,KT,NJ,NZ],[DB,GT,IT,KT,NJ],[GT,IT,KT,NJ,NZ,OG],[GT,IT,KT,NJ,NZ,OI],[BK,GT,IT,KT,NJ,NZ],[GT,GV,IT,KT,NJ],[GT,IT,KV,NJ],[M,Q,GT,IT,KT,NJ],[M,CZ,GT,IT,KT],[M,GT,IT,KT,NJ,OG],[GT,HR,IT,KT,NJ],[DC,GT,IT,KT,NJ],[GT,HI,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l5_1 : LevelN true n41_T 5 n41_d5_1 :=
  levelStep_fast (nl := 284) (nx := n41_x4) (hintZip n41_h 796 (hintWords 32 102 [0x3e3f97ff2ffe53fcbff94842281f4081f07ec2f981f20c20f8169f83e0f87e41fc1f17ce107c000109ffc39f0081f8001f0020280a10f87e1ffe030000000000,0x225294bf36ca5f9770284bf294a4214bfd94a52ffff0fc3f0bdf18c4b12fff02409087e1087ff08fca589625084a5ffca5294df294a4293e5f97e7f9fffffcff,0x10044210bfffffffffc2108421084310fe3f084218963f2c7a1ef7f1276210c4310843f2fcbff87f525635afc35affff8962529431f86118fd9fffe24fc7ff,0x42f8c6318c000080000000000000004210821084210842108400000000000000000000421084210bfffffff0000200000000000000010002213e318fe408821,0x3ff4a6bf0884afffffffd294a53ffa529ffd210a5294a4294a52917fe0127ff083e0afc3f083e07a7e1ffc1ff895ffffff4a5294a7ff4a5210a5294a44210842,0x7f204000fffff84210c07c20804f8e1ffff840400327c1cfbfeffd3ffa295ffffe178000f8483193ff0084057ffffffe178040ffc1ffd7ff0fd3ffffff07d3f,0x14257ffffffff1085f0588080083ffd4affd4afa44a1294a5054a57c4afffe9dfc1f7ffe1f841f02063423ff47c6318c6000000000000000000420ffc0427c63,0x4280c400080084203007ff0885080e03ffc428c7ffef47d1f47ff8484084511043da8c1ff804f13fff081400844418c80ffc02]) (hintWords 1024 51 [0x12d2945c56e3b4792c4ad2a06d2906d2849e424952448c3e3c5228f5208ed1e2a9771691d4711744d0e8de368ac3f435164662e8d23345a315662d4522b8be2e,0xd02d0c89725b4f93d0d2584ed3a0d2554e2470de4646617768fa0dd342ad374a13617d334b05e0f5270c4314d4360d8368f4364d133175204c9314c12f4b85f,0x9d0ec86994869852f35c69359490ec95521421908698e5d7c4d451e491a15c5193345cd32d4c9514e12dc67184d2510e01983b50d420ed413465d7b4654b232,0xe51003b9451d889df414ad64d524d0e738cb81c540389fe1c151534389b6690f26d50d500f03b9ad4e5365e939022c94c99e6699a60505304b8fe948ca72062,0x154238b16a66e528af1388c54d37])) n41_cfg n41_l4 n41_len4 rfl (by decide +kernel)
def n41_d5 : List (List Nat) := (n41_d5_0 ++ n41_d5_1)
theorem n41_l5 : LevelN true n41_T 5 n41_d5 := (LevelN_append n41_l5_0 n41_l5_1)
def n41_x5 := toC16 n41_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len5 : 101 = n41_d5.length := by decide +kernel
def n41_d6 := [[FI,GT,IT,KT,NJ],[GT,IT,KJ,KT,NJ],[BZ,GT,IT,KT,NJ],[GT,IT,KT,MI,NJ],[GT,IT,MI,NJ],[AQ,GT,IT,KT,NJ],[CM,GT,IT,NJ],[GM,GT,IT,KT,NJ],[GT,IT,KT,NJ,NZ],[M,GT,IT,KT,NJ],[CZ,GT,IT,KT,NJ],[GT,IT,KT,NJ,OG],[BI,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l6 : LevelN true n41_T 6 n41_d6 :=
  levelStep_fast (nl := 101) (nx := n41_x5) (hintZip n41_h 698 (hintWords 32 102 [0x3e3ffc92ffc3ff87f20ffe10001ff83ff07e40ffc0108421003e1003ffffc210842108421000000000000000003e100040003e00008400000f8c000002000000,0x3e0ffc0421084210002001f07c1fc7f1f0fc3fc07ff08000f8000000000040000000f8800003ff0000021000003e300000f8000003f2fc85ffffff17c84fc87f,0x4000000000000040003e0003e400020003e00000000fe3ffffffffe3f8ffff83ff01084f83e010fe318c4319084190840001ffffff184631846420c832109f,0x42f885fffffff800000800000000000000040010800001f1800007c200001ff800000000f87e1fffff0ffe121084f9084213e42108427ffff908419080003e0,0x3ff00000003e007c0021000003e30000008000f8000000000007f2407f24050f8bff0ffff0fc5ffffe2fc3fffc0421084000800fc3e0fffff07fe0ffc0210842,0x318c0317fe221083213ffffc4210841088410ffa1ffc22f884217fbffffa1ffc21084821086210be21004217c4010b7f17c5fffc5fdffffd88000000000000,0x4410842108421108419082108442106427ffff8842208411085f104401085f10044210421084420882f8c2318c2317fe221083213e3]) (hintWords 512 56 [0x659959263639857e413017cbc5d2e16cb4595e95cac551c950a652289409e4e26930964a249208eab22aa486a7532b08caa222a084411f100343f0d0f87a3c,0x639acc2c22caa8888a4006dc0723306d12ed43bad0a8441a0902802e10d3e7f3f388f87b3d1e474dd3b9d8ead939b5ce27025351a66d689ad8042351a59a67,0x7fbe2029a49b10be531fa14dc644cba0fc75349788ea04da69329846a31047d3a1a0da63230ed2efb4aa51269248bd49e8f79bc9e28b77a05c2d8663a4f4d1,0x314c054204093a9c])) n41_cfg n41_l5 n41_len5 rfl (by decide +kernel)
def n41_x6 := toC16 n41_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len6 : 13 = n41_d6.length := by decide +kernel
def n41_d7 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l7 : LevelN true n41_T 7 n41_d7 :=
  levelStep_fast (nl := 13) (nx := n41_x6) (hintWords 128 73 [0x8a1e207873e74d7e1e5ca921e84283026077cf5e0790edd39]) n41_cfg n41_l6 n41_len6 rfl (by decide +kernel)
def n41_x7 := toC16 n41_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len7 : 1 = n41_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 8 :=
  lowSearch n41_B n41_l7 (by decide +kernel)
def n42_T : Nat := 0x198a9cc0198a9cc
def n42_R : List Nat := [0,1,2,3,4]
def n42_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,8,12),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x55555555,7,[2,4,3,1],false) :=
  mkSlice (w := 0) n42_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xaaaaaaaa,4,[1,2,3,4],false) :=
  mkSlice (w := 1) n42_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0x33333333,8,[3,2,0,4],false) :=
  mkSlice (w := 0) n42_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xf0f0f0f,7,[1,0,3,4],false) :=
  mkSlice (w := 0) n42_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s4 : SliceProp true n42_R n42_T (0xf0f0f0f0,8,[0,1,3,4],false) :=
  mkSlice (w := 4) n42_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s5 : SliceProp true n42_R n42_T (0xff00ff,5,[1,0,2,4],false) :=
  mkSlice (w := 0) n42_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s6 : SliceProp true n42_R n42_T (0xff00ff00,5,[4,1,2,0],true) :=
  mkSlice (w := 8) n42_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s7 : SliceProp true n42_R n42_T (0xffff,6,[0,1,2,3],false) :=
  mkSlice (w := 0) n42_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s8 : SliceProp true n42_R n42_T (0xffff0000,8,[0,1,2,3],false) :=
  mkSlice (w := 16) n42_B n41_B n41_L (by decide +kernel)
def n42_Z : List SliceD := [(0x55555555,7,[2,4,3,1],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,8,[3,2,0,4],false),(0xf0f0f0f,7,[1,0,3,4],false),(0xf0f0f0f0,8,[0,1,3,4],false),(0xff00ff,5,[1,0,2,4],false),(0xff00ff00,5,[4,1,2,0],true),(0xffff,6,[0,1,2,3],false),(0xffff0000,8,[0,1,2,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
  · exact n42_s4
  · exact n42_s5
  · exact n42_s6
  · exact n42_s7
  · exact n42_s8
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(5,[]),(7,[]),(0,[]),(6,[]),(3,[]),(8,[]),(2,[]),(4,[]),(3,[(3,1,2),(1,1,2)]),(2,[(2,0,2),(1,0,2)]),(8,[(3,0,3),(1,0,3)]),(7,[(3,0,3)]),(3,[(1,1,2)]),(2,[(1,0,2)]),(8,[(1,0,3)]),(4,[(1,0,2)]),(2,[(2,0,2)]),(4,[(3,0,2)]),(3,[(3,1,2)]),(8,[(3,0,3)]),(0,[(2,1,2)]),(0,[(1,1,2)]),(2,[(2,0,2),(2,3,4)]),(4,[(3,0,2),(2,3,4)]),(3,[(3,1,2),(2,3,4)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[2,3,6,7,8,11,13,15,19,20,23,24],[0,1,4,5,9,10,12,14,16,17,18,21,22,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [4,8,64,0x80,0x100,0x800,0x2000,0x8000,0x80000,0x100000,0x800000,0x1000000]
def n42_QM : List Nat := [1,2,16,32,0x200,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x200000,0x400000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 26 26 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [1,3,4,2,21,6,23,7,20,5,14,15,17,12,25,8,11,0,13,19,9,10,24,16,18,22]
def n42_d7 := [[EF,IT,KT,NJ,NZ,OL],[EF,GT,GY,IT,KT,NJ],[GT,GY,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l7 : LevelN true n42_T 7 n42_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [0x1505415602a0630210e4210e0210dc210dc210da810d4212108461021084810ad2b49084204210ad6b59084204210a92a529210842108881084210842108421,0x1ce021bdc37cdef7c84420884210842106b50d6b5ad6b5a884210421084210df37bdf21084396619765d81a842108415]) n42_cfg (LevelN_nil true n42_T 6) rfl rfl (by decide +kernel)
def n42_x7 := toC16 n42_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len7 : 3 = n42_d7.length := by decide +kernel
def n42_d8 := [[GT,IT,KT,NJ,NZ,OL],[EF,GT,IT,KT,NJ,OL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l8 : LevelN true n42_T 8 n42_d8 :=
  levelStep_fast (nl := 3) (nx := n42_x7) (hintWords 32 102 [0xd4a0823184b340512284f1886313847a1888679882791e478c647b5ed440a4410ad8108d7bdef738e4710ee7108e735ce7346318f431e86320c6318c6318c63,0x281a0693a4c3390694a5031886338c633a0c6318c631e86308c6318c631f05ba1826]) n42_cfg n42_l7 n42_len7 rfl (by decide +kernel)
def n42_x8 := toC16 n42_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len8 : 2 = n42_d8.length := by decide +kernel
def n42_d9 := [[GT,IT,KT,NJ,OL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l9 : LevelN true n42_T 9 n42_d9 :=
  levelStep_fast (nl := 2) (nx := n42_x8) (hintWords 32 102 [0xc6318c531505414c6318e739ce539ce530cc3d8f4328d0338ce3]) n42_cfg n42_l8 n42_len8 rfl (by decide +kernel)
def n42_x9 := toC16 n42_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len9 : 1 = n42_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 10 :=
  lowSearch n42_B n42_l9 (by decide +kernel)
def n43_T : Nat := 0x9a809a809a809a8
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n43_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0x3333,5,[0,2,3],false) :=
  mkSlice (w := 0) n43_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s2 : SliceProp true n43_R n43_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n43_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s3 : SliceProp true n43_R n43_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n43_B n34_B n34_L (by decide +kernel)
def n43_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0x3333,5,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[2,0,1],true)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n43_s0
  · exact n43_s1
  · exact n43_s2
  · exact n43_s3
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(3,[(1,0,1)]),(1,[(1,0,1)]),(3,[]),(1,[(2,0,1)]),(2,[(3,0,2)]),(2,[(1,0,2)]),(3,[(3,0,1)]),(3,[(3,0,1),(1,0,2)]),(1,[(2,0,1),(2,2,3)]),(3,[(1,0,2),(3,0,1)]),(2,[(1,1,2),(3,0,3)]),(1,[(0,0,2),(1,1,3)]),(1,[(3,0,2)]),(3,[(1,0,2)]),(1,[(1,1,2)]),(2,[(3,1,2)]),(1,[(3,1,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[]],[3,5,7,8,11],[0,1,2,4,6,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [8,32,0x80,0x100,0x800]
def n43_QM : List Nat := [1,2,4,16,64,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 22 22 2047 5 11 2048 0x100200400801 0x7fffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [0,2,1,7,9,18,3,11,12,8,21,6,17,15,14,10,13,16,19,20,5,4]
def n43_d2 := [[GI,LM,MV],[ED,LM,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l2 : LevelN true n43_T 2 n43_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [15]) n43_cfg (LevelN_nil true n43_T 1) rfl rfl (by decide +kernel)
def n43_x2 := toC16 n43_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len2 : 2 = n43_d2.length := by decide +kernel
def n43_d3 := [[AO,GT,MV,NJ],[AQ,GT,MV,NL],[AQ,GT,LM,MV],[GT,LM,MV,NJ],[GT,LM,MV],[AQ,GI,MV,NJ],[AQ,ED,MV,NJ],[BI,GM,GT,MV],[GT,LQ,MV,NJ],[GI,KT,NI,NJ],[GT,KT,MV,MW],[GT,GZ,KT,MV],[GA,GT,MV,NJ],[BI,GT,MK,MV]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3 : LevelN true n43_T 3 n43_d3 :=
  levelStep_fast (nl := 2) (nx := n43_x2) (hintWords 32 102 [0x4b2f6bd92e60129]) n43_cfg n43_l2 n43_len2 rfl (by decide +kernel)
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 14 = n43_d3.length := by decide +kernel
def n43_d4 := [[GT,IT,KT,LY,NJ],[AO,GT,IT,KT,NJ],[AQ,GT,IT,KT,NL],[AQ,GT,IT,KT,LM],[GT,IT,KT,LM,NJ],[GT,IT,KT,LM],[AQ,GT,MV,NJ],[AQ,BI,GT,IT,NJ],[GT,IT,KT,MF,NJ],[GM,GT,KT,MV,NJ],[BI,GM,GT,IT,KT],[GT,IT,KT,LQ,NJ],[EF,GT,KT,MV,NJ],[GI,GT,KT,MV,NJ],[GT,KT,MV,NI,NJ],[Y,GT,KT,MV,NJ],[ED,GT,KT,MV,NJ],[BI,GT,MV,NJ],[GT,KT,MK,MV,NJ],[AC,GT,KT,MV,NJ],[GA,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 14) (nx := n43_x3) (hintWords 64 85 [0x225138c10128d274000106259c8520018121887df6c100901e25e7427560102c230c71b69961758104000925a24d24b64b018297256242]) n43_cfg n43_l3 n43_len3 rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 21 = n43_d4.length := by decide +kernel
def n43_d5 := [[GT,IT,KT,MI,NJ],[AQ,GT,IT,KT,NJ],[GM,GT,IT,KT,NJ],[EF,GT,IT,KT,NJ],[GT,KT,MV,NJ],[BI,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5 : LevelN true n43_T 5 n43_d5 :=
  levelStep_fast (nl := 21) (nx := n43_x4) (hintWords 64 85 [0x20830800a10810910820a01c30c37c21c70820805de0010c30441dd00001c0082cb0020806da6471c7617082048201000087096080182081000142082082002,0x1c00009c054781d0000001c155506a0825e9492a2700000000100089249f9a592301c0000002494621c2]) n43_cfg n43_l4 n43_len4 rfl (by decide +kernel)
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 6 = n43_d5.length := by decide +kernel
def n43_d6 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l6 : LevelN true n43_T 6 n43_d6 :=
  levelStep_fast (nl := 6) (nx := n43_x5) (hintWords 32 102 [0x36038021084010e820c9cf805ec008421]) n43_cfg n43_l5 n43_len5 rfl (by decide +kernel)
def n43_x6 := toC16 n43_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len6 : 1 = n43_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 7 :=
  lowSearch n43_B n43_l6 (by decide +kernel)
def n44_T : Nat := 0x1616161616161616
def n44_R : List Nat := [0,1,2]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,16]
def n44_QM : List Nat := [1,8,32,64,0x80]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 0 31 3 5 32 0x421 0x7fff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := []
def n44_d1 := [[JX,MV],[GT,HU],[CJ,DJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l1 : LevelN true n44_T 1 n44_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n44_cfg (LevelN_nil true n44_T 0) rfl rfl (by decide +kernel)
def n44_x1 := toC16 n44_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len1 : 3 = n44_d1.length := by decide +kernel
def n44_d2 := [[GT,IT,KT],[GT,IT,LW],[CJ,IT,KT],[FI,KJ,KT],[AQ,KA,KT],[FI,KJ,LW],[GT,JX,MV],[GT,KA,MI],[JX,MV],[AK,KJ,KT],[CJ,HX,MV],[DJ,GT,IT],[DJ,GT,HX],[DJ,GT,MV],[KJ,MI,MV],[GI,IT,MI],[AQ,IT,JI]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l2 : LevelN true n44_T 2 n44_d2 :=
  levelStep_fast (nl := 3) (nx := n44_x1) (hintWords 16 128 [0x76c60220cd6cc]) n44_cfg n44_l1 n44_len1 rfl (by decide +kernel)
def n44_x2 := toC16 n44_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len2 : 17 = n44_d2.length := by decide +kernel
def n44_d3 := [[FI,GT,IT,KT],[GT,IT,KJ,KT],[AQ,GT,IT,KT],[AQ,FY,IT,KT],[FC,GT,IT,KT],[FI,GT,IT,LW],[GT,IT,JX,KT],[GT,IT,LW],[AK,GT,IT,KT],[CJ,HX,IT,KT],[CJ,GT,IT,KT],[CJ,IT,KT],[FI,GT,KJ,KT],[FI,KJ,KT],[AQ,GT,IT,MI],[GT,IT,MI,MV],[AQ,IT,KJ,KT],[GI,GT,IT,KT],[GT,IT,KT,NI],[BG,GT,IT,KT],[Y,GT,IT,KT],[GT,HE,IT,KT],[FP,GT,IT,KT],[AQ,BZ,IT,KT],[AQ,DY,GT,IT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3 : LevelN true n44_T 3 n44_d3 :=
  levelStep_fast (nl := 17) (nx := n44_x2) (hintWords 128 73 [0x1690420aa461e80092120588f1c00a4e1332505a340c6014d04816e5663a30182c66e563240410a00060e301]) n44_cfg n44_l2 n44_len2 rfl (by decide +kernel)
def n44_x3 := toC16 n44_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len3 : 25 = n44_d3.length := by decide +kernel
def n44_d4 := [[FI,GT,IT,KT],[GT,IT,KJ,KT],[AQ,GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4 : LevelN true n44_T 4 n44_d4 :=
  levelStep_fast (nl := 25) (nx := n44_x3) (hintWords 128 73 [0xf8607032e40d0ec252388320fc1325d61284e6c85ab336ca71af864e3835f0cdfbb6880fa82849b38d9c]) n44_cfg n44_l3 n44_len3 rfl (by decide +kernel)
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 3 = n44_d4.length := by decide +kernel
def n44_d5 := [[GT,IT,KT]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l5 : LevelN true n44_T 5 n44_d5 :=
  levelStep_fast (nl := 3) (nx := n44_x4) (hintWords 32 102 [0x8a1497088359420]) n44_cfg n44_l4 n44_len4 rfl (by decide +kernel)
def n44_x5 := toC16 n44_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len5 : 1 = n44_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 6 :=
  lowSearch n44_B n44_l5 (by decide +kernel)
def n45_T : Nat := 0x23c023c023c023c
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n45_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xaaaa,6,[1,2,3],false) :=
  mkSlice (w := 1) n45_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n45_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n45_B n1_B n1_L (by decide +kernel)
def n45_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,6,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
  · exact n45_s3
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(1,[(1,0,1)]),(1,[(1,0,2)]),(1,[(3,0,2)]),(1,[(1,1,2)]),(1,[(3,1,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[],[2,3,4,5,9],[0,1,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [4,8,16,32,0x200]
def n45_QM : List Nat := [1,2,64,0x80,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 9 9 2047 5 11 2048 0x100200400801 0x7fffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [3,0,1,2,4,5,6,7,8]
def n45_d6 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l6 : LevelN true n45_T 6 n45_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x827261512141330330230330130330]) n45_cfg (LevelN_nil true n45_T 5) rfl rfl (by decide +kernel)
def n45_x6 := toC16 n45_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len6 : 1 = n45_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 7 :=
  lowSearch n45_B n45_l6 (by decide +kernel)
def n46_T : Nat := 0xa89ca89ca89ca89c
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n46_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0x3333,4,[2,0,3],false) :=
  mkSlice (w := 0) n46_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xf0f0,4,[1,3,0],true) :=
  mkSlice (w := 4) n46_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0xff,4,[1,0,2],false) :=
  mkSlice (w := 0) n46_B n6_B n6_L (by decide +kernel)
def n46_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f0,4,[1,3,0],true),(0xff,4,[1,0,2],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
  · exact n46_s3
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(3,[]),(1,[(2,0,1)]),(3,[(3,1,2)]),(0,[(1,0,2)]),(2,[(1,0,1)]),(0,[(2,1,2)]),(1,[(2,0,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[[]],[2,3,4,7,11,13,15],[0,1,5,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [4,8,16,0x80,0x800,0x2000,0x8000]
def n46_QM : List Nat := [1,2,32,64,0x100,0x200,0x400,0x1000,0x4000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 10 10 511 7 9 512 0x40201008040201 0x7fffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [0,1,2,3,7,6,8,5,9,4]
def n46_d4 := [[GT,IT,JU,KT,NJ],[BP,GT,IT,KT,NJ],[GT,IT,KT,NJ,OF],[S,GT,IT,KT,NJ],[GT,IT,JN,KT,NJ],[GT,IT,KT,NJ,NS],[I,GT,IT,KT,NJ],[CM,DY,GT,IT,NJ],[GT,IT,KT,NZ,OD],[DB,GT,IT,KT,NJ],[T,GT,IT,KT,NZ],[GT,IT,KR,KT,NJ],[GT,HO,IT,KT,NJ],[GT,IT,KT,NJ,NP],[G,GT,IT,KT,NJ],[T,CM,GT,IT,NJ],[EG,GT,IT,KT,NJ],[GT,IT,KS,KT,NJ],[GT,GW,IT,KT,NJ],[GT,IT,IW,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4 : LevelN true n46_T 4 n46_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x18776200020011]) n46_cfg (LevelN_nil true n46_T 3) rfl rfl (by decide +kernel)
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 20 = n46_d4.length := by decide +kernel
def n46_d5 := [[GT,IT,KJ,KT,NJ],[DY,GT,IT,KT,NJ],[GT,IT,KT,NJ,NZ],[CM,GT,IT,KT,NJ],[GT,IT,KT,NJ,OD],[T,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5 : LevelN true n46_T 5 n46_d5 :=
  levelStep_fast (nl := 20) (nx := n46_x4) (hintWords 32 102 [0x380ece718862108e7d01801c8c6c842108a211e2e30882102ec0000300d683989821c860180000962128000080801c1e30004b708011b5835842a0004010000,0x2108d29c84744202108c58e8810e0042]) n46_cfg n46_l4 n46_len4 rfl (by decide +kernel)
def n46_x5 := toC16 n46_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len5 : 6 = n46_d5.length := by decide +kernel
def n46_d6 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l6 : LevelN true n46_T 6 n46_d6 :=
  levelStep_fast (nl := 6) (nx := n46_x5) (hintWords 16 128 [0x1f1332e2d11230c0b01020a0]) n46_cfg n46_l5 n46_len5 rfl (by decide +kernel)
def n46_x6 := toC16 n46_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len6 : 1 = n46_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 7 :=
  lowSearch n46_B n46_l6 (by decide +kernel)
def n47_T : Nat := 0x19a019a019a019a
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0x5555,4,[2,3,1],false) :=
  mkSlice (w := 0) n47_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s1 : SliceProp true n47_R n47_T (0x3333,6,[0,2,3],false) :=
  mkSlice (w := 0) n47_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s2 : SliceProp true n47_R n47_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n47_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s3 : SliceProp true n47_R n47_T (0xf0f0,4,[3,0,1],true) :=
  mkSlice (w := 4) n47_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s4 : SliceProp true n47_R n47_T (0xff,4,[0,1,2],false) :=
  mkSlice (w := 0) n47_B n6_B n6_L (by decide +kernel)
def n47_Z : List SliceD := [(0x5555,4,[2,3,1],false),(0x3333,6,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[3,0,1],true),(0xff,4,[0,1,2],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n47_s0
  · exact n47_s1
  · exact n47_s2
  · exact n47_s3
  · exact n47_s4
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[]),(2,[]),(3,[]),(4,[]),(1,[]),(1,[(1,0,2)]),(1,[(0,0,1)]),(1,[(0,0,1),(1,2,3)]),(1,[(1,0,1)]),(3,[(1,0,1)]),(1,[(1,0,1),(1,0,2)]),(1,[(1,0,2),(1,0,1)]),(3,[(3,0,1)]),(1,[(2,0,2),(1,0,1)]),(1,[(1,0,1),(2,1,2)]),(1,[(2,1,2),(1,0,1)]),(1,[(1,0,1),(3,2,3)]),(1,[(2,0,1)]),(1,[(1,0,2),(2,0,1)]),(0,[(2,1,2)]),(4,[(3,1,2)]),(3,[(3,0,2),(1,0,1)]),(2,[(1,0,1)]),(0,[(1,1,2)]),(3,[(1,0,2)]),(3,[(3,0,2)]),(1,[(2,0,1),(1,0,2)]),(1,[(2,0,1),(1,2,3)]),(1,[(3,0,1)]),(1,[(3,0,1),(1,2,3)]),(1,[(1,1,2),(3,0,1)]),(1,[(3,0,1),(1,1,2)]),(2,[(3,1,2)]),(1,[(0,0,2)]),(4,[(1,1,2)]),(1,[(0,0,2),(1,1,3)]),(1,[(0,0,2),(2,1,3)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(1,[(0,1,2)]),(1,[(0,1,2),(1,0,3)]),(1,[(0,1,2),(2,0,3)]),(2,[(3,0,1)]),(1,[(1,1,2)]),(1,[(1,1,2),(3,0,3)]),(1,[(1,1,2),(1,0,3)]),(1,[(2,1,2),(1,0,3)]),(1,[(2,1,2)]),(1,[(3,1,2),(1,0,3)]),(1,[(3,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[[]],[1,3,4,7,8],[0,2,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [2,8,16,0x80,0x100]
def n47_QM : List Nat := [1,4,32,64,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 52 52 2047 5 11 2048 0x100200400801 0x7fffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [2,3,4,5,6,7,11,34,22,39,42,45,40,14,19,41,10,30,35,49,24,8,51,26,1,9,18,31,50,46,15]
def n47_d3 := [[JB,JD,KT,NZ],[R,JD,KT,NZ],[CF,DC,GT,NJ],[BQ,GT,NH,NJ],[DD,GT,KR,NJ],[BN,GT,IT,NJ],[O,DC,GT,KT],[BU,FK,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l3 : LevelN true n47_T 3 n47_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [0xb5ed5]) n47_cfg (LevelN_nil true n47_T 2) rfl rfl (by decide +kernel)
def n47_x3 := toC16 n47_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len3 : 8 = n47_d3.length := by decide +kernel
def n47_d4 := [[V,GT,IT,KT,NZ],[T,IT,MI,NJ,NZ],[IT,KR,MI,NJ,NZ],[M,T,IT,MI,NJ],[V,EF,GT,IT,KT],[JD,KT,NJ,NZ],[GT,JB,JD,KT,NJ],[GT,JD,KT,NJ,OE],[R,GT,JD,KT,NJ],[CS,GT,JD,KT,NJ],[IT,KT,LO,NJ,NZ],[GT,IT,KT,NS,NZ],[EF,GT,IT,KT,NS],[DC,DY,GT,NJ],[GT,JT,KH,KT,NJ],[GT,KH,KT,NH,NJ],[GT,KH,NH,NJ],[BF,GT,KH,KT,NJ],[BQ,GT,KH,KT,NJ],[BQ,GT,KH,NJ],[EH,IT,KT,NJ,NZ],[DC,GT,KT,NJ,NZ],[GW,IT,KT,NJ,NZ],[GT,IT,KR,NJ,OI],[DD,GT,KT,NJ,NZ],[I,BK,GT,IT,NJ],[M,EH,IT,KT,NJ],[M,DC,GT,KT,NJ],[M,GW,IT,KT,NJ],[GG,GT,KT,MP,NJ],[GT,KT,MP,NE,NJ],[AA,GT,KT,MP,NJ],[EC,GT,KT,MP,NJ],[BY,DC,GT,KT,NJ],[DC,GT,HT,KT,NJ],[BU,DC,GT,KT,NJ],[DC,FK,GT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4 : LevelN true n47_T 4 n47_d4 :=
  levelStep_fast (nl := 8) (nx := n47_x3) (hintWords 64 85 [0x22e96122bd68a212c1690da6036963a2139138e7808488b096581581040df701b6b70409370568848b68820c259509c6f5604699598134093082d7450b383102,0x884eeeec4]) n47_cfg n47_l3 n47_len3 rfl (by decide +kernel)
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 37 = n47_d4.length := by decide +kernel
def n47_d5 := [[GT,IT,KT,NJ,NY],[GT,IT,KT,MI,NJ,NZ],[IT,KT,MI,NJ,NZ],[M,IT,KT,MI,NJ],[EF,GT,IT,KT,MI,NJ],[T,GT,IT,MI,NJ],[V,GT,IT,KT,NJ],[GT,JD,KT,NJ],[GT,IT,KT,NJ,NL],[AQ,IT,KT,NJ,NZ],[GT,IT,KT,NJ,NS],[DY,GT,IT,KT,NJ,NZ],[DY,EF,GT,IT,KT,NJ],[DY,GT,IT,NJ,OG],[GT,KH,KT,NJ],[GT,IT,MF,NJ],[EA,GT,IT,NJ],[GT,IT,KT,NJ,NZ,OG],[T,GT,IT,KT,NJ,NZ],[GT,IT,KR,KT,NJ,NZ],[GT,IT,KT,NJ,NZ,OI],[I,GT,IT,KT,NJ,NZ],[BK,GT,IT,KT,NJ,NZ],[M,GT,IT,KT,NJ,OG],[M,T,GT,IT,KT,NJ],[GT,IT,KT,MC,NJ],[IT,KT,MC,NJ],[AT,IT,KT,NJ],[GT,KT,MP,NJ],[EH,GT,IT,KT,NJ],[DC,GT,KT,NJ],[GT,GW,IT,KT,NJ],[GT,HI,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l5 : LevelN true n47_T 5 n47_d5 :=
  levelStep_fast (nl := 37) (nx := n47_x4) (hintZip n47_h 612 (hintWords 32 102 [0x3e108822087e00803f184420844668fed003def37cd301a008000000c108c2630cc60fc3f3001f37cc20883f18820000000842108724c93390e4000000000020,0x40ffc2100021f9be0180c0003ff000020882217c9f27c400000000002a0a9ffffeea0842a0000f800000000000000085ad685ff884100024d6880084021fc5f,0x7f108421000018000000000000318c6318c7fffffff80001800000000000010fc5f10800104610fc4100443f88220882208823f98210802008764d937b0ec40,0x14a18fe0f844100803fa7e0684020045f1182607c22ffc3f17fe5f87e2f80620fc011001f08040107e5f80c318c60000000000108421087e1080000084210c63,0x210842f0846318fffffc21084210846318c210fc2100000000000000030c6308423084210846318d4a528210a8211000208c01005445102a18c63084210854a,0x62e0820004021009ce106310b9c1083f008400800127fe4ffc21084423890747fe8f9c4211d075a0e210967fffffe8bff10801080021009de9042b8c6308423]) (hintWords 128 73 [0x4a9f260d8af5aace91529d2a2adbd09f3a6cd7f29a4b99225b66b2a4c84c963c68b121c282850407f01f9c7ce4a1d3a75ebc76e9cb86845bb520e1bb66a34634,0x60c1850])) n47_cfg n47_l4 n47_len4 rfl (by decide +kernel)
def n47_x5 := toC16 n47_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len5 : 33 = n47_d5.length := by decide +kernel
def n47_d6 := [[FY,GT,IT,KT,NJ],[GT,IT,KT,MI,NJ],[AQ,GT,IT,KT,NJ],[DY,GT,IT,KT,NJ],[GM,GT,IT,KT,NJ],[GT,IT,KT,NJ,NZ],[M,GT,IT,KT,NJ],[EF,GT,IT,KT,NJ],[GT,IT,KN,KT,NJ],[GT,IT,KT,NJ,OG],[T,GT,IT,KT,NJ],[BI,GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l6 : LevelN true n47_T 6 n47_d6 :=
  levelStep_fast (nl := 33) (nx := n47_x5) (hintZip n47_h 660 (hintWords 32 102 [0x421885f0884100010842101084211050088420ffe0ffc01084210002004010004210d6b5a8421a842000000000010000000060003e000020010000540000000,0x31087e0f8020004200441100c210fc21080002042188421104220882e739ce0884208000f8001000000000000060003e000040010800001f700000000010be2,0x65294a528c6318c001801ff83ff014a02940318c6318e431ca5294a400000300000000000006007c200001f10000010800001f90000000000843f086318c421,0x2310c4308c8318d8318ca318fff1a4694a4694a52948c00000000001f000000240028001000020000400009000000000000be1f8be1f8fff194a4294a428ca5,0x7f088420ad6b5842108c21104210846318c210bc2108481207e17842118c6308421087e1007e1f84017bdef18c6318c636318c6306000c6007c1f0300c00000,0x4010c21084211ce63084330847ff8c210fc219ce7310421084810866108401087e10042108842108211843f12c4210844110435ac6b088420fc401084010fff,0x184221042318c760884208c63184420dad6b04211084410856108401085f]) (hintWords 128 73 [0x2a4c8ce69d2a32e2c1a13e74d80e264b6f2a4c88f1a2bf7ad9ac4870a0c07ef9ebc76e9cb86ed9ab4])) n47_cfg n47_l5 n47_len5 rfl (by decide +kernel)
def n47_x6 := toC16 n47_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len6 : 12 = n47_d6.length := by decide +kernel
def n47_d7 := [[GT,IT,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l7 : LevelN true n47_T 7 n47_d7 :=
  levelStep_fast (nl := 12) (nx := n47_x6) (hintWords 64 85 [0xffef7c186186186186186efae78df6d74186186]) n47_cfg n47_l6 n47_len6 rfl (by decide +kernel)
def n47_x7 := toC16 n47_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len7 : 1 = n47_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 8 :=
  lowSearch n47_B n47_l7 (by decide +kernel)
def n48_T : Nat := 0x19ac98a019ac98a
def n48_R : List Nat := [0,1,2,3,4]
def n48_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,4,20)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x55555555,8,[3,2,1,4],false) :=
  mkSlice (w := 0) n48_B n37_B n37_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xaaaaaaaa,4,[3,4,2,1],true) :=
  mkSlice (w := 1) n48_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0x33333333,7,[4,0,3,2],false) :=
  mkSlice (w := 0) n48_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n48_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s4 : SliceProp true n48_R n48_T (0xf0f0f0f,6,[0,1,4,3],false) :=
  mkSlice (w := 0) n48_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s5 : SliceProp true n48_R n48_T (0xf0f0f0f0,7,[1,0,3,4],false) :=
  mkSlice (w := 4) n48_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s6 : SliceProp true n48_R n48_T (0xff00ff,5,[0,1,4,2],false) :=
  mkSlice (w := 0) n48_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s7 : SliceProp true n48_R n48_T (0xff00ff00,5,[4,0,2,1],true) :=
  mkSlice (w := 8) n48_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s8 : SliceProp true n48_R n48_T (0xffff,7,[1,0,3,2],false) :=
  mkSlice (w := 0) n48_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s9 : SliceProp true n48_R n48_T (0xffff0000,8,[0,1,2,3],false) :=
  mkSlice (w := 16) n48_B n47_B n47_L (by decide +kernel)
def n48_Z : List SliceD := [(0x55555555,8,[3,2,1,4],false),(0xaaaaaaaa,4,[3,4,2,1],true),(0x33333333,7,[4,0,3,2],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xf0f0f0f0,7,[1,0,3,4],false),(0xff00ff,5,[0,1,4,2],false),(0xff00ff00,5,[4,0,2,1],true),(0xffff,7,[1,0,3,2],false),(0xffff0000,8,[0,1,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
  · exact n48_s3
  · exact n48_s4
  · exact n48_s5
  · exact n48_s6
  · exact n48_s7
  · exact n48_s8
  · exact n48_s9
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[(0,0,1)]),(1,[]),(3,[]),(4,[]),(6,[]),(4,[(0,1,2)]),(4,[(2,1,2)]),(7,[]),(2,[]),(5,[]),(8,[]),(0,[]),(9,[]),(0,[(2,1,2)]),(2,[(1,2,3)]),(5,[(2,0,2)]),(0,[(2,1,2),(1,0,4)]),(8,[(3,0,3),(1,2,4)]),(9,[(3,1,2),(1,3,4)]),(2,[(2,2,3)]),(0,[(2,1,2),(2,0,4)]),(8,[(3,0,3),(2,2,4)]),(9,[(3,1,2),(2,3,4)]),(8,[(3,0,3)]),(9,[(3,1,2)]),(6,[(3,1,3)]),(4,[(3,1,3)]),(5,[(3,0,2)]),(0,[(2,1,2),(2,0,2)]),(4,[(0,1,3)]),(9,[(3,1,2),(3,1,3)]),(8,[(3,0,3),(3,0,2)]),(5,[(3,0,2),(2,3,4)]),(6,[(0,1,3)]),(4,[(3,1,3),(2,2,4)]),(0,[(1,0,2)]),(5,[(1,0,2)]),(8,[(1,0,2)]),(9,[(1,1,3)]),(0,[(2,0,2),(1,0,2)]),(5,[(3,0,2),(1,0,2)]),(8,[(3,0,2),(1,0,2)]),(9,[(3,1,3),(1,1,3)]),(0,[(1,0,2),(0,0,1)]),(5,[(1,1,2),(1,0,2)]),(4,[(1,1,3)]),(7,[(1,1,2)]),(0,[(0,0,1)]),(8,[(0,2,3),(1,1,4)]),(9,[(0,2,3),(1,0,4)]),(0,[(0,0,1),(1,0,2)]),(8,[(0,2,3)]),(9,[(0,2,3)]),(0,[(1,0,2),(0,1,4)]),(2,[(0,2,3)]),(8,[(1,0,2),(0,3,4)]),(9,[(1,1,3),(0,2,4)]),(0,[(2,0,2)]),(0,[(2,0,2),(2,1,4)]),(9,[(3,1,3),(2,2,4)]),(8,[(3,0,2),(2,3,4)]),(9,[(2,0,1),(0,3,4)]),(0,[(2,0,2),(2,3,4)]),(7,[(0,0,3)]),(9,[(3,1,3)]),(8,[(3,0,2)]),(2,[(3,2,3)]),(2,[(2,0,2)]),(2,[(1,0,2)]),(5,[(0,0,2)]),(0,[(2,0,2),(3,0,1)]),(0,[(3,0,1),(2,0,2)]),(0,[(3,0,1)]),(9,[(2,2,3)]),(8,[(3,2,3)]),(5,[(1,1,2)]),(2,[(0,2,3),(1,1,4)]),(5,[(1,1,2),(1,0,4)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(2,0,1),(2,2,4)]),(4,[(2,0,1),(1,2,4)]),(5,[(1,1,2),(3,0,4)]),(0,[(0,0,1),(1,2,4)]),(8,[(0,2,3),(1,0,4)]),(9,[(0,2,3),(1,1,4)]),(0,[(3,0,1),(1,2,4)]),(8,[(3,2,3),(1,0,4)]),(9,[(2,2,3),(1,1,4)]),(2,[(2,0,2),(0,3,4)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[]],[1,3,7,8,11,14,15,17,19,20,23,24],[0,2,4,5,6,9,10,12,13,16,18,21,22,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [2,8,0x80,0x100,0x800,0x4000,0x8000,0x20000,0x80000,0x100000,0x800000,0x1000000]
def n48_QM : List Nat := [1,4,16,32,64,0x200,0x400,0x1000,0x2000,0x10000,0x40000,0x200000,0x400000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 90 90 1048575 12 20 1048576 0x10000100001000010000100001000010000100001000010000100001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [4,3,7,8,2,26,25,9,11,10,12,32,1,27,46,65,54,45,66,35,34,36,57,48,49,76,14,19,47,64,67]
def n48_d5 := [[GT,IT,IY,JY,KT,NJ],[CU,IT,KT,MC,NJ,OM],[CU,IT,JA,KT,MC,NJ],[FL,GT,IT,IV,KT,NJ],[DO,GT,IT,IV,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5 : LevelN true n48_T 5 n48_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 128 73 [0x20a341ea0]) n48_cfg (LevelN_nil true n48_T 4) rfl rfl (by decide +kernel)
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 5 = n48_d5.length := by decide +kernel
def n48_d6 := [[CM,CZ,GT,IY,KT,NJ],[IT,KT,MC,NJ,OD,OL],[GT,IC,IT,IY,KT,NJ],[IT,KT,MC,NE,NJ,OL],[CU,IT,KT,MC,NJ,OL],[GT,IT,IV,IW,KT,NJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6 : LevelN true n48_T 6 n48_d6 :=
  levelStep_fast (nl := 5) (nx := n48_x5) (hintWords 128 73 [0x408811204481f8244890227d6912e62b982e08b82015c057ae08b572e5cb972e0610204081170408b561932890224064c993288c9f3264c9904841193280c82,0x3f0415fbf0a82f0205767d203300cc9f49830b8c58b1b6c022e5c1004c073e78302040b102c00ae02100819d36701020c0cf02040cc9d3420444801020810204,0x401413f7f6410504142a00c0abbf]) n48_cfg n48_l5 n48_len5 rfl (by decide +kernel)
def n48_x6 := toC16 n48_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len6 : 6 = n48_d6.length := by decide +kernel
def n48_d7 := [[GT,IT,KT,NJ,NP,OL],[GT,IT,JE,KT,NJ,OL],[CM,CZ,GT,KT,NJ,OL],[CZ,GT,KT,NJ,OD,OL],[GT,IT,KN,KT,NJ,OD,OL],[GT,IT,KS,KT,NJ,OD,OL],[CZ,GT,IC,IT,KT,NJ,OL],[CZ,GT,IT,IY,KT,NJ],[T,CZ,GT,IT,KT,NJ,OL],[IT,KT,MC,NJ,OL],[GT,IT,KT,MP,NJ,OL],[GT,IT,IW,KT,NJ,OL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7 : LevelN true n48_T 7 n48_d7 :=
  levelStep_fast (nl := 6) (nx := n48_x6) (hintZip n48_h 832 (hintWords 32 102 [0x37bd884a50842125221084217c4210821084401084210441108421084116b5ad1c471084210802168421084208421ffffff884210902f8842108210fc21d6b5a,0x44114a6294a5214853088769486f8000000210840100000480005000000001000020001bdef6000360004210800201c0007ffff8000f8001084200201f0001b,0x4228800003ffffc4210800003ffffc00000000880000000000000001f37cc5295a5298c5298dffffe6ffcc5295a52ffe6ffcdf198a5298ad29be6f98a4290a6,0x22010802114451085021015247e217e33fc45f17c4010222108421040000be0f83e2000020000010011a806407c42e08009827f07c021084000002003ffffc42,0xb0001f7801e003e0003e00000004800294842bcbd280000000d108a4294a5696df2ffe007fe000000000a0002203941f07c02f8be2144421084210bf1fc4e2,0x294402b7ff003ff00000080a0103e0f81e2e8802000621088210ac2f8be0100000000003d6b783c000000f9164f789e27800003eb5fdef7bfc42780007c00,0x8120424843e480010200000002409021fffff07fe0ffd04f911f0842181090b8300be317073e0084210043f08021086f9c6419f83f9fe4210fc211000010002,0x14affd444a7ff01042108120102109021248922084214824090211085ffffff10be1085a10ffe827c88fc88497c1f0248afa889f800280880004210802100422,0x17c5f084216844208524]) (hintWords 128 73 [0x468b69f3eb911f3e7571e3b76e9d386e953356ad5a334a987b2b6ad42a50a54aa54a53a8509cf9e3e78f1f3872d1f3c78e9c3854a962c54a142244912224080f,0x162bd8b17ebd7b162bd6ad5ab56ad52ad5a956a55ab529d3a74e9d3972eddebb2e54a9326447])) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_x7 := toC16 n48_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len7 : 12 = n48_d7.length := by decide +kernel
def n48_d8 := [[CM,GT,IT,KT,NJ,OL],[GT,IT,KT,NJ,OD,OL],[CZ,GT,IT,KT,NJ,OL],[GT,IT,KN,KT,NJ,OL],[T,GT,IT,KT,NJ,OL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l8 : LevelN true n48_T 8 n48_d8 :=
  levelStep_fast (nl := 12) (nx := n48_x7) (hintZip n48_h 387 (hintWords 32 102 [0x3f39a0531227310a73ad66318c7ffffe1084e109c210842318c7f18c63184e108421ffffffffff084270846318d2108541087e1087e10842109c2140421f8421,0x1fdebc16b02cd6d86318d29fbd4052bbd48063007e701da100fe345ac0b59004895f5093f17c5f18c55fd7e7a8447107f510be318c7f18fe31886318eb51ffff,0x2108021384290840a08407080210fe1f8021f004213842100c3f0841ffffe0e700108421020280fc3c08410e720f0740deb5e0fb40318c6318fe3183e36b463,0x2f8be10842708422087f2fcbe214821087fffffe217c2109c2197ff24842250422384410846108be10890108be108be0f8021]) (hintWords 128 73 [0x24ca952714a9326548912246590cda33697b23368d19e3c576e61c1753254c95325bf7aedd4a993252e60c17b85cc182e3468d1b6ed0d])) n48_cfg n48_l7 n48_len7 rfl (by decide +kernel)
def n48_x8 := toC16 n48_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len8 : 5 = n48_d8.length := by decide +kernel
def n48_d9 := [[GT,IT,KT,NJ,OL]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l9 : LevelN true n48_T 9 n48_d9 :=
  levelStep_fast (nl := 5) (nx := n48_x8) (hintWords 128 73 [0x143060a123048a13784dd1420608b822d88b424488143060a162c58b162448b102c588]) n48_cfg n48_l8 n48_len8 rfl (by decide +kernel)
def n48_x9 := toC16 n48_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len9 : 1 = n48_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 10 :=
  lowSearch n48_B n48_l9 (by decide +kernel)
def n49_T : Nat := 0x44cc42c243f042f0
def n49_R : List Nat := [0,1,2,3,4,5]
def n49_E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,0,4),(3,1,9),(4,8,24),(5,1,33)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xf0f00000f0f0,4,[3,0,5,1],true) :=
  mkSlice (w := 4) n49_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s1 : SliceProp true n49_R n49_T (0xff00ff00ff00ff00,8,[4,5,1,2,0],false) :=
  mkSlice (w := 8) n49_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s2 : SliceProp true n49_R n49_T (0xffffffff,8,[4,2,1,0,3],false) :=
  mkSlice (w := 0) n49_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s3 : SliceProp true n49_R n49_T (0x1111111111111111,5,[4,2,3,5],false) :=
  mkSlice (w := 0) n49_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s4 : SliceProp true n49_R n49_T (0x2222222222222222,6,[3,4,2,5],false) :=
  mkSlice (w := 1) n49_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s5 : SliceProp true n49_R n49_T (0x505050505050505,5,[4,1,5,3],false) :=
  mkSlice (w := 0) n49_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s6 : SliceProp true n49_R n49_T (0xa0a0a0a0a0a0a0a,7,[5,4,1,3],false) :=
  mkSlice (w := 1) n49_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s7 : SliceProp true n49_R n49_T (0xaa00aa00aa00aa,6,[1,2,4,5],false) :=
  mkSlice (w := 1) n49_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s8 : SliceProp true n49_R n49_T (0xaaaa0000aaaa,6,[5,2,1,3],false) :=
  mkSlice (w := 1) n49_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s9 : SliceProp true n49_R n49_T (0x5555000055550000,6,[1,2,5,3],false) :=
  mkSlice (w := 16) n49_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s10 : SliceProp true n49_R n49_T (0xaaaa0000aaaa0000,7,[1,2,5,3],false) :=
  mkSlice (w := 17) n49_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s11 : SliceProp true n49_R n49_T (0xaaaaaaaa55555555,10,[1,2,4,0,3],false) :=
  mkEqSlice (src := 0) (dst := 5) n49_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s12 : SliceProp true n49_R n49_T (0x55555555,5,[2,1,4,3],false) :=
  mkSlice (w := 0) n49_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s13 : SliceProp true n49_R n49_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n49_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s14 : SliceProp true n49_R n49_T (0xaaaaaaaa00000000,5,[3,2,4,1],true) :=
  mkSlice (w := 33) n49_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s15 : SliceProp true n49_R n49_T (0x303030303030303,5,[0,3,4,5],false) :=
  mkSlice (w := 0) n49_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s16 : SliceProp true n49_R n49_T (0x33003300330033,5,[0,2,4,5],false) :=
  mkSlice (w := 0) n49_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s17 : SliceProp true n49_R n49_T (0x333300003333,5,[0,3,5,2],false) :=
  mkSlice (w := 0) n49_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s18 : SliceProp true n49_R n49_T (0x1111000011110000,4,[2,3,5],false) :=
  mkSlice (w := 16) n49_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s19 : SliceProp true n49_R n49_T (0x33333333,5,[0,4,2,3],false) :=
  mkSlice (w := 0) n49_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s20 : SliceProp true n49_R n49_T (0xf000f000f000f,5,[5,1,4,0],false) :=
  mkSlice (w := 0) n49_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s21 : SliceProp true n49_R n49_T (0xf000f000f000f00,7,[4,5,1,0],false) :=
  mkSlice (w := 8) n49_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s22 : SliceProp true n49_R n49_T (0xf0f00000f0f0000,6,[1,5,3,0],false) :=
  mkSlice (w := 16) n49_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s23 : SliceProp true n49_R n49_T (0xf0f00000f0f00000,4,[3,0,5,1],true) :=
  mkSlice (w := 20) n49_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s24 : SliceProp true n49_R n49_T (0xf0f0f0f00000000,6,[1,4,0,3],false) :=
  mkSlice (w := 32) n49_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s25 : SliceProp true n49_R n49_T (0xff0000ffff0000ff,10,[2,1,5,3,0],false) :=
  mkEqSlice (src := 3) (dst := 4) n49_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s26 : SliceProp true n49_R n49_T (0xff000000ff,5,[2,1,0,5],false) :=
  mkSlice (w := 0) n49_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s27 : SliceProp true n49_R n49_T (0xff00,5,[1,2,0],false) :=
  mkSlice (w := 8) n49_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s28 : SliceProp true n49_R n49_T (0x55000000550000,3,[1,2,5],false) :=
  mkSlice (w := 16) n49_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s29 : SliceProp true n49_R n49_T (0xff000000ff000000,5,[0,2,5,1],true) :=
  mkSlice (w := 24) n49_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s30 : SliceProp true n49_R n49_T (0xff00ff00000000,5,[1,2,4,0],false) :=
  mkSlice (w := 32) n49_B n27_B n27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s31 : SliceProp true n49_R n49_T (0xff00ff0000000000,6,[1,2,4,0],false) :=
  mkSlice (w := 40) n49_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s32 : SliceProp true n49_R n49_T (0xffff0000,6,[2,1,0,3],false) :=
  mkSlice (w := 16) n49_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s33 : SliceProp true n49_R n49_T (0xffff00000000,6,[1,2,0,3],false) :=
  mkSlice (w := 32) n49_B n25_B n25_L (by decide +kernel)
def n49_Z : List SliceD := [(0xf0f00000f0f0,4,[3,0,5,1],true),(0xff00ff00ff00ff00,8,[4,5,1,2,0],false),(0xffffffff,8,[4,2,1,0,3],false),(0x1111111111111111,5,[4,2,3,5],false),(0x2222222222222222,6,[3,4,2,5],false),(0x505050505050505,5,[4,1,5,3],false),(0xa0a0a0a0a0a0a0a,7,[5,4,1,3],false),(0xaa00aa00aa00aa,6,[1,2,4,5],false),(0xaaaa0000aaaa,6,[5,2,1,3],false),(0x5555000055550000,6,[1,2,5,3],false),(0xaaaa0000aaaa0000,7,[1,2,5,3],false),(0xaaaaaaaa55555555,10,[1,2,4,0,3],false),(0x55555555,5,[2,1,4,3],false),(0xaaaa,4,[2,1,3],false),(0xaaaaaaaa00000000,5,[3,2,4,1],true),(0x303030303030303,5,[0,3,4,5],false),(0x33003300330033,5,[0,2,4,5],false),(0x333300003333,5,[0,3,5,2],false),(0x1111000011110000,4,[2,3,5],false),(0x33333333,5,[0,4,2,3],false),(0xf000f000f000f,5,[5,1,4,0],false),(0xf000f000f000f00,7,[4,5,1,0],false),(0xf0f00000f0f0000,6,[1,5,3,0],false),(0xf0f00000f0f00000,4,[3,0,5,1],true),(0xf0f0f0f00000000,6,[1,4,0,3],false),(0xff0000ffff0000ff,10,[2,1,5,3,0],false),(0xff000000ff,5,[2,1,0,5],false),(0xff00,5,[1,2,0],false),(0x55000000550000,3,[1,2,5],false),(0xff000000ff000000,5,[0,2,5,1],true),(0xff00ff00000000,5,[1,2,4,0],false),(0xff00ff0000000000,6,[1,2,4,0],false),(0xffff0000,6,[2,1,0,3],false),(0xffff00000000,6,[1,2,0,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(28,[]),(23,[]),(29,[]),(17,[]),(12,[]),(14,[]),(15,[]),(5,[]),(26,[]),(11,[(1,1,2)]),(11,[(3,1,2)]),(11,[(0,0,3)]),(11,[(1,0,3)]),(11,[(3,0,3)]),(11,[(2,0,3)]),(11,[(1,1,3)]),(11,[(3,1,3)]),(11,[(2,1,3)]),(11,[(0,3,4)]),(11,[(1,3,4)]),(11,[(2,3,4)]),(11,[(3,3,4)]),(11,[(0,2,3)]),(11,[(1,2,3)]),(11,[(2,2,3)]),(11,[]),(11,[(0,0,1)]),(11,[(1,0,1)]),(11,[(2,0,1)]),(11,[(3,0,1)]),(11,[(0,0,4)]),(11,[(1,0,4)]),(11,[(2,0,4)]),(11,[(3,0,4)]),(11,[(0,0,2)]),(11,[(1,0,2)]),(11,[(2,0,2)]),(11,[(3,0,2)]),(11,[(0,1,2)]),(9,[]),(8,[]),(22,[]),(6,[]),(7,[]),(16,[]),(27,[]),(10,[]),(18,[]),(19,[]),(1,[(0,2,4)]),(1,[(3,2,4)]),(4,[]),(6,[(1,2,3)]),(20,[]),(30,[]),(1,[]),(10,[(1,0,1)]),(1,[(1,2,3)]),(21,[]),(29,[(0,0,3)]),(15,[(2,0,2)]),(24,[]),(2,[(1,1,2)]),(8,[(1,1,2)]),(27,[(1,0,1)]),(25,[(1,0,1)]),(10,[(2,0,1)]),(1,[(2,2,3)]),(10,[(0,0,3)]),(10,[(3,0,3)]),(13,[]),(11,[(0,0,2),(1,1,5)]),(33,[]),(24,[(0,0,1)]),(24,[(3,0,1)]),(2,[]),(31,[]),(1,[(1,0,3)]),(2,[(1,0,1)]),(25,[(1,0,3)]),(10,[(1,1,2)]),(14,[(1,1,2)]),(30,[(1,1,2)]),(11,[(1,1,2),(2,1,3)]),(25,[(3,0,3)]),(6,[(2,0,2)]),(11,[(3,0,3),(1,1,5)]),(27,[(3,0,1)]),(22,[(3,0,1)]),(25,[]),(32,[])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[[]],[4,5,6,7,9,14,20,21,22,23,24,25,30,33,38,39,41,46,50,51,54,55,58,62],[0,1,2,3,8,10,11,12,13,15,16,17,18,19,26,27,28,29,31,32,34,35,36,37,40,42,43,44,45,47,48,49,52,53,56,57,59,60,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [16,32,64,0x80,0x200,0x4000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x40000000,0x200000000,0x4000000000,0x8000000000,0x20000000000,0x400000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x400000000000000,0x4000000000000000]
def n49_QM : List Nat := [1,2,4,8,0x100,0x400,0x800,0x1000,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x4000000,0x8000000,0x10000000,0x20000000,0x80000000,0x100000000,0x400000000,0x800000000,0x1000000000,0x2000000000,0x10000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x8000000000000000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 93 93 1099511627775 24 40 1099511627776 0x100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001000000000100000000010000000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [1,7,0,5,10,42,43,63,8,49,47,56,6,48,72,44,46,9,50,45,74,55,83,27,3,4,41,60,57,77,58]
def n49_d7 := [[FJ,IT,KT,MV,NJ,OL,OO],[GJ,IT,KT,MV,NJ,OL,OO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l7 : LevelN true n49_T 7 n49_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 85 [0x3e00600000003e00200000000100000104000203e00600000003d002000000001000001040002]) n49_cfg (LevelN_nil true n49_T 6) rfl rfl (by decide +kernel)
def n49_x7 := toC16 n49_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len7 : 2 = n49_d7.length := by decide +kernel
def n49_d8 := [[GT,IT,KH,KT,NJ,OL,OO],[DE,GT,IT,KT,MV,NJ,OL,OO],[AD,GT,IT,KT,MV,NJ,OL,OO],[GT,IT,KT,MU,NJ,OL,OO],[FJ,IT,KT,NJ,OL,OO],[GT,IT,KT,LH,NJ,OL,OO],[GT,IT,KT,NJ,OK,OO],[GT,IT,NJ,ON,OO,OQ],[DF,GT,IT,KT,NJ,OL,OO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l8 : LevelN true n49_T 8 n49_d8 :=
  levelStep_fast (nl := 2) (nx := n49_x7) (hintZip n49_h 787 (hintWords 32 102 [0x842316b67c914a4848d48c0000100003000190000100019000110001f0000000000000040000000000f80000000000000000000000000000000000000000000,0x3221244230c5f0085ef884910902409021086210b222084210802108621080810809124421544912042188591086212042124421605f0085e4884c22d8c22d84,0x1200802058460440201140048100080084007c1f00b181100e00500104400204200000060424090810843108481104210b0210c4210d021224238842a8be2,0x22d48c9151180a00601808050220f81806006048080702208800000302c09c4f9058c09820a022620681645fca043110594644420908a09051a0424086212044,0x329c888411914120a32884910c42408831892348c48c610220d234a402c88034a04910d294a458c08894902900822025021206948d834b184a306420d91a30a3,0x3f6fa4211ac2120c841b821414683a46441c8a700e100c030101002008004010040100401004010000002702c144e27c82c604c105211312040b22fe52218882,0x2c90e99fe7e3a1179fe7e45810c97cf14042107c210841f37ec62dadf398f6b7cffb5bfffd8f6fabe6f9ed63fcf63d8ff31bff52bf6b5ad6b5ad635bf655bf6,0x120864b085745fd7208507fa0ff42d075c8210851447d0b5a3eb5a0e83a10108421f8681f856138501f850040421]) (hintWords 128 73 [0xb56ad5ab36acd7b56acd9b15ebd5a142a54a152a54a942952a952954a54a60bbb2c5c9930af41bad9b36])) n49_cfg n49_l7 n49_len7 rfl (by decide +kernel)
def n49_x8 := toC16 n49_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len8 : 9 = n49_d8.length := by decide +kernel
def n49_d9 := [[FI,GT,IT,KT,NJ,OL,OO],[BZ,GT,IT,KT,NJ,OL,OO],[GM,GT,IT,KT,NJ,OL,OO],[GT,IT,KT,MV,NJ,OL,OO],[BA,GT,IT,KT,NJ,OL,OO],[GT,IL,IT,KT,NJ,OL,OO],[CZ,GT,IT,KT,NJ,OL,OO],[GT,IS,IT,KT,NJ,OL,OO],[DE,GT,IT,KT,NJ,OL,OO],[GT,IT,KT,NJ,OL,OO,OP],[A,GT,IT,KT,NJ,OL,OO],[GT,IT,KT,NJ,ON,OO],[BM,GT,IT,KT,NJ,OL,OO],[BM,GT,IT,KT,NJ,OO],[GT,IT,KT,NJ,OL,OO,OQ],[B,GT,IT,KT,NJ,OL,OO],[C,GT,IT,KT,NJ,OL,OO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l9 : LevelN true n49_T 9 n49_d9 :=
  levelStep_fast (nl := 9) (nx := n49_x8) (hintZip n49_h 1736 (hintWords 32 102 [0x21f60e091b22f63c716a4708fe2c0480300c10040110200c03003681a904005047406c4050680d283ecb82ecf80a3300c32827050150980d1d01f1303e507f40,0xa9495917b1e58b5319c7f1603e048120983e0881e0601804812069405d0220881a50141a07d9705d9f015260192504e6a02bf301a3a03e2607ca0fe80c1a58c,0x1a9212352300b0100904c80e401103c1f6019f011a06a4052280a2963a036200680d003ecb82ecf80a4300c4283e521a3303e2607c1307c1307d406152c64fec,0xc8318a89ed4857e683a0e87990f321e8fa3ff47d0747d0646d1f41be8323e833d1fffffe31bdeff9e5469e5f69087f9087f90c22d8c9938b610842316b63c91,0x11f4481200c0304010019e8fa0c0f83e018120803e0403e000000548e03c94028cc030ca09c14054260ffd1f30340280a0d00c737fe73ffe637d5f3a0e7520bf,0x15202d401806099140572150200a59c075a805198061941f990d598375303ea07c0b00c090100a0541f000000141301413024691ca0780e091c90743c687a470,0x21f22b9054264ac375fad7f27fe42714a992b3fd613fc14b390eb510a4310c4293f321ab326ea627d509cca42fe6448d635cc9c5906420e4b5d763aed23256a4,0xad1901002008051c501dc507ca3510a0510a0320a0fa0a0f941f07c0302404038080380000005014050140a22c8b22c842108a5aebb2577f212b52294b5aa04,0x14330fe3fa7e91a523225c4725c91a523a24a33a4a3f946a2146a214664947f4947f28fe52a4a3694a928d2348dc4a106420dc8a20a343523221447024028ca0,0x24739ce73ace759ff23c8e13f6549524b9296791e5f0dc3f0dc2108421a068150561384e1f865448d251b89420c841b8d4714696a4643288e1d06568ca328c83,0x20080200802000000f9c3f29c66034c71941f59c0a59c0641c074181f382e0f83e0b80ff09a4509825948e10d24a59c270fd6b085745d1679182709a47904e1,0xdf3bcdf399bf33cdf37ce7fb4c66efffd99ef37ffffb4c66b5ad699ad335ad6a4211ac2158d691c82141c683a46b41d67ec8e13806018160801004002008020,0x1a5314a3218c470ce328cc330ca320d4330cc3fffff28cae2b8a3215c4715c5195c3338a3338a3f9466214662147f294c328cc328cae28cae28cc737fe73fda6,0x260d02a0ac270982f0bd473a8e639be6519473ab6a56ccf79bffffcaa2bcaf298af2bcc5314c5317ed318a6294a5299c5199c51b88721466218851b8c6714c5,0x2e1f87e1b84df098c509825398213a96709c3f5f5613857459967f9ce7304e631cc737e87319663afe7384e1f9fa709c27a18d45a94b31ce6f86e1f86e108421,0x3709c2121d4b384e42108438435392a739095a90e10c090a108a84264ac0f5084210d0240a941990270d4330c3e709486098850fce4354e13d4c1540e1540e1,0x1c50946a584e120c841b821714653946431c8a704e118c631906a1986718421085c1184a1204a1284a11fca1f946a2142a21426294272943f1943f194370fc3f,0xe5]) (hintWords 128 73 [0x27c0992248f1d1a38f1e3c740863a344823456a78f448875a9c81020438702fbb76d4f40bcecfb53a74e9d7650a16285dadd2cd1a3568347b41c359b31e3480f,0x3262e5c3464a942e549ce25932b52646b0c183060b183060c502e850a14720ca34284f9e2c58b163b1ce1a407109c3c80e6b793a749892e1])) n49_cfg n49_l8 n49_len8 rfl (by decide +kernel)
def n49_x9 := toC16 n49_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len9 : 17 = n49_d9.length := by decide +kernel
def n49_d10 := [[GT,IT,KT,NJ,OL,OO]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l10 : LevelN true n49_T 10 n49_d10 :=
  levelStep_fast (nl := 17) (nx := n49_x9) (hintWords 128 73 [0x26ed61366ec7336ddbb76e6acd73756961a182c78e5cac9b9f34dcac1864c6e5ce2598702c366cd9b60c183060e585f60b182c617985d]) n49_cfg n49_l9 n49_len9 rfl (by decide +kernel)
def n49_x10 := toC16 n49_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len10 : 1 = n49_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 11 :=
  lowSearch n49_B n49_l10 (by decide +kernel)

def raw : Nat := 4957410691958981360
def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [3, 0]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [14, 12]⟩, ⟨.not, [15]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n49_T) (V := 13) (p0 := 4) (p1 := 12) (p2 := 14) (p3 := 15)
    (by decide +kernel) (by decide +kernel) n49_B n49_L h hlt
end PEqualNP.Outside.V_meta_127839__k13
theorem PEqualNP.Outside.V_meta_127839__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4957410691958981360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4957410691958981360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127839__k13.upper, PEqualNP.Outside.V_meta_127839__k13.lower⟩
