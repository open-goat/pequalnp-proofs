import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127795__k13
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


def w0 : Nat := 0xcccc0000cccc

def w1 : Nat := 0xff000000ff00

def w2 : Nat := 0xfff00000fff0

def w3 : Nat := 0xffff00000000

def w4 : Nat := 0x4000444444444

def w5 : Nat := 0xc000c000c000c

def w6 : Nat := 0xc000c0c0c0c0c

def w7 : Nat := 0xc000ccccccccc

def w8 : Nat := 0xc444c000c444c

def w9 : Nat := 0xf000f00000000

def w10 : Nat := 0x44004400440044

def w11 : Nat := 0x44004444444444

def w12 : Nat := 0x440044cccccccc

def w13 : Nat := 0x44444400444444

def w14 : Nat := 0x55005500000000

def w15 : Nat := 0xc000c0ccc0ccc0

def w16 : Nat := 0xcc00cc00000000

def w17 : Nat := 0xcc00cc00cc00cc

def w18 : Nat := 0xcc00cccccccccc

def w19 : Nat := 0xcc44cc00cc44cc

def w20 : Nat := 0xf000f000f000f0

def w21 : Nat := 0xf000f0f0f0f0f0

def w22 : Nat := 0xf000f0fff0fff0

def w23 : Nat := 0xff00aa00ff00aa

def w24 : Nat := 0xff00f000ff00f0

def w25 : Nat := 0xff00ff00000000

def w26 : Nat := 0x300030003000300

def w27 : Nat := 0x500050005000500

def w28 : Nat := 0xa0a0a0a0a0a0a0a

def w29 : Nat := 0xc000c000c000c00

def w30 : Nat := 0xc0c0c0c00000000

def w31 : Nat := 0xc0c0c0c0c0c0c0c

def w32 : Nat := 0xe0e0e0e0e0e0e0e

def w33 : Nat := 0xf000f0000000000

def w34 : Nat := 0xf000f000f000f00

def w35 : Nat := 0xf0f0f000f0f0f00

def w36 : Nat := 0xf0f0f0f00000000

def w37 : Nat := 0x1100110011001100

def w38 : Nat := 0x2222222222222222

def w39 : Nat := 0x2322232223222322

def w40 : Nat := 0x3030303030303030

def w41 : Nat := 0x30f030f030f030f0

def w42 : Nat := 0x3232323232323232

def w43 : Nat := 0x3300330033003300

def w44 : Nat := 0x33003300ff00ff00

def w45 : Nat := 0x33303330fff0fff0

def w46 : Nat := 0x3330777033307770

def w47 : Nat := 0x33f033f0fff0fff0

def w48 : Nat := 0x33ff33ff00000000

def w49 : Nat := 0x4400440044004400

def w50 : Nat := 0x4440444044404440

def w51 : Nat := 0x4444444400000000

def w52 : Nat := 0x4444444444444444

def w53 : Nat := 0x4c4c4c4c4c4c4c4c

def w54 : Nat := 0x5050505050505050

def w55 : Nat := 0x5454545454545454

def w56 : Nat := 0x5500550000000000

def w57 : Nat := 0x5500550055005500

def w58 : Nat := 0x5550555055505550

def w59 : Nat := 0x5555000055550000

def w60 : Nat := 0x5555555500000000

def w61 : Nat := 0x8888888888888888

def w62 : Nat := 0x88cc88cc88cc88cc

def w63 : Nat := 0x88cc88cccccccccc

def w64 : Nat := 0xa0a0a0a0a0a0a0a0

def w65 : Nat := 0xa0f0a0f0a0f0a0f0

def w66 : Nat := 0xa2a2a2a2a2a2a2a2

def w67 : Nat := 0xaaaaaaaaaaaaaaaa

def w68 : Nat := 0xaaaeaaaeeeeeeeee

def w69 : Nat := 0xaaeeaaeeaaeeaaee

def w70 : Nat := 0xaaeeaaeeeeeeeeee

def w71 : Nat := 0xaaffaaff00000000

def w72 : Nat := 0xaaffaaffaaaaaaaa

def w73 : Nat := 0xafaaafaaafaaafaa

def w74 : Nat := 0xb0b0b0b0b0b0b0b0

def w75 : Nat := 0xbbaabbaabbaabbaa

def w76 : Nat := 0xbbbabbbafffafffa

def w77 : Nat := 0xc0c0c0c0c0c0c0c0

def w78 : Nat := 0xc0c0c0c0cccccccc

def w79 : Nat := 0xc0ccc0ccc0ccc0cc

def w80 : Nat := 0xc0f0c0f0c0f0c0f0

def w81 : Nat := 0xcc00cc0000000000

def w82 : Nat := 0xcc00cc00cc00cc00

def w83 : Nat := 0xcc00cc00cccccccc

def w84 : Nat := 0xcc0ccc0c000c000c

def w85 : Nat := 0xcc88cc88cc88cc88

def w86 : Nat := 0xccc0ccc0ccc0ccc0

def w87 : Nat := 0xcccc00cccccc00cc

def w88 : Nat := 0xcccc8888cccc8888

def w89 : Nat := 0xccccc0c0ccccc0c0

def w90 : Nat := 0xcccccc00cccccc00

def w91 : Nat := 0xcccccccc00000000

def w92 : Nat := 0xcccccccccccccccc

def w93 : Nat := 0xcfcccfcccfcccfcc

def w94 : Nat := 0xdc50dc50dc50dc50

def w95 : Nat := 0xddccddccddccddcc

def w96 : Nat := 0xeaeaeaeaeaeaeaea

def w97 : Nat := 0xee00ee00ee00ee00

def w98 : Nat := 0xeeaaeeaaeeaaeeaa

def w99 : Nat := 0xeeeeeeeeaaaaaaaa

def w100 : Nat := 0xeeeeeeeeeeeeeeee

def w101 : Nat := 0xf000f000f000f000

def w102 : Nat := 0xf000f000ff00ff00

def w103 : Nat := 0xf030f030f030f030

def w104 : Nat := 0xf0f0f0f0f0f0f0f0

def w105 : Nat := 0xf0f0fff0f0f0fff0

def w106 : Nat := 0xf0fcf0fcf0fcf0fc

def w107 : Nat := 0xf0fcf0fcfcfcfcfc

def w108 : Nat := 0xf0fff0ff00000000

def w109 : Nat := 0xf0fff0fff0f0f0f0

def w110 : Nat := 0xf2f2f2f2f2f2f2f2

def w111 : Nat := 0xf3f0f3f0f3f0f3f0

def w112 : Nat := 0xf3f0f3f0fff0fff0

def w113 : Nat := 0xf4f0f4f0f4f0f4f0

def w114 : Nat := 0xf5f0f5f0f0f0f0f0

def w115 : Nat := 0xf5f0f5f0f5f0f5f0

def w116 : Nat := 0xfa00fa00fa00fa00

def w117 : Nat := 0xfafafafafafafafa

def w118 : Nat := 0xfc00fc00fc00fc00

def w119 : Nat := 0xfcf0fcf0f0f0f0f0

def w120 : Nat := 0xfcf0fcf0fcf0fcf0

def w121 : Nat := 0xfcf8fcf8fcf8fcf8

def w122 : Nat := 0xfcfcfcfcf0f0f0f0

def w123 : Nat := 0xfcfcfcfcfcfcfcfc

def w124 : Nat := 0xfef0fef0fef0fef0

def w125 : Nat := 0xfefefefefefefefe

def w126 : Nat := 0xff000000ff000000

def w127 : Nat := 0xff00aa00ff00aa00

def w128 : Nat := 0xff00aa00ffffaaaa

def w129 : Nat := 0xff00f000ff00f000

def w130 : Nat := 0xff00ff0000000000

def w131 : Nat := 0xff00ff00ff00ff00

def w132 : Nat := 0xff00ff5500000000

def w133 : Nat := 0xff0cff0c000c000c

def w134 : Nat := 0xff0fff0fff00ff00

def w135 : Nat := 0xff33ff3300000000

def w136 : Nat := 0xffaaaaaaffaaaaaa

def w137 : Nat := 0xffaaffaa00000000

def w138 : Nat := 0xffaaffaaaaaaaaaa

def w139 : Nat := 0xffaaffaaffaaffaa

def w140 : Nat := 0xffccffccff00ff00

def w141 : Nat := 0xffccffccffccffcc

def w142 : Nat := 0xfff0aaa0fff0aaa0

def w143 : Nat := 0xfff0faf0fff0faf0

def w144 : Nat := 0xfff0fff000000000

def w145 : Nat := 0xfff0fff0f0f0f0f0

def w146 : Nat := 0xfff0fff0fff0fff0

def w147 : Nat := 0xfff3fff300000000

def w148 : Nat := 0xfffafffaaaaaaaaa

def w149 : Nat := 0xfffafffafffafffa

def w150 : Nat := 0xffff0000ffff0000

def w151 : Nat := 0xffff000cffff000c

def w152 : Nat := 0xffff000fffff0000

def w153 : Nat := 0xffff00ffffff0000

def w154 : Nat := 0xffffaaaa00000000

def w155 : Nat := 0xffffaaaaffffaaaa

def w156 : Nat := 0xfffff0f0fffff0f0

def w157 : Nat := 0xffffff00ffffff00

def w158 : Nat := 0xfffffff0fffffff0

def w159 : Nat := 0xffffffff00000000

def w160 : Nat := 0xffffffffaaaaaaaa

def w161 : Nat := 0xffffffffffff0000

def n7_T : Nat := 0x2828282828282828
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [8,32]
def n7_QM : List Nat := [1,2,4,16,64,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 63 2 6 64 65 0xfff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d1_0 : List (List Nat) := [[w61,w64],[w28,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l1_0 : LevelN true n7_T 1 n7_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n7_cfg (LevelN_nil true n7_T 0) rfl rfl (by decide +kernel)
def n7_d1 : List (List Nat) := n7_d1_0
theorem n7_l1 : LevelN true n7_T 1 n7_d1 := n7_l1_0
def n7_x1 := toC16 n7_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len1 : 2 = n7_d1.length := by decide +kernel
def n7_d2_0 : List (List Nat) := [[w61,w67,w104],[w28,w67,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 :=
  levelStep_fast (nl := 2) (nx := n7_x1) (hintWords 2 64 [2]) n7_cfg n7_l1 n7_len1 rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 2 = n7_d2.length := by decide +kernel
def n7_d3_0 : List (List Nat) := [[w67,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 :=
  levelStep_fast (nl := 2) (nx := n7_x2) (hintWords 4 32 [0x6c]) n7_cfg n7_l2 n7_len2 rfl (by decide +kernel)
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

def n8_T : Nat := 0x6e6e6e6e6e6e6e6e
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := []
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by simp [n8_Z]
def n8_C : List (Nat × List (Nat × Nat × Nat)) := []
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [2,4,8,32,64]
def n8_QM : List Nat := [1,16,0x80]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 0 0 7 5 3 8 0x1249 0x7fff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_d1_0 : List (List Nat) := [[w66,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l1_0 : LevelN true n8_T 1 n8_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n8_cfg (LevelN_nil true n8_T 0) rfl rfl (by decide +kernel)
def n8_d1 : List (List Nat) := n8_d1_0
theorem n8_l1 : LevelN true n8_T 1 n8_d1 := n8_l1_0
def n8_x1 := toC16 n8_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len1 : 1 = n8_d1.length := by decide +kernel
def n8_d2_0 : List (List Nat) := [[w64,w67,w92],[w28,w67,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l2_0 : LevelN true n8_T 2 n8_d2_0 :=
  levelStep_fast (nl := 1) (nx := n8_x1) (hintWords 2 64 [1]) n8_cfg n8_l1 n8_len1 rfl (by decide +kernel)
def n8_d2 : List (List Nat) := n8_d2_0
theorem n8_l2 : LevelN true n8_T 2 n8_d2 := n8_l2_0
def n8_x2 := toC16 n8_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len2 : 2 = n8_d2.length := by decide +kernel
def n8_d3_0 : List (List Nat) := [[w67,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 :=
  levelStep_fast (nl := 2) (nx := n8_x2) (hintWords 4 32 [0xe4]) n8_cfg n8_l2 n8_len2 rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 1 = n8_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 :=
  lowSearch n8_B n8_l3 (by decide +kernel)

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
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 0 0 15 4 4 16 0x1111 0xffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d2_0 : List (List Nat) := [[w67,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l2_0 : LevelN true n10_T 2 n10_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n10_cfg (LevelN_nil true n10_T 1) rfl rfl (by decide +kernel)
def n10_d2 : List (List Nat) := n10_d2_0
theorem n10_l2 : LevelN true n10_T 2 n10_d2 := n10_l2_0
def n10_x2 := toC16 n10_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len2 : 1 = n10_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 3 :=
  lowSearch n10_B n10_l2 (by decide +kernel)

def n11_T : Nat := 0x2ee02ee02ee02ee0
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s0 : SliceProp true n11_R n11_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n11_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s1 : SliceProp true n11_R n11_T (0xaaaa,4,[2,3,1],false) :=
  mkSlice (w := 1) n11_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s2 : SliceProp true n11_R n11_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n11_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_s3 : SliceProp true n11_R n11_T (0xff00,3,[0,1,2],false) :=
  mkSlice (w := 8) n11_B n10_B n10_L (by decide +kernel)
def n11_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n11_s0
  · exact n11_s1
  · exact n11_s2
  · exact n11_s3
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(3,[]),(1,[(0,0,2)]),(1,[(2,1,2),(2,0,3)]),(1,[(2,0,2)])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[],[2]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [32,64,0x80,0x200,0x400,0x800,0x2000]
def n11_QM : List Nat := [1,2,4,8,16,0x100,0x1000,0x4000,0x8000]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_d3_0 : List (List Nat) := [[w67,w80,w92,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
def n11_d4_0 : List (List Nat) := [[w67,w77,w92,w104,w131],[w40,w67,w92,w104,w131],[w67,w92,w101,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l4_0 : LevelN true n11_T 4 n11_d4_0 :=
  levelStep_fast (nl := 1) (nx := n11_x3) (hintWords 16 16 [0x2683410]) n11_cfg n11_l3 n11_len3 rfl (by decide +kernel)
def n11_d4 : List (List Nat) := n11_d4_0
theorem n11_l4 : LevelN true n11_T 4 n11_d4 := n11_l4_0
def n11_x4 := toC16 n11_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len4 : 3 = n11_d4.length := by decide +kernel
def n11_d5_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l5_0 : LevelN true n11_T 5 n11_d5_0 :=
  levelStep_fast (nl := 3) (nx := n11_x4) (hintWords 16 16 [0x2703300220010000,0x2329b33a82]) n11_cfg n11_l4 n11_len4 rfl (by decide +kernel)
def n11_d5 : List (List Nat) := n11_d5_0
theorem n11_l5 : LevelN true n11_T 5 n11_d5 := n11_l5_0
def n11_x5 := toC16 n11_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len5 : 1 = n11_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 6 :=
  lowSearch n11_B n11_l5 (by decide +kernel)

def n12_T : Nat := 0x8282828282828282
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[],[1]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [2,0x80]
def n12_QM : List Nat := [1,4,8,16,32,64]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 63 2 6 64 65 0xfff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d1_0 : List (List Nat) := [[w28,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l1_0 : LevelN true n12_T 1 n12_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n12_cfg (LevelN_nil true n12_T 0) rfl rfl (by decide +kernel)
def n12_d1 : List (List Nat) := n12_d1_0
theorem n12_l1 : LevelN true n12_T 1 n12_d1 := n12_l1_0
def n12_x1 := toC16 n12_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len1 : 1 = n12_d1.length := by decide +kernel
def n12_d2_0 : List (List Nat) := [[w61,w67,w104],[w28,w67,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l2_0 : LevelN true n12_T 2 n12_d2_0 :=
  levelStep_fast (nl := 1) (nx := n12_x1) (hintWords 2 64 [0]) n12_cfg n12_l1 n12_len1 rfl (by decide +kernel)
def n12_d2 : List (List Nat) := n12_d2_0
theorem n12_l2 : LevelN true n12_T 2 n12_d2 := n12_l2_0
def n12_x2 := toC16 n12_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len2 : 2 = n12_d2.length := by decide +kernel
def n12_d3_0 : List (List Nat) := [[w67,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 :=
  levelStep_fast (nl := 2) (nx := n12_x2) (hintWords 4 32 [0x6c]) n12_cfg n12_l2 n12_len2 rfl (by decide +kernel)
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

def n13_T : Nat := 0xbcbcbcbcbcbcbcbc
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [4,8,16,32,0x80]
def n13_QM : List Nat := [1,2,64]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 7 5 3 8 0x1249 0x7fff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_d1_0 : List (List Nat) := [[w53,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l1_0 : LevelN true n13_T 1 n13_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n13_cfg (LevelN_nil true n13_T 0) rfl rfl (by decide +kernel)
def n13_d1 : List (List Nat) := n13_d1_0
theorem n13_l1 : LevelN true n13_T 1 n13_d1 := n13_l1_0
def n13_x1 := toC16 n13_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len1 : 1 = n13_d1.length := by decide +kernel
def n13_d2_0 : List (List Nat) := [[w61,w92,w104],[w52,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2_0 : LevelN true n13_T 2 n13_d2_0 :=
  levelStep_fast (nl := 1) (nx := n13_x1) (hintWords 2 64 [1]) n13_cfg n13_l1 n13_len1 rfl (by decide +kernel)
def n13_d2 : List (List Nat) := n13_d2_0
theorem n13_l2 : LevelN true n13_T 2 n13_d2 := n13_l2_0
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 2 = n13_d2.length := by decide +kernel
def n13_d3_0 : List (List Nat) := [[w67,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 :=
  levelStep_fast (nl := 2) (nx := n13_x2) (hintWords 4 32 [0xe4]) n13_cfg n13_l2 n13_len2 rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)

def n14_T : Nat := 0x1990199019901990
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s0 : SliceProp true n14_R n14_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n14_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s1 : SliceProp true n14_R n14_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n14_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s2 : SliceProp true n14_R n14_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n14_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s3 : SliceProp true n14_R n14_T (0xf0f0,4,[3,0,1],true) :=
  mkSlice (w := 4) n14_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s4 : SliceProp true n14_R n14_T (0xff,4,[2,0,1],false) :=
  mkSlice (w := 0) n14_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_s5 : SliceProp true n14_R n14_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n14_B n13_B n13_L (by decide +kernel)
def n14_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false),(0xf0f0,4,[3,0,1],true),(0xff,4,[2,0,1],false),(0xff00,4,[2,0,1],true)]
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n14_s0
  · exact n14_s1
  · exact n14_s2
  · exact n14_s3
  · exact n14_s4
  · exact n14_s5
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(5,[]),(1,[]),(2,[]),(4,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[4,7,8,11,12],[0,1,2,3,5,6,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [16,0x80,0x100,0x800,0x1000]
def n14_QM : List Nat := [1,2,4,8,32,64,0x200,0x400,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 6 6 2047 5 11 2048 0x100200400801 0x7fffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_d5_0 : List (List Nat) := [[w61,w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l5_0 : LevelN true n14_T 5 n14_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x600a9584c003]) n14_cfg (LevelN_nil true n14_T 4) rfl rfl (by decide +kernel)
def n14_d5 : List (List Nat) := n14_d5_0
theorem n14_l5 : LevelN true n14_T 5 n14_d5 := n14_l5_0
def n14_x5 := toC16 n14_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len5 : 1 = n14_d5.length := by decide +kernel
def n14_d6_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l6_0 : LevelN true n14_T 6 n14_d6_0 :=
  levelStep_fast (nl := 1) (nx := n14_x5) (hintWords 8 21 [0x4a9584ca9584c0c6,81]) n14_cfg n14_l5 n14_len5 rfl (by decide +kernel)
def n14_d6 : List (List Nat) := n14_d6_0
theorem n14_l6 : LevelN true n14_T 6 n14_d6 := n14_l6_0
def n14_x6 := toC16 n14_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len6 : 1 = n14_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 7 :=
  lowSearch n14_B n14_l6 (by decide +kernel)

def n16_T : Nat := 0x28a828a828a828a8
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n16_B n8_B n8_L (by decide +kernel)
def n16_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n16_s0
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [8,32,0x80,0x800,0x2000]
def n16_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 5 5 2047 5 11 2048 0x100200400801 0x7fffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_d4_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)

def n17_T : Nat := 0x9990999099909990
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n17_B n12_B n12_L (by decide +kernel)
def n17_Z : List SliceD := [(0xf0f,4,[3,0,1],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n17_s0
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[4,7,8,11,12,15],[0,1,2,3,5,6,9,10,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [16,0x80,0x100,0x800,0x1000,0x8000]
def n17_QM : List Nat := [1,2,4,8,32,64,0x200,0x400,0x2000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d4_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4_0 : LevelN true n17_T 4 n17_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_d4 : List (List Nat) := n17_d4_0
theorem n17_l4 : LevelN true n17_T 4 n17_d4 := n17_l4_0
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)

def n18_T : Nat := 0x1e1e1e1e1e1e1e1e
def n18_R : List Nat := [0,1,2]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := []
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by simp [n18_Z]
def n18_C : List (Nat × List (Nat × Nat × Nat)) := []
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,8,16]
def n18_QM : List Nat := [1,32,64,0x80]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 0 0 15 4 4 16 0x1111 0xffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_d1_0 : List (List Nat) := [[w100,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l1_0 : LevelN true n18_T 1 n18_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n18_cfg (LevelN_nil true n18_T 0) rfl rfl (by decide +kernel)
def n18_d1 : List (List Nat) := n18_d1_0
theorem n18_l1 : LevelN true n18_T 1 n18_d1 := n18_l1_0
def n18_x1 := toC16 n18_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len1 : 1 = n18_d1.length := by decide +kernel
def n18_d2_0 : List (List Nat) := [[w67,w100,w104],[w100,w104],[w38,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l2_0 : LevelN true n18_T 2 n18_d2_0 :=
  levelStep_fast (nl := 1) (nx := n18_x1) (hintWords 2 64 [0]) n18_cfg n18_l1 n18_len1 rfl (by decide +kernel)
def n18_d2 : List (List Nat) := n18_d2_0
theorem n18_l2 : LevelN true n18_T 2 n18_d2 := n18_l2_0
def n18_x2 := toC16 n18_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len2 : 3 = n18_d2.length := by decide +kernel
def n18_d3_0 : List (List Nat) := [[w67,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l3_0 : LevelN true n18_T 3 n18_d3_0 :=
  levelStep_fast (nl := 3) (nx := n18_x2) (hintWords 8 21 [0x5458]) n18_cfg n18_l2 n18_len2 rfl (by decide +kernel)
def n18_d3 : List (List Nat) := n18_d3_0
theorem n18_l3 : LevelN true n18_T 3 n18_d3 := n18_l3_0
def n18_x3 := toC16 n18_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len3 : 1 = n18_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 4 :=
  lowSearch n18_B n18_l3 (by decide +kernel)

def n19_T : Nat := 0x8882888288828882
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0xaaaa,4,[2,3,1],true) :=
  mkSlice (w := 1) n19_B n18_B n18_L (by decide +kernel)
def n19_Z : List SliceD := [(0xaaaa,4,[2,3,1],true)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n19_s0
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,7,11,15],[0,2,3,4,5,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,0x80,0x800,0x8000]
def n19_QM : List Nat := [1,4,8,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 4 4 4095 4 12 4096 0x1001001001 0xffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_d4_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l4_0 : LevelN true n19_T 4 n19_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x380555]) n19_cfg (LevelN_nil true n19_T 3) rfl rfl (by decide +kernel)
def n19_d4 : List (List Nat) := n19_d4_0
theorem n19_l4 : LevelN true n19_T 4 n19_d4 := n19_l4_0
def n19_x4 := toC16 n19_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len4 : 1 = n19_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 5 :=
  lowSearch n19_B n19_l4 (by decide +kernel)

def n20_T : Nat := 0xbebebebebebebebe
def n20_R : List Nat := [0,1,2]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := []
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by simp [n20_Z]
def n20_C : List (Nat × List (Nat × Nat × Nat)) := []
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[],[1]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,4,8,16,32,0x80]
def n20_QM : List Nat := [1,64]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 0 0 3 6 2 4 0x555 0xfff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_d1_0 : List (List Nat) := [[w52,w117]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l1_0 : LevelN true n20_T 1 n20_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n20_cfg (LevelN_nil true n20_T 0) rfl rfl (by decide +kernel)
def n20_d1 : List (List Nat) := n20_d1_0
theorem n20_l1 : LevelN true n20_T 1 n20_d1 := n20_l1_0
def n20_x1 := toC16 n20_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len1 : 1 = n20_d1.length := by decide +kernel
def n20_d2_0 : List (List Nat) := [[w67,w92,w117],[w52,w67,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l2_0 : LevelN true n20_T 2 n20_d2_0 :=
  levelStep_fast (nl := 1) (nx := n20_x1) (hintWords 2 64 [0]) n20_cfg n20_l1 n20_len1 rfl (by decide +kernel)
def n20_d2 : List (List Nat) := n20_d2_0
theorem n20_l2 : LevelN true n20_T 2 n20_d2 := n20_l2_0
def n20_x2 := toC16 n20_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len2 : 2 = n20_d2.length := by decide +kernel
def n20_d3_0 : List (List Nat) := [[w67,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l3_0 : LevelN true n20_T 3 n20_d3_0 :=
  levelStep_fast (nl := 2) (nx := n20_x2) (hintWords 4 32 [0xc6]) n20_cfg n20_l2 n20_len2 rfl (by decide +kernel)
def n20_d3 : List (List Nat) := n20_d3_0
theorem n20_l3 : LevelN true n20_T 3 n20_d3 := n20_l3_0
def n20_x3 := toC16 n20_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len3 : 1 = n20_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 4 :=
  lowSearch n20_B n20_l3 (by decide +kernel)

def n21_T : Nat := 0x8bfc8bfc8bfc8bfc
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n21_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s1 : SliceProp true n21_R n21_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n21_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s2 : SliceProp true n21_R n21_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n21_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s3 : SliceProp true n21_R n21_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n21_B n10_B n10_L (by decide +kernel)
def n21_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,3,[2,1,0],true)]
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by
  simp only [n21_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n21_s0
  · exact n21_s1
  · exact n21_s2
  · exact n21_s3
def n21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(1,[]),(2,[]),(1,[(1,0,1)]),(1,[(3,0,2),(1,0,1)]),(1,[(3,0,2)])]
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[2,3,4,5,6,7,8,9,11,15],[0,1,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t :=
  mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x800,0x8000]
def n21_QM : List Nat := [1,2,0x400,0x1000,0x2000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 9 9 63 10 6 64 0x41041041041041 0xfffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_d3_0 : List (List Nat) := [[w67,w82,w123,w131],[w43,w67,w123,w131],[w67,w92,w120,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x1d2]) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
def n21_x3 := toC16 n21_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len3 : 3 = n21_d3.length := by decide +kernel
def n21_d4_0 : List (List Nat) := [[w67,w92,w123,w131],[w67,w82,w92,w104,w131],[w43,w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l4_0 : LevelN true n21_T 4 n21_d4_0 :=
  levelStep_fast (nl := 3) (nx := n21_x3) (hintWords 16 16 [0xb40a953626262222,0xa80495]) n21_cfg n21_l3 n21_len3 rfl (by decide +kernel)
def n21_d4 : List (List Nat) := n21_d4_0
theorem n21_l4 : LevelN true n21_T 4 n21_d4 := n21_l4_0
def n21_x4 := toC16 n21_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len4 : 3 = n21_d4.length := by decide +kernel
def n21_d5_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l5_0 : LevelN true n21_T 5 n21_d5_0 :=
  levelStep_fast (nl := 3) (nx := n21_x4) (hintWords 16 16 [0x4011000000400000,0x5115b11a555955]) n21_cfg n21_l4 n21_len4 rfl (by decide +kernel)
def n21_d5 : List (List Nat) := n21_d5_0
theorem n21_l5 : LevelN true n21_T 5 n21_d5 := n21_l5_0
def n21_x5 := toC16 n21_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_len5 : 1 = n21_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 6 :=
  lowSearch n21_B n21_l5 (by decide +kernel)

def n25_T : Nat := 0x88fa88fa88fa88fa
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := []
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by simp [n25_Z]
def n25_C : List (Nat × List (Nat × Nat × Nat)) := []
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [2,8,16,32,64,0x80,0x800,0x8000]
def n25_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_d3_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
def n25_x3 := toC16 n25_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len3 : 1 = n25_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 :=
  lowSearch n25_B n25_l3 (by decide +kernel)

def n29_T : Nat := 0x6a6a6a6a6a6a6a6a
def n29_R : List Nat := [0,1,2]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,8,32,64]
def n29_QM : List Nat := [1,4,16,0x80]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 15 4 4 16 0x1111 0xffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_d1_0 : List (List Nat) := [[w67,w77]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l1_0 : LevelN true n29_T 1 n29_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n29_cfg (LevelN_nil true n29_T 0) rfl rfl (by decide +kernel)
def n29_d1 : List (List Nat) := n29_d1_0
theorem n29_l1 : LevelN true n29_T 1 n29_d1 := n29_l1_0
def n29_x1 := toC16 n29_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len1 : 1 = n29_d1.length := by decide +kernel
def n29_d2_0 : List (List Nat) := [[w67,w77,w92],[w67,w77],[w31,w67,w92]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2_0 : LevelN true n29_T 2 n29_d2_0 :=
  levelStep_fast (nl := 1) (nx := n29_x1) (hintWords 2 64 [0]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_d2 : List (List Nat) := n29_d2_0
theorem n29_l2 : LevelN true n29_T 2 n29_d2 := n29_l2_0
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 3 = n29_d2.length := by decide +kernel
def n29_d3_0 : List (List Nat) := [[w67,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 :=
  levelStep_fast (nl := 3) (nx := n29_x2) (hintWords 8 21 [0x5458]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 :=
  lowSearch n29_B n29_l3 (by decide +kernel)

def n31_T : Nat := 0x1a1a1a1a1a1a1a1a
def n31_R : List Nat := [0,1,2]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := []
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by simp [n31_Z]
def n31_C : List (Nat × List (Nat × Nat × Nat)) := []
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,16]
def n31_QM : List Nat := [1,4,32,64,0x80]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 0 0 31 3 5 32 0x421 0x7fff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_d1_0 : List (List Nat) := [[w67,w74],[w96,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l1_0 : LevelN true n31_T 1 n31_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n31_cfg (LevelN_nil true n31_T 0) rfl rfl (by decide +kernel)
def n31_d1 : List (List Nat) := n31_d1_0
theorem n31_l1 : LevelN true n31_T 1 n31_d1 := n31_l1_0
def n31_x1 := toC16 n31_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len1 : 2 = n31_d1.length := by decide +kernel
def n31_d2_0 : List (List Nat) := [[w67,w100,w104],[w52,w67,w104],[w67,w77,w104],[w40,w67,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l2_0 : LevelN true n31_T 2 n31_d2_0 :=
  levelStep_fast (nl := 2) (nx := n31_x1) (hintWords 2 64 [2]) n31_cfg n31_l1 n31_len1 rfl (by decide +kernel)
def n31_d2 : List (List Nat) := n31_d2_0
theorem n31_l2 : LevelN true n31_T 2 n31_d2 := n31_l2_0
def n31_x2 := toC16 n31_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len2 : 4 = n31_d2.length := by decide +kernel
def n31_d3_0 : List (List Nat) := [[w67,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l3_0 : LevelN true n31_T 3 n31_d3_0 :=
  levelStep_fast (nl := 4) (nx := n31_x2) (hintWords 4 32 [0xe4]) n31_cfg n31_l2 n31_len2 rfl (by decide +kernel)
def n31_d3 : List (List Nat) := n31_d3_0
theorem n31_l3 : LevelN true n31_T 3 n31_d3 := n31_l3_0
def n31_x3 := toC16 n31_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len3 : 1 = n31_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 4 :=
  lowSearch n31_B n31_l3 (by decide +kernel)

def n32_T : Nat := 0x1aea1aea1aea1aea
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n32_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n32_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n32_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n32_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s4 : SliceProp true n32_R n32_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n32_B n31_B n31_L (by decide +kernel)
def n32_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
  · exact n32_s4
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(1,[]),(0,[]),(3,[])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x1000]
def n32_QM : List Nat := [1,4,16,0x100,0x400,0x2000,0x4000,0x8000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_d5_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5_0 : LevelN true n32_T 5 n32_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x18209092649120c2,0x124c208]) n32_cfg (LevelN_nil true n32_T 4) rfl rfl (by decide +kernel)
def n32_d5 : List (List Nat) := n32_d5_0
theorem n32_l5 : LevelN true n32_T 5 n32_d5 := n32_l5_0
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 1 = n32_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 6 :=
  lowSearch n32_B n32_l5 (by decide +kernel)

def n33_T : Nat := 0x1efe1efe1efe1efe
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n33_B n8_B n8_L (by decide +kernel)
def n33_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n33_s0
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n33_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_d4_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4_0 : LevelN true n33_T 4 n33_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_d4 : List (List Nat) := n33_d4_0
theorem n33_l4 : LevelN true n33_T 4 n33_d4 := n33_l4_0
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)

def n34_T : Nat := 0x3e3e3e3e3e3e3e3e
def n34_R : List Nat := [0,1,2]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := []
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by simp [n34_Z]
def n34_C : List (Nat × List (Nat × Nat × Nat)) := []
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,4,8,16,32]
def n34_QM : List Nat := [1,64,0x80]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 0 0 7 5 3 8 0x1249 0x7fff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_d1_0 : List (List Nat) := [[w92,w110]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l1_0 : LevelN true n34_T 1 n34_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n34_cfg (LevelN_nil true n34_T 0) rfl rfl (by decide +kernel)
def n34_d1 : List (List Nat) := n34_d1_0
theorem n34_l1 : LevelN true n34_T 1 n34_d1 := n34_l1_0
def n34_x1 := toC16 n34_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len1 : 1 = n34_d1.length := by decide +kernel
def n34_d2_0 : List (List Nat) := [[w92,w100,w104],[w28,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l2_0 : LevelN true n34_T 2 n34_d2_0 :=
  levelStep_fast (nl := 1) (nx := n34_x1) (hintWords 2 64 [1]) n34_cfg n34_l1 n34_len1 rfl (by decide +kernel)
def n34_d2 : List (List Nat) := n34_d2_0
theorem n34_l2 : LevelN true n34_T 2 n34_d2 := n34_l2_0
def n34_x2 := toC16 n34_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len2 : 2 = n34_d2.length := by decide +kernel
def n34_d3_0 : List (List Nat) := [[w67,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 :=
  levelStep_fast (nl := 2) (nx := n34_x2) (hintWords 4 32 [0x6c]) n34_cfg n34_l2 n34_len2 rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len3 : 1 = n34_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 4 :=
  lowSearch n34_B n34_l3 (by decide +kernel)

def n35_T : Nat := 0x3cec3cec3cec3cec
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n35_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s1 : SliceProp true n35_R n35_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n35_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s2 : SliceProp true n35_R n35_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n35_B n34_B n34_L (by decide +kernel)
def n35_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n35_s0
  · exact n35_s1
  · exact n35_s2
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(1,[(0,0,2)]),(1,[(2,0,2),(2,1,3)]),(1,[(2,0,2)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def n35_QM : List Nat := [1,2,16,0x100,0x200,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_d3_0 : List (List Nat) := [[w67,w92,w103,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
def n35_d4_0 : List (List Nat) := [[w67,w82,w92,w104,w131],[w67,w92,w104,w131,w141],[w17,w67,w92,w104,w131],[w43,w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 :=
  levelStep_fast (nl := 1) (nx := n35_x3) (hintWords 8 21 [0x22e4410c8]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len4 : 4 = n35_d4.length := by decide +kernel
def n35_d5_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 :=
  levelStep_fast (nl := 4) (nx := n35_x4) (hintWords 16 16 [0x20010000,0x2222229876222201]) n35_cfg n35_l4 n35_len4 rfl (by decide +kernel)
def n35_d5 : List (List Nat) := n35_d5_0
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := n35_l5_0
def n35_x5 := toC16 n35_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len5 : 1 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 6 :=
  lowSearch n35_B n35_l5 (by decide +kernel)

def n36_T : Nat := 0xefe0efe0efe0efe
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_s0 : SliceProp true n36_R n36_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n36_B n10_B n10_L (by decide +kernel)
def n36_Z : List SliceD := [(0x5555,3,[1,2,3],false)]
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n36_s0
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def n36_QM : List Nat := [1,0x100,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_d3_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3_0 : LevelN true n36_T 3 n36_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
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

def n38_T : Nat := 0x3ee03ee03ee03ee
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n38_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n38_B n34_B n34_L (by decide +kernel)
def n38_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n38_s0
  · exact n38_s1
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200]
def n38_QM : List Nat := [1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d4_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xf090]) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
def n38_x4 := toC16 n38_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len4 : 1 = n38_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 :=
  lowSearch n38_B n38_l4 (by decide +kernel)

def n39_T : Nat := 0x3eefcec03eefcec
def n39_R : List Nat := [0,1,2,3,4]
def n39_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s0 : SliceProp true n39_R n39_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n39_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s1 : SliceProp true n39_R n39_T (0xaaaaaaaa,5,[1,2,4,3],false) :=
  mkSlice (w := 1) n39_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s2 : SliceProp true n39_R n39_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n39_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s3 : SliceProp true n39_R n39_T (0xf0f0f0f,6,[0,1,4,3],false) :=
  mkSlice (w := 0) n39_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s4 : SliceProp true n39_R n39_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n39_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s5 : SliceProp true n39_R n39_T (0x55005500,4,[1,2,4],false) :=
  mkSlice (w := 8) n39_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_s6 : SliceProp true n39_R n39_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n39_B n38_B n38_L (by decide +kernel)
def n39_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,4,3],false),(0x33333333,6,[0,3,2,4],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0x55005500,4,[1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n39_s0
  · exact n39_s1
  · exact n39_s2
  · exact n39_s3
  · exact n39_s4
  · exact n39_s5
  · exact n39_s6
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(2,[]),(2,[(2,0,1)]),(6,[]),(5,[]),(2,[(1,0,1)]),(6,[(1,0,3)]),(3,[(1,0,3)]),(2,[(0,1,3),(1,0,1)]),(1,[(0,2,3)]),(3,[(0,2,3),(1,0,3)]),(6,[(2,0,3)]),(1,[(2,2,3)]),(0,[]),(3,[]),(2,[(0,1,3)]),(3,[(0,2,3)])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[]],[2,3,5,6,7,10,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,1,4,8,9,16,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [4,8,32,64,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000,0x1000000,0x2000000]
def n39_QM : List Nat := [1,2,16,0x100,0x200,0x10000,0x100000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 18 18 8191 19 13 8192 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_d5_0 : List (List Nat) := [[w92,w104,w126,w139,w150],[w92,w104,w126,w131,w136,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_0 : LevelN true n39_T 5 n39_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0xaad5acb7aa979a99,0xac]) n39_cfg (LevelN_nil true n39_T 4) rfl rfl (by decide +kernel)
def n39_d5 : List (List Nat) := n39_d5_0
theorem n39_l5 : LevelN true n39_T 5 n39_d5 := n39_l5_0
def n39_x5 := toC16 n39_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len5 : 2 = n39_d5.length := by decide +kernel
def n39_d6_0 : List (List Nat) := [[w92,w104,w131,w139,w150],[w67,w92,w104,w126,w131,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_0 : LevelN true n39_T 6 n39_d6_0 :=
  levelStep_fast (nl := 2) (nx := n39_x5) (hintWords 32 12 [0xc6318c6318c6,0x294a531ce630000,0x181073a00000000,0x14a73c8a0,0x500a5282602c200,0x80a028408551645,0x890b10bc2f81210,0x2908421484]) n39_cfg n39_l5 n39_len5 rfl (by decide +kernel)
def n39_d6 : List (List Nat) := n39_d6_0
theorem n39_l6 : LevelN true n39_T 6 n39_d6 := n39_l6_0
def n39_x6 := toC16 n39_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len6 : 2 = n39_d6.length := by decide +kernel
def n39_d7_0 : List (List Nat) := [[w67,w92,w104,w131,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_0 : LevelN true n39_T 7 n39_d7_0 :=
  levelStep_fast (nl := 2) (nx := n39_x6) (hintWords 32 12 [0x14050140210802,0x1084201005038b2,0x2bc442084210842,0xa424de423de5]) n39_cfg n39_l6 n39_len6 rfl (by decide +kernel)
def n39_d7 : List (List Nat) := n39_d7_0
theorem n39_l7 : LevelN true n39_T 7 n39_d7 := n39_l7_0
def n39_x7 := toC16 n39_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len7 : 1 = n39_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 8 :=
  lowSearch n39_B n39_l7 (by decide +kernel)

def n40_T : Nat := 0x9a9a9a9a9a9a9a9a
def n40_R : List Nat := [0,1,2]
def n40_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
def n40_Z : List SliceD := []
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by simp [n40_Z]
def n40_C : List (Nat × List (Nat × Nat × Nat)) := []
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[[]],[1,3,4,7],[0,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [2,8,16,0x80]
def n40_QM : List Nat := [1,4,32,64]
def n40_C16 := toC16 n40_t.cuts
def n40_K16 := toC16 (n40_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 0 0 15 4 4 16 0x1111 0xffff n40_PM n40_QM n40_C16 n40_K16 := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_d1_0 : List (List Nat) := [[w40,w67]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l1_0 : LevelN true n40_T 1 n40_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n40_cfg (LevelN_nil true n40_T 0) rfl rfl (by decide +kernel)
def n40_d1 : List (List Nat) := n40_d1_0
theorem n40_l1 : LevelN true n40_T 1 n40_d1 := n40_l1_0
def n40_x1 := toC16 n40_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len1 : 1 = n40_d1.length := by decide +kernel
def n40_d2_0 : List (List Nat) := [[w67,w77,w104],[w67,w92,w123],[w40,w67,w92],[w40,w67,w104],[w40,w67]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l2_0 : LevelN true n40_T 2 n40_d2_0 :=
  levelStep_fast (nl := 1) (nx := n40_x1) (hintWords 2 64 [0]) n40_cfg n40_l1 n40_len1 rfl (by decide +kernel)
def n40_d2 : List (List Nat) := n40_d2_0
theorem n40_l2 : LevelN true n40_T 2 n40_d2 := n40_l2_0
def n40_x2 := toC16 n40_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len2 : 5 = n40_d2.length := by decide +kernel
def n40_d3_0 : List (List Nat) := [[w67,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l3_0 : LevelN true n40_T 3 n40_d3_0 :=
  levelStep_fast (nl := 5) (nx := n40_x2) (hintWords 8 21 [0x4688]) n40_cfg n40_l2 n40_len2 rfl (by decide +kernel)
def n40_d3 : List (List Nat) := n40_d3_0
theorem n40_l3 : LevelN true n40_T 3 n40_d3 := n40_l3_0
def n40_x3 := toC16 n40_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len3 : 1 = n40_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 4 :=
  lowSearch n40_B n40_l3 (by decide +kernel)

def n42_T : Nat := 0x8ada8ada8ada8ada
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n42_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xf0f0,3,[3,0,1],true) :=
  mkSlice (w := 4) n42_B n10_B n10_L (by decide +kernel)
def n42_Z : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f0,3,[3,0,1],true)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n42_s0
  · exact n42_s1
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(1,[])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[1,3,4,6,7,9,11,15],[0,2,5,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [2,8,16,64,0x80,0x200,0x800,0x8000]
def n42_QM : List Nat := [1,4,32,0x100,0x400,0x1000,0x2000,0x4000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d4_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4_0 : LevelN true n42_T 4 n42_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0xff90]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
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

def n43_T : Nat := 0xa8dca8dca8dca8dc
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n43_B n31_B n31_L (by decide +kernel)
def n43_Z : List SliceD := [(0xf0f0,4,[3,1,0],true)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n43_s0
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[],[2,3,4,6,7,11,13,15],[0,1,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [4,8,16,64,0x80,0x800,0x2000,0x8000]
def n43_QM : List Nat := [1,2,32,0x100,0x200,0x400,0x1000,0x4000]
def n43_C16 := toC16 n43_t.cuts
def n43_K16 := toC16 (n43_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n43_PM n43_QM n43_C16 n43_K16 := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_d4_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4_0 : LevelN true n43_T 4 n43_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n43_cfg (LevelN_nil true n43_T 3) rfl rfl (by decide +kernel)
def n43_d4 : List (List Nat) := n43_d4_0
theorem n43_l4 : LevelN true n43_T 4 n43_d4 := n43_l4_0
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 1 = n43_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 5 :=
  lowSearch n43_B n43_l4 (by decide +kernel)

def n44_T : Nat := 0xaadaaadaaadaaada
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xf0f0,4,[3,1,0],true) :=
  mkSlice (w := 4) n44_B n31_B n31_L (by decide +kernel)
def n44_Z : List SliceD := [(0xf0f0,4,[3,1,0],true)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(1,0,1)]),(0,[(3,0,1)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,3,4,6,7,9,11,13,15],[0,2,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def n44_QM : List Nat := [1,4,32,0x100,0x400,0x1000,0x4000]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d4_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4_0 : LevelN true n44_T 4 n44_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23011]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_d4 : List (List Nat) := n44_d4_0
theorem n44_l4 : LevelN true n44_T 4 n44_d4 := n44_l4_0
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 :=
  lowSearch n44_B n44_l4 (by decide +kernel)

def n46_T : Nat := 0x2a802a802a802a8
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n46_B n18_B n18_L (by decide +kernel)
def n46_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n46_s0
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[3,5,7,9],[0,1,2,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [8,32,0x80,0x200]
def n46_QM : List Nat := [1,2,4,16,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 4 4 4095 4 12 4096 0x1001001001 0xffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d4_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4_0 : LevelN true n46_T 4 n46_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x380555]) n46_cfg (LevelN_nil true n46_T 3) rfl rfl (by decide +kernel)
def n46_d4 : List (List Nat) := n46_d4_0
theorem n46_l4 : LevelN true n46_T 4 n46_d4 := n46_l4_0
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 1 = n46_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 5 :=
  lowSearch n46_B n46_l4 (by decide +kernel)

def n50_T : Nat := 0x2a8aaa802a8aaa8
def n50_R : List Nat := [0,1,2,3,4]
def n50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,11,27)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n50_B n33_B n33_L (by decide +kernel)
def n50_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n50_s0
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[3,5,7,9,11,13,15,19,21,23,25],[0,1,2,4,6,8,10,12,14,16,17,18,20,22,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [8,32,0x80,0x200,0x800,0x2000,0x8000,0x80000,0x200000,0x800000,0x2000000]
def n50_QM : List Nat := [1,2,4,16,64,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 6 6 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d5_0 : List (List Nat) := [[w67,w92,w104,w131,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l5_0 : LevelN true n50_T 5 n50_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x163400249249]) n50_cfg (LevelN_nil true n50_T 4) rfl rfl (by decide +kernel)
def n50_d5 : List (List Nat) := n50_d5_0
theorem n50_l5 : LevelN true n50_T 5 n50_d5 := n50_l5_0
def n50_x5 := toC16 n50_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len5 : 1 = n50_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 6 :=
  lowSearch n50_B n50_l5 (by decide +kernel)

def n53_T : Nat := 0x89fa89fa89fa89fa
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n53_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n53_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n53_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s3 : SliceProp true n53_R n53_T (0xff00,4,[2,0,1],true) :=
  mkSlice (w := 8) n53_B n34_B n34_L (by decide +kernel)
def n53_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[2,0,1],true)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n53_s0
  · exact n53_s1
  · exact n53_s2
  · exact n53_s3
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[(1,0,1)]),(3,[(2,0,1)]),(3,[]),(0,[]),(1,[]),(2,[(3,1,2)]),(2,[]),(1,[(1,0,1)]),(0,[(1,0,1)]),(2,[(0,1,2)]),(0,[(3,1,2)]),(0,[(0,1,2)]),(1,[(3,0,1)]),(3,[(1,0,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[[]],[1,3,4,5,6,7,8,11,15],[0,2,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,8,16,32,64,0x80,0x100,0x800,0x8000]
def n53_QM : List Nat := [1,4,0x200,0x400,0x1000,0x2000,0x4000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 14 14 127 9 7 128 0x102040810204081 0x7fffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d3_0 : List (List Nat) := [[w43,w67,w97,w104],[w67,w92,w124,w131],[w43,w57,w104,w117],[w55,w92,w117,w131],[w43,w67,w104,w116],[w73,w92,w117,w131],[w43,w57,w92,w117],[w43,w57,w117],[w57,w92,w116,w117],[w75,w92,w117,w131],[w43,w75,w117,w131],[w43,w67,w116,w117]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l3_0 : LevelN true n53_T 3 n53_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x57057a737255]) n53_cfg (LevelN_nil true n53_T 2) rfl rfl (by decide +kernel)
def n53_d3_1 : List (List Nat) := [[w67,w94,w131],[w43,w57,w75,w104],[w43,w67,w104,w118],[w39,w67,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l3_1 : LevelN true n53_T 3 n53_d3_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n53_cfg (LevelN_nil true n53_T 2) rfl rfl (by decide +kernel)
def n53_d3 : List (List Nat) := (n53_d3_0 ++ n53_d3_1)
theorem n53_l3 : LevelN true n53_T 3 n53_d3 := (LevelN_append n53_l3_0 n53_l3_1)
def n53_x3 := toC16 n53_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len3 : 16 = n53_d3.length := by decide +kernel
def n53_d4_0 : List (List Nat) := [[w43,w67,w100,w104,w131],[w67,w92,w104,w125,w131],[w32,w67,w92,w104,w131],[w67,w92,w97,w104,w131],[w37,w67,w92,w104,w131],[w57,w92,w104,w117,w131],[w67,w92,w117,w123,w131],[w42,w67,w92,w104,w131],[w67,w82,w104,w117,w131],[w43,w67,w104,w117,w131],[w34,w67,w92,w117,w131],[w67,w92,w104,w116,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_0 : LevelN true n53_T 4 n53_d4_0 :=
  levelStep_fast (nl := 16) (nx := n53_x3) (hintWords 32 12 [0x1a202319ee13843,0x98a402c0a919c71,0x4842]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_d4_1 : List (List Nat) := [[w27,w67,w92,w104,w131],[w57,w92,w117,w131],[w67,w92,w117,w125,w131],[w42,w67,w92,w117,w131],[w67,w82,w117,w131],[w43,w67,w92,w117,w131],[w43,w67,w117,w131],[w67,w92,w116,w117,w131],[w27,w67,w92,w117,w131],[w54,w67,w82,w131],[w43,w54,w67,w92,w131],[w43,w54,w67,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_1 : LevelN true n53_T 4 n53_d4_1 :=
  levelStep_fast (nl := 16) (nx := n53_x3) (hintWords 32 12 [0xb541400003018e7,0x1213ace33c500,0x560f43a87701ce7,0x3350280028407,0x6334c481209e6c6,0x84a0285852b02c,10]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_d4_2 : List (List Nat) := [[w67,w92,w95,w104,w131],[w67,w92,w104,w115,w131],[w43,w57,w67,w92,w104],[w43,w57,w67,w104],[w55,w67,w92,w104,w131],[w43,w67,w104,w123,w131],[w67,w92,w104,w118,w131],[w26,w67,w92,w104,w131],[w67,w75,w92,w104,w131],[w67,w92,w104,w111,w131],[w43,w67,w75,w104,w131],[w37,w43,w67,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_2 : LevelN true n53_T 4 n53_d4_2 :=
  levelStep_fast (nl := 16) (nx := n53_x3) (hintWords 32 12 [0x514a212b6455083,0x10b8d1442852ab0,0x53882de08215dbc]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_d4_3 : List (List Nat) := [[w43,w67,w104,w111,w131],[w26,w43,w67,w104,w131],[w67,w73,w92,w104,w131],[w67,w92,w93,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4_3 : LevelN true n53_T 4 n53_d4_3 :=
  levelStep_fast (nl := 16) (nx := n53_x3) (hintWords 32 12 [0x1e926de0885]) n53_cfg n53_l3 n53_len3 rfl (by decide +kernel)
def n53_d4 : List (List Nat) := ((n53_d4_0 ++ n53_d4_1) ++ (n53_d4_2 ++ n53_d4_3))
theorem n53_l4 : LevelN true n53_T 4 n53_d4 := (LevelN_append (LevelN_append n53_l4_0 n53_l4_1) (LevelN_append n53_l4_2 n53_l4_3))
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 40 = n53_d4.length := by decide +kernel
def n53_d5_0 : List (List Nat) := [[w67,w92,w100,w104,w131],[w67,w92,w104,w117,w131],[w67,w92,w117,w131],[w54,w67,w92,w131],[w57,w67,w92,w104,w131],[w67,w92,w104,w123,w131],[w67,w82,w104,w131],[w43,w67,w92,w104,w131],[w43,w67,w104,w131],[w34,w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5_0 : LevelN true n53_T 5 n53_d5_0 :=
  levelStep_fast (nl := 40) (nx := n53_x4) (hintWords 64 10 [0xc30c31031030c3,0x4820911903c6384,0x1831860c30c31c3,0x5443c41875074c3,0x996000060c35d6,0xc31c30c30c3682,0x1dc1db0c00030c6,0x8607c001e1dd,0x18c18618c0c60e2,0x430c30c3181046,0x829640418cc0c1,0x8319a9c6112984,0x820820c30db4c3,0x3c3194208a42a02,0xac4184184104a83,0x10bb420ac34d104,0x828c92de58b10b,0x102104104104082,0x834ae0c2082082,0x28e282106b6f182,0x10512b1280a47c4,0xc70282142082102,0x5ca084085cf214a,0xa420820829452a0,0xdad03082082142,0x19808608212dd44,0x82086082]) n53_cfg n53_l4 n53_len4 rfl (by decide +kernel)
def n53_d5 : List (List Nat) := n53_d5_0
theorem n53_l5 : LevelN true n53_T 5 n53_d5 := n53_l5_0
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 10 = n53_d5.length := by decide +kernel
def n53_d6_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l6_0 : LevelN true n53_T 6 n53_d6_0 :=
  levelStep_fast (nl := 10) (nx := n53_x5) (hintWords 32 12 [0x10e261c1e320dc3,0xb5442a10c499242,0xb8846]) n53_cfg n53_l5 n53_len5 rfl (by decide +kernel)
def n53_d6 : List (List Nat) := n53_d6_0
theorem n53_l6 : LevelN true n53_T 6 n53_d6 := n53_l6_0
def n53_x6 := toC16 n53_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len6 : 1 = n53_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 7 :=
  lowSearch n53_B n53_l6 (by decide +kernel)

def n55_T : Nat := 0x1ee01ee01ee01ee
def n55_R : List Nat := [0,1,2,3]
def n55_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n55_B n31_B n31_L (by decide +kernel)
def n55_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n55_s0
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [2,4,8,32,64,0x80,0x100]
def n55_QM : List Nat := [1,16,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n55_C16 := toC16 n55_t.cuts
def n55_K16 := toC16 (n55_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n55_PM n55_QM n55_C16 n55_K16 := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_d4_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l4_0 : LevelN true n55_T 4 n55_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x11a200000]) n55_cfg (LevelN_nil true n55_T 3) rfl rfl (by decide +kernel)
def n55_d4 : List (List Nat) := n55_d4_0
theorem n55_l4 : LevelN true n55_T 4 n55_d4 := n55_l4_0
def n55_x4 := toC16 n55_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len4 : 1 = n55_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 5 :=
  lowSearch n55_B n55_l4 (by decide +kernel)

def n56_T : Nat := 0xabeeabeeabeeabee
def n56_R : List Nat := [0,1,2,3]
def n56_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n56_B n31_B n31_L (by decide +kernel)
def n56_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n56_s0
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[],[1,2,3,5,6,7,8,9,11,13,15],[0,4,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def n56_QM : List Nat := [1,16,0x400,0x1000,0x4000]
def n56_C16 := toC16 n56_t.cuts
def n56_K16 := toC16 (n56_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 5 5 31 11 5 32 0x4210842108421 0x7fffffffffffff n56_PM n56_QM n56_C16 n56_K16 := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_d4_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x23440000]) n56_cfg (LevelN_nil true n56_T 3) rfl rfl (by decide +kernel)
def n56_d4 : List (List Nat) := n56_d4_0
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := n56_l4_0
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 1 = n56_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 5 :=
  lowSearch n56_B n56_l4 (by decide +kernel)

def n86_T : Nat := 0x2a8fffc02a8fffc
def n86_R : List Nat := [0,1,2,3,4]
def n86_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_B : baseOK n86_T n86_R n86_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_s0 : SliceProp true n86_R n86_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n86_B n33_B n33_L (by decide +kernel)
def n86_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false)]
theorem n86_Z_ok : ∀ s ∈ n86_Z, SliceProp true n86_R n86_T s := by
  simp only [n86_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n86_s0
def n86_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n86_t : Tabs := (n86_C.map (mkCut true n86_Z),[],[],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,19,21,23,25],[0,1,16,17,18,20,22,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_tp : TabsP true n86_R n86_T n86_t :=
  mkTabsP (cutsGood n86_Z_ok (by decide +kernel)) (by decide +kernel)
def n86_PM : List Nat := [4,8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x2000000]
def n86_QM : List Nat := [1,2,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n86_C16 := toC16 n86_t.cuts
def n86_K16 := toC16 (n86_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_cfg : DagCfg true n86_R n86_T n86_E n86_t 4 4 16383 18 14 16384 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n86_PM n86_QM n86_C16 n86_K16 := mkDagCfg n86_B n86_tp (by decide +kernel)
def n86_d5_0 : List (List Nat) := [[w67,w92,w104,w131,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_l5_0 : LevelN true n86_T 5 n86_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x3805]) n86_cfg (LevelN_nil true n86_T 4) rfl rfl (by decide +kernel)
def n86_d5 : List (List Nat) := n86_d5_0
theorem n86_l5 : LevelN true n86_T 5 n86_d5 := n86_l5_0
def n86_x5 := toC16 n86_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_len5 : 1 = n86_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n86_L : LowN true n86_R n86_T 6 :=
  lowSearch n86_B n86_l5 (by decide +kernel)

def n87_T : Nat := 0xacacacacacacacac
def n87_R : List Nat := [0,1,2]
def n87_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_B : baseOK n87_T n87_R n87_E = true := by decide +kernel
def n87_Z : List SliceD := []
theorem n87_Z_ok : ∀ s ∈ n87_Z, SliceProp true n87_R n87_T s := by simp [n87_Z]
def n87_C : List (Nat × List (Nat × Nat × Nat)) := []
def n87_t : Tabs := (n87_C.map (mkCut true n87_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_tp : TabsP true n87_R n87_T n87_t :=
  mkTabsP (cutsGood n87_Z_ok (by decide +kernel)) (by decide +kernel)
def n87_PM : List Nat := [4,8,32,0x80]
def n87_QM : List Nat := [1,2,16,64]
def n87_C16 := toC16 n87_t.cuts
def n87_K16 := toC16 (n87_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_cfg : DagCfg true n87_R n87_T n87_E n87_t 0 0 15 4 4 16 0x1111 0xffff n87_PM n87_QM n87_C16 n87_K16 := mkDagCfg n87_B n87_tp (by decide +kernel)
def n87_d2_0 : List (List Nat) := [[w67,w92,w104]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_l2_0 : LevelN true n87_T 2 n87_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n87_cfg (LevelN_nil true n87_T 1) rfl rfl (by decide +kernel)
def n87_d2 : List (List Nat) := n87_d2_0
theorem n87_l2 : LevelN true n87_T 2 n87_d2 := n87_l2_0
def n87_x2 := toC16 n87_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_len2 : 1 = n87_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n87_L : LowN true n87_R n87_T 3 :=
  lowSearch n87_B n87_l2 (by decide +kernel)

def n88_T : Nat := 0x1bb01bb01bb01bb0
def n88_R : List Nat := [0,1,2,3]
def n88_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_B : baseOK n88_T n88_R n88_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_s0 : SliceProp true n88_R n88_T (0x3333,4,[2,3,0],false) :=
  mkSlice (w := 0) n88_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_s1 : SliceProp true n88_R n88_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n88_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_s2 : SliceProp true n88_R n88_T (0xf0f0,3,[3,1,0],true) :=
  mkSlice (w := 4) n88_B n87_B n87_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_s3 : SliceProp true n88_R n88_T (0xff00,3,[2,1,0],true) :=
  mkSlice (w := 8) n88_B n87_B n87_L (by decide +kernel)
def n88_Z : List SliceD := [(0x3333,4,[2,3,0],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true),(0xff00,3,[2,1,0],true)]
theorem n88_Z_ok : ∀ s ∈ n88_Z, SliceProp true n88_R n88_T s := by
  simp only [n88_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n88_s0
  · exact n88_s1
  · exact n88_s2
  · exact n88_s3
def n88_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,2)]),(2,[]),(3,[]),(0,[(2,1,2),(2,0,3)]),(0,[(2,0,2)])]
def n88_t : Tabs := (n88_C.map (mkCut true n88_Z),[],[[],[2]],[4,5,7,8,9,11,12],[0,1,2,3,6,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_tp : TabsP true n88_R n88_T n88_t :=
  mkTabsP (cutsGood n88_Z_ok (by decide +kernel)) (by decide +kernel)
def n88_PM : List Nat := [16,32,0x80,0x100,0x200,0x800,0x1000]
def n88_QM : List Nat := [1,2,4,8,64,0x400,0x2000,0x4000,0x8000]
def n88_C16 := toC16 n88_t.cuts
def n88_K16 := toC16 (n88_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_cfg : DagCfg true n88_R n88_T n88_E n88_t 7 7 511 7 9 512 0x40201008040201 0x7fffffffffffffff n88_PM n88_QM n88_C16 n88_K16 := mkDagCfg n88_B n88_tp (by decide +kernel)
def n88_d3_0 : List (List Nat) := [[w65,w67,w92,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_l3_0 : LevelN true n88_T 3 n88_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [5]) n88_cfg (LevelN_nil true n88_T 2) rfl rfl (by decide +kernel)
def n88_d3 : List (List Nat) := n88_d3_0
theorem n88_l3 : LevelN true n88_T 3 n88_d3 := n88_l3_0
def n88_x3 := toC16 n88_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_len3 : 1 = n88_d3.length := by decide +kernel
def n88_d4_0 : List (List Nat) := [[w64,w67,w92,w104,w131],[w54,w67,w92,w104,w131],[w67,w92,w101,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_l4_0 : LevelN true n88_T 4 n88_d4_0 :=
  levelStep_fast (nl := 1) (nx := n88_x3) (hintWords 16 16 [0x3684201]) n88_cfg n88_l3 n88_len3 rfl (by decide +kernel)
def n88_d4 : List (List Nat) := n88_d4_0
theorem n88_l4 : LevelN true n88_T 4 n88_d4 := n88_l4_0
def n88_x4 := toC16 n88_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_len4 : 3 = n88_d4.length := by decide +kernel
def n88_d5_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_l5_0 : LevelN true n88_T 5 n88_d5_0 :=
  levelStep_fast (nl := 3) (nx := n88_x4) (hintWords 16 16 [0x30b44a8337000100,0x3439044003]) n88_cfg n88_l4 n88_len4 rfl (by decide +kernel)
def n88_d5 : List (List Nat) := n88_d5_0
theorem n88_l5 : LevelN true n88_T 5 n88_d5 := n88_l5_0
def n88_x5 := toC16 n88_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_len5 : 1 = n88_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n88_L : LowN true n88_R n88_T 6 :=
  lowSearch n88_B n88_l5 (by decide +kernel)

def n89_T : Nat := 0xeee2eee2eee2eee2
def n89_R : List Nat := [0,1,2,3]
def n89_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_B : baseOK n89_T n89_R n89_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_s0 : SliceProp true n89_R n89_T (0xf0f,3,[3,0,1],false) :=
  mkSlice (w := 0) n89_B n87_B n87_L (by decide +kernel)
def n89_Z : List SliceD := [(0xf0f,3,[3,0,1],false)]
theorem n89_Z_ok : ∀ s ∈ n89_Z, SliceProp true n89_R n89_T s := by
  simp only [n89_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n89_s0
def n89_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n89_t : Tabs := (n89_C.map (mkCut true n89_Z),[],[],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_tp : TabsP true n89_R n89_T n89_t :=
  mkTabsP (cutsGood n89_Z_ok (by decide +kernel)) (by decide +kernel)
def n89_PM : List Nat := [2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n89_QM : List Nat := [1,4,8,16,0x100,0x1000]
def n89_C16 := toC16 n89_t.cuts
def n89_K16 := toC16 (n89_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_cfg : DagCfg true n89_R n89_T n89_E n89_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff n89_PM n89_QM n89_C16 n89_K16 := mkDagCfg n89_B n89_tp (by decide +kernel)
def n89_d3_0 : List (List Nat) := [[w67,w92,w104,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_l3_0 : LevelN true n89_T 3 n89_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 [0]) n89_cfg (LevelN_nil true n89_T 2) rfl rfl (by decide +kernel)
def n89_d3 : List (List Nat) := n89_d3_0
theorem n89_l3 : LevelN true n89_T 3 n89_d3 := n89_l3_0
def n89_x3 := toC16 n89_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_len3 : 1 = n89_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n89_L : LowN true n89_R n89_T 4 :=
  lowSearch n89_B n89_l3 (by decide +kernel)

def n90_T : Nat := 0x257a8fc0257a8fc
def n90_R : List Nat := [0,1,2,3,4]
def n90_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_B : baseOK n90_T n90_R n90_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_s0 : SliceProp true n90_R n90_T (0xaa00aa,4,[1,2,4],false) :=
  mkSlice (w := 1) n90_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_s1 : SliceProp true n90_R n90_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n90_B n88_B n88_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_s2 : SliceProp true n90_R n90_T (0xc0c0c0c,3,[4,3,0],true) :=
  mkSlice (w := 2) n90_B n87_B n87_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_s3 : SliceProp true n90_R n90_T (0x30303030,3,[4,3,0],true) :=
  mkSlice (w := 4) n90_B n87_B n87_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_s4 : SliceProp true n90_R n90_T (0xff00ff,5,[1,2,4,0],false) :=
  mkSlice (w := 0) n90_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_s5 : SliceProp true n90_R n90_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n90_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_s6 : SliceProp true n90_R n90_T (0xffff0000,4,[3,0,1,2],true) :=
  mkSlice (w := 16) n90_B n89_B n89_L (by decide +kernel)
def n90_Z : List SliceD := [(0xaa00aa,4,[1,2,4],false),(0x33333333,6,[0,3,2,4],false),(0xc0c0c0c,3,[4,3,0],true),(0x30303030,3,[4,3,0],true),(0xff00ff,5,[1,2,4,0],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,4,[3,0,1,2],true)]
theorem n90_Z_ok : ∀ s ∈ n90_Z, SliceProp true n90_R n90_T s := by
  simp only [n90_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n90_s0
  · exact n90_s1
  · exact n90_s2
  · exact n90_s3
  · exact n90_s4
  · exact n90_s5
  · exact n90_s6
def n90_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(2,[]),(3,[]),(5,[]),(0,[]),(6,[]),(1,[])]
def n90_t : Tabs := (n90_C.map (mkCut true n90_Z),[],[],[2,3,4,5,6,7,11,13,15,16,17,18,20,22,25],[0,1,8,9,10,12,14,19,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_tp : TabsP true n90_R n90_T n90_t :=
  mkTabsP (cutsGood n90_Z_ok (by decide +kernel)) (by decide +kernel)
def n90_PM : List Nat := [4,8,16,32,64,0x80,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x100000,0x400000,0x2000000]
def n90_QM : List Nat := [1,2,0x100,0x200,0x400,0x1000,0x4000,0x80000,0x200000,0x800000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n90_C16 := toC16 n90_t.cuts
def n90_K16 := toC16 (n90_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_cfg : DagCfg true n90_R n90_T n90_E n90_t 7 7 131071 15 17 131072 0x400020001000080004000200010000800040002000100008000400020001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n90_PM n90_QM n90_C16 n90_K16 := mkDagCfg n90_B n90_tp (by decide +kernel)
def n90_d6_0 : List (List Nat) := [[w67,w92,w104,w131,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_l6_0 : LevelN true n90_T 6 n90_d6_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [0x6265b000c029144a,0x5a5144da8a2b1c76,0xb42]) n90_cfg (LevelN_nil true n90_T 5) rfl rfl (by decide +kernel)
def n90_d6 : List (List Nat) := n90_d6_0
theorem n90_l6 : LevelN true n90_T 6 n90_d6 := n90_l6_0
def n90_x6 := toC16 n90_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_len6 : 1 = n90_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n90_L : LowN true n90_R n90_T 7 :=
  lowSearch n90_B n90_l6 (by decide +kernel)

def n117_T : Nat := 0xcb44cbcccb888a
def n117_R : List Nat := [0,1,2,3,4,5]
def n117_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,0,16),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_B : baseOK n117_T n117_R n117_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s0 : SliceProp true n117_R n117_T (0xaaaa0000aaaa,4,[3,5,2,1],true) :=
  mkSlice (w := 1) n117_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s1 : SliceProp true n117_R n117_T (0xcccccccccccccccc,8,[2,0,4,3,5],false) :=
  mkSlice (w := 2) n117_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s2 : SliceProp true n117_R n117_T (0xf0f0f0f0f0f0f0f0,6,[1,0,4,5,3],false) :=
  mkSlice (w := 4) n117_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s3 : SliceProp true n117_R n117_T (0xf000f000f000f00,5,[1,0,4,5],false) :=
  mkSlice (w := 8) n117_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s4 : SliceProp true n117_R n117_T (0x4444444444444444,6,[2,3,4,5],false) :=
  mkSlice (w := 2) n117_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s5 : SliceProp true n117_R n117_T (0x505050505050505,7,[1,3,4,5],false) :=
  mkSlice (w := 0) n117_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s6 : SliceProp true n117_R n117_T (0x5050505050505050,5,[1,4,5,3],false) :=
  mkSlice (w := 4) n117_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s7 : SliceProp true n117_R n117_T (0x55005500550055,5,[1,2,4,5],false) :=
  mkSlice (w := 0) n117_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s8 : SliceProp true n117_R n117_T (0x500050005000500,4,[1,4,5],false) :=
  mkSlice (w := 8) n117_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s9 : SliceProp true n117_R n117_T (0x555500005555,5,[5,1,2,3],false) :=
  mkSlice (w := 0) n117_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s10 : SliceProp true n117_R n117_T (0x5555000055550000,6,[5,3,2,1],true) :=
  mkSlice (w := 16) n117_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s11 : SliceProp true n117_R n117_T (0xaaaa0000aaaa0000,4,[3,5,2,1],true) :=
  mkSlice (w := 17) n117_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s12 : SliceProp true n117_R n117_T (0x55555555,5,[4,1,2,3],false) :=
  mkSlice (w := 0) n117_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s13 : SliceProp true n117_R n117_T (0x5555555500000000,6,[4,3,2,1],true) :=
  mkSlice (w := 32) n117_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s14 : SliceProp true n117_R n117_T (0xc3c3c3c3c3c3c3c3,6,[1,0,4,5,3],false) :=
  mkEqSlice (src := 1) (dst := 2) n117_B n86_B n86_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s15 : SliceProp true n117_R n117_T (0xc0c0c0c0c0c0c0c,6,[0,4,3,5],false) :=
  mkSlice (w := 2) n117_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s16 : SliceProp true n117_R n117_T (0xc0c0c0c0c0c0c0c0,5,[0,4,5,3],false) :=
  mkSlice (w := 6) n117_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s17 : SliceProp true n117_R n117_T (0xcc33cc33cc33cc33,7,[1,0,4,2,5],false) :=
  mkEqSlice (src := 1) (dst := 3) n117_B n90_B n90_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s18 : SliceProp true n117_R n117_T (0xc000c000c000c00,4,[0,4,5],false) :=
  mkSlice (w := 10) n117_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s19 : SliceProp true n117_R n117_T (0xcccc0000cccc,6,[2,0,5,3],false) :=
  mkSlice (w := 2) n117_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s20 : SliceProp true n117_R n117_T (0xcccc0000cccc0000,4,[0,2,3,5],false) :=
  mkSlice (w := 18) n117_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s21 : SliceProp true n117_R n117_T (0xcccccccc00000000,5,[2,0,4,3],false) :=
  mkSlice (w := 34) n117_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s22 : SliceProp true n117_R n117_T (0xf000f000f000f000,5,[1,0,4,5],false) :=
  mkSlice (w := 12) n117_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s23 : SliceProp true n117_R n117_T (0xf0f00000f0f0,5,[1,0,5,3],false) :=
  mkSlice (w := 4) n117_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s24 : SliceProp true n117_R n117_T (0xf0f00000f0f0000,5,[3,5,1,0],true) :=
  mkSlice (w := 16) n117_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s25 : SliceProp true n117_R n117_T (0xf0f0f0f,5,[1,0,4,3],false) :=
  mkSlice (w := 0) n117_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s26 : SliceProp true n117_R n117_T (0xf0f0f0f00000000,5,[3,4,1,0],true) :=
  mkSlice (w := 32) n117_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s27 : SliceProp true n117_R n117_T (0xff000000ff,5,[1,0,5,2],false) :=
  mkSlice (w := 0) n117_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s28 : SliceProp true n117_R n117_T (0xf0000000f00,4,[1,0,5],false) :=
  mkSlice (w := 8) n117_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s29 : SliceProp true n117_R n117_T (0xff0000,4,[2,0,1],true) :=
  mkSlice (w := 16) n117_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s30 : SliceProp true n117_R n117_T (0xff00ff,5,[1,0,4,2],false) :=
  mkSlice (w := 0) n117_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s31 : SliceProp true n117_R n117_T (0xff00000000,4,[2,0,1],true) :=
  mkSlice (w := 32) n117_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s32 : SliceProp true n117_R n117_T (0xffff0000,5,[2,3,0,1],true) :=
  mkSlice (w := 16) n117_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s33 : SliceProp true n117_R n117_T (0xffff00000000,7,[3,0,2,1],true) :=
  mkSlice (w := 32) n117_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_s34 : SliceProp true n117_R n117_T (0xffff000000000000,5,[3,2,0,1],true) :=
  mkSlice (w := 48) n117_B n56_B n56_L (by decide +kernel)
def n117_Z : List SliceD := [(0xaaaa0000aaaa,4,[3,5,2,1],true),(0xcccccccccccccccc,8,[2,0,4,3,5],false),(0xf0f0f0f0f0f0f0f0,6,[1,0,4,5,3],false),(0xf000f000f000f00,5,[1,0,4,5],false),(0x4444444444444444,6,[2,3,4,5],false),(0x505050505050505,7,[1,3,4,5],false),(0x5050505050505050,5,[1,4,5,3],false),(0x55005500550055,5,[1,2,4,5],false),(0x500050005000500,4,[1,4,5],false),(0x555500005555,5,[5,1,2,3],false),(0x5555000055550000,6,[5,3,2,1],true),(0xaaaa0000aaaa0000,4,[3,5,2,1],true),(0x55555555,5,[4,1,2,3],false),(0x5555555500000000,6,[4,3,2,1],true),(0xc3c3c3c3c3c3c3c3,6,[1,0,4,5,3],false),(0xc0c0c0c0c0c0c0c,6,[0,4,3,5],false),(0xc0c0c0c0c0c0c0c0,5,[0,4,5,3],false),(0xcc33cc33cc33cc33,7,[1,0,4,2,5],false),(0xc000c000c000c00,4,[0,4,5],false),(0xcccc0000cccc,6,[2,0,5,3],false),(0xcccc0000cccc0000,4,[0,2,3,5],false),(0xcccccccc00000000,5,[2,0,4,3],false),(0xf000f000f000f000,5,[1,0,4,5],false),(0xf0f00000f0f0,5,[1,0,5,3],false),(0xf0f00000f0f0000,5,[3,5,1,0],true),(0xf0f0f0f,5,[1,0,4,3],false),(0xf0f0f0f00000000,5,[3,4,1,0],true),(0xff000000ff,5,[1,0,5,2],false),(0xf0000000f00,4,[1,0,5],false),(0xff0000,4,[2,0,1],true),(0xff00ff,5,[1,0,4,2],false),(0xff00000000,4,[2,0,1],true),(0xffff0000,5,[2,3,0,1],true),(0xffff00000000,7,[3,0,2,1],true),(0xffff000000000000,5,[3,2,0,1],true)]
theorem n117_Z_ok : ∀ s ∈ n117_Z, SliceProp true n117_R n117_T s := by
  simp only [n117_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n117_s0
  · exact n117_s1
  · exact n117_s2
  · exact n117_s3
  · exact n117_s4
  · exact n117_s5
  · exact n117_s6
  · exact n117_s7
  · exact n117_s8
  · exact n117_s9
  · exact n117_s10
  · exact n117_s11
  · exact n117_s12
  · exact n117_s13
  · exact n117_s14
  · exact n117_s15
  · exact n117_s16
  · exact n117_s17
  · exact n117_s18
  · exact n117_s19
  · exact n117_s20
  · exact n117_s21
  · exact n117_s22
  · exact n117_s23
  · exact n117_s24
  · exact n117_s25
  · exact n117_s26
  · exact n117_s27
  · exact n117_s28
  · exact n117_s29
  · exact n117_s30
  · exact n117_s31
  · exact n117_s32
  · exact n117_s33
  · exact n117_s34
def n117_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(6,[]),(20,[]),(3,[]),(11,[]),(12,[]),(16,[]),(4,[]),(7,[]),(9,[]),(24,[]),(21,[]),(5,[]),(10,[]),(13,[]),(1,[]),(19,[]),(33,[]),(4,[(1,0,1)]),(29,[]),(23,[]),(31,[]),(30,[]),(1,[(1,0,3)]),(33,[(1,0,2)]),(28,[]),(3,[(1,1,2)]),(2,[(1,1,2)]),(29,[(3,1,2)]),(25,[]),(22,[(2,0,1)]),(3,[(2,0,1)]),(18,[]),(24,[(2,2,3)]),(34,[(3,2,3)]),(32,[(3,2,3)]),(9,[(1,2,3)]),(16,[(1,0,1)]),(32,[(3,2,3),(1,0,1)]),(19,[(1,0,3)]),(2,[(2,0,1)]),(21,[(1,0,3)]),(5,[(0,0,2)]),(6,[(0,0,1)]),(9,[(2,2,3)]),(18,[(1,0,1)]),(2,[(1,1,2),(0,4,5)]),(2,[(0,3,4),(1,1,2)]),(26,[(2,2,3),(1,1,3)]),(4,[(2,0,1)]),(6,[(0,1,3)]),(4,[(1,0,1),(0,1,2)]),(4,[(0,1,2),(1,0,1)]),(12,[(1,2,3)]),(4,[(1,0,1),(3,1,2)]),(6,[(2,1,3),(2,2,4)]),(6,[(2,1,3)]),(2,[(1,1,2),(3,4,5)]),(4,[(3,1,2),(1,0,1)]),(6,[(0,2,3)]),(23,[(0,2,3)]),(32,[(1,0,1),(3,2,3)]),(4,[(1,0,1),(0,1,3)]),(4,[(0,1,3),(1,0,1)]),(5,[(2,1,3)]),(4,[(1,0,1),(3,1,3)]),(6,[(2,2,3),(2,1,4)]),(6,[(2,2,3)]),(2,[(2,3,4),(1,1,2)]),(23,[(2,2,3)]),(4,[(3,1,3),(1,0,1)]),(13,[(1,1,2)]),(22,[(1,1,2)]),(4,[(0,1,2)]),(5,[(0,1,2)]),(21,[(1,1,2)]),(4,[(3,1,2)]),(7,[(3,2,3)]),(4,[(0,1,3)]),(5,[(0,1,3),(2,0,4)]),(5,[(0,1,3)]),(4,[(3,1,3)]),(7,[(2,2,3)]),(4,[(0,2,3)]),(5,[(0,2,3)]),(33,[(3,1,3)]),(33,[(3,1,3),(1,0,2)]),(26,[(2,2,3)]),(2,[(0,3,4)]),(16,[(0,2,3)]),(32,[(1,0,1)]),(13,[(3,1,3),(1,1,2)]),(10,[(0,0,1),(1,1,2)]),(16,[(2,2,3)]),(2,[(2,3,4)]),(10,[(1,1,2)]),(4,[(1,0,1),(0,3,4)]),(22,[]),(27,[]),(32,[]),(33,[(3,0,3),(3,1,3)]),(10,[(0,0,1),(2,3,4)]),(10,[(0,0,1)]),(31,[(3,1,2)]),(29,[(0,1,2)]),(32,[(1,1,2)]),(22,[(1,1,2),(0,0,4)]),(3,[(1,1,2),(0,0,4)]),(34,[(1,0,2)]),(29,[(0,1,2),(1,0,3)]),(30,[(1,1,2)]),(10,[(0,1,3)]),(13,[(0,1,3)]),(26,[]),(22,[(0,0,3)]),(3,[(0,0,3)]),(3,[(2,0,3)]),(8,[]),(34,[]),(6,[(2,0,3)]),(23,[(2,0,3)]),(2,[(2,0,4)]),(2,[(0,0,1)]),(2,[(0,0,2)]),(34,[(1,0,1)]),(34,[(3,0,3),(1,0,1)]),(34,[(3,0,3)]),(5,[(0,1,2),(2,0,4)]),(5,[(0,0,1)]),(6,[(0,0,3)]),(5,[(3,0,1)]),(13,[(3,1,3)]),(17,[(1,1,2)]),(13,[(1,1,2),(3,1,3)]),(5,[(0,0,3)]),(25,[(1,1,2)]),(16,[(1,0,1),(0,3,4)]),(5,[(2,1,2)]),(29,[(1,0,1)]),(16,[(1,0,1),(0,2,3)]),(16,[(0,2,3),(1,0,1)]),(2,[(1,1,2),(0,3,4)]),(2,[(1,1,2),(2,3,4)]),(32,[(1,0,1),(1,2,4)]),(26,[(1,1,3)]),(16,[(3,0,1)]),(2,[(3,1,2)]),(30,[(3,1,2)]),(23,[(0,0,3)]),(3,[(3,1,2)]),(10,[(3,1,3)]),(22,[(3,1,2)]),(17,[(3,1,2)]),(10,[(1,1,2),(3,1,3)]),(18,[(3,0,1)]),(33,[(1,0,2),(0,3,4)]),(15,[]),(14,[]),(10,[(3,2,3)]),(33,[(3,2,3)]),(33,[(3,0,3)]),(33,[(1,0,2),(3,0,3)]),(2,[(0,0,4)]),(33,[(3,0,3),(1,0,2)]),(17,[]),(17,[(3,0,3)]),(2,[(2,0,2)]),(3,[(2,0,2)]),(10,[(3,1,2)]),(32,[(2,0,1)]),(34,[(3,0,1)]),(12,[(2,2,3)]),(2,[(0,0,3)]),(6,[(0,0,2)]),(33,[(1,0,2),(3,3,4)]),(21,[(2,0,3)]),(23,[(0,0,2)]),(7,[(1,2,3)]),(1,[(0,3,4),(1,0,3)]),(2,[(2,0,3)]),(10,[(1,1,2),(0,0,1)]),(1,[(1,0,3),(0,3,4)]),(24,[(0,0,1),(2,2,4)]),(33,[(3,0,2)]),(24,[(0,0,1)]),(5,[(2,1,3),(2,0,4)]),(33,[(3,0,2),(1,0,2)]),(33,[(1,0,2),(2,3,4)]),(26,[(2,0,1)]),(32,[(3,0,1)]),(12,[(3,2,3)]),(5,[(2,0,3)]),(4,[(1,1,2)]),(4,[(2,1,2)]),(1,[(0,3,4)])]
def n117_t : Tabs := (n117_C.map (mkCut true n117_Z),[],[[]],[1,3,7,11,15,16,17,19,22,23,26,27,30,31,32,33,35,38,39,42,46,48,49,51,54,55],[0,2,4,5,6,8,9,10,12,13,14,18,20,21,24,25,28,29,34,36,37,40,41,43,44,45,47,50,52,53,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_tp : TabsP true n117_R n117_T n117_t :=
  mkTabsP (cutsGood n117_Z_ok (by decide +kernel)) (by decide +kernel)
def n117_PM : List Nat := [2,8,0x80,0x800,0x8000,0x10000,0x20000,0x80000,0x400000,0x800000,0x4000000,0x8000000,0x40000000,0x80000000,0x100000000,0x200000000,0x800000000,0x4000000000,0x8000000000,0x40000000000,0x400000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x40000000000000,0x80000000000000]
def n117_QM : List Nat := [1,4,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x40000,0x100000,0x200000,0x1000000,0x2000000,0x10000000,0x20000000,0x400000000,0x1000000000,0x2000000000,0x10000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x800000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def n117_C16 := toC16 n117_t.cuts
def n117_K16 := toC16 (n117_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_cfg : DagCfg true n117_R n117_T n117_E n117_t 196 196 274877906943 26 38 274877906944 0x4000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001000000000400000000100000000040000000010000000004000000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n117_PM n117_QM n117_C16 n117_K16 := mkDagCfg n117_B n117_tp (by decide +kernel)
def n117_d5_0 : List (List Nat) := [[w46,w52,w131,w146,w155,w159],[w52,w86,w127,w146,w155,w159],[w52,w86,w130,w146,w155,w159],[w52,w92,w132,w146,w155],[w18,w52,w146,w155,w159],[w52,w92,w128,w146,w159],[w18,w50,w67,w146,w150,w159],[w52,w86,w130,w146,w150,w160],[w18,w52,w70,w146,w150,w159],[w18,w52,w146,w150,w160],[w19,w67,w86,w146,w150,w159],[w19,w67,w86,w146,w155,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l5_0 : LevelN true n117_T 5 n117_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 128 9 [0x3870c58305ebd2ac,0x2e6cd92a5366db36,0x364e952c062952ae,0x2ab16172e366e1c3,0x1b2a6cd9b36]) n117_cfg (LevelN_nil true n117_T 4) rfl rfl (by decide +kernel)
def n117_d5_1 : List (List Nat) := [[w18,w67,w86,w146,w155,w159],[w13,w19,w92,w146,w155,w159],[w11,w18,w92,w146,w155,w159],[w18,w60,w67,w86,w146,w150],[w18,w59,w67,w86,w146,w159],[w18,w67,w86,w146,w150,w160],[w18,w67,w86,w146,w150,w161],[w3,w18,w67,w86,w146,w150],[w18,w67,w84,w146,w150,w159],[w3,w67,w84,w92,w146,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l5_1 : LevelN true n117_T 5 n117_d5_1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 256 8 [0xb0b709098d]) n117_cfg (LevelN_nil true n117_T 4) rfl rfl (by decide +kernel)
def n117_d5 : List (List Nat) := (n117_d5_0 ++ n117_d5_1)
theorem n117_l5 : LevelN true n117_T 5 n117_d5 := (LevelN_append n117_l5_0 n117_l5_1)
def n117_x5 := toC16 n117_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len5 : 22 = n117_d5.length := by decide +kernel
def n117_d6_0 : List (List Nat) := [[w52,w86,w131,w146,w150,w155,w159],[w52,w88,w131,w146,w155,w159],[w52,w86,w131,w146,w155,w159],[w52,w92,w127,w146,w155,w159],[w23,w52,w92,w146,w155,w159],[w52,w92,w130,w146,w155,w159],[w25,w52,w92,w146,w155,w159],[w52,w92,w131,w142,w146,w155,w159],[w52,w92,w131,w143,w155,w159],[w52,w92,w104,w131,w132,w155],[w11,w92,w104,w131,w155,w159],[w18,w52,w104,w131,w155,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_0 : LevelN true n117_T 6 n117_d6_0 :=
  levelStep_fast (nl := 22) (nx := n117_x5) (hintWords 256 8 [0x2525260202201c1c,0x25222d2525c42525,0x2c2c27272525251d,0x1b021c1c1c02251d,0x2626131c1c1c021b,0x2ec5022e25250226,0x2f2f090933332ec6,0x252535c534092525,0x251d360925092209,0x9091d2537251b1b,0x3a3939c736252525,0x253b2e253b25253a,0x3c3c1d25253b2525,0x9093e3d30300909,0x9272740c6c8093f,0x3636273609250941,0xc9253636252e3642,0x3e46454544440909,0x2e3647362727472e,0x2525092525252626,0xa0a1c1c1b1b0202,0x270909020a0a0202,0x6061b1b49494e4e,0x1d2e0a0a06060a0a,0x1b001c09001d1dc7,0xa02020909000000,0x9090909c809500a,0x624]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_1 : List (List Nat) := [[w52,w92,w131,w145,w155,w159],[w52,w92,w104,w128,w131,w159],[w50,w67,w92,w130,w146,w150,w159],[w52,w86,w131,w146,w150,w159,w160],[w52,w67,w86,w130,w146,w150,w159],[w18,w52,w67,w146,w150,w159],[w4,w67,w92,w131,w146,w150,w159],[w52,w92,w131,w146,w148,w150,w159],[w18,w52,w70,w104,w131,w150,w159],[w92,w121,w131,w155,w159],[w46,w67,w92,w131,w146,w150,w159],[w67,w86,w92,w127,w146,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_1 : LevelN true n117_T 6 n117_d6_1 :=
  levelStep_fast (nl := 22) (nx := n117_x5) (hintWords 256 8 [0x26151c1c1b1b0202,0x5353240909022624,0x1dc91d2e1b1b4949,0xcbc6595920cbca1d,0x5a405809cc090958,0x5a36365b5b40ca09,0x36090909c8270909,0x10904365c0909cd,0x1c1c1c1ccc20361d,0x26262626091b1b09,0x1c1c1c1c26262626,0x1c1c1c1c1c1c1c1b,0x1b091b091b091c1c,0x47b6e6e6e6e1b09,0xce0b09267c09]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_2 : List (List Nat) := [[w19,w67,w92,w146,w150,w159],[w67,w92,w132,w146,w150],[w8,w67,w92,w131,w146,w150,w159],[w46,w67,w92,w131,w146,w155,w159],[w92,w127,w146,w149,w155,w159],[w92,w130,w146,w149,w155,w159],[w92,w131,w142,w149,w155,w159],[w67,w86,w92,w127,w146,w155,w159],[w67,w86,w92,w130,w146,w155,w159],[w19,w67,w92,w146,w155,w159],[w67,w92,w132,w146,w155],[w18,w67,w92,w146,w155,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_2 : LevelN true n117_T 6 n117_d6_2 :=
  levelStep_fast (nl := 22) (nx := n117_x5) (hintWords 256 8 [0x90936360b0b0909,0x253825177e7e35ce,0x404253825382538,0x2525382525380404,0x404040436363636,0x404040425252525,0x40404042525254e,0x2c091b0215010904,0x89892f89092526c4,0x3a1b8a2f092f092f,0x2f252f252f2f3609,0x308d8d308c09258b,0x1b2509418e098e09,0x903090309030308f,0x1b1b2525261b2636,0x1b1b1b1b251c1b1b,0x33891c1c1c251b90,0x9c63c8dcf0b09c5,0xb0b0909d109d091,0x98935093636251b,0x7e7e252535cf2509,0xc725382525382514,0x1b38252538362538,0x36252525381b1b1b,0x252e1b1b2e363636,0x4e361b1b36252525,0x91b251b25252525,0x1b252540910909d2,0x98dc84009090936,0x5b5b40d009095b09,0x365b3636]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_3 : List (List Nat) := [[w67,w83,w92,w146,w155,w159],[w67,w92,w128,w146,w159],[w8,w67,w92,w131,w146,w155,w159],[w13,w19,w92,w104,w131,w155,w159],[w11,w18,w92,w104,w131,w155,w159],[w60,w67,w86,w92,w130,w146,w150],[w18,w60,w67,w92,w146,w150],[w47,w67,w92,w146,w150,w159],[w45,w58,w67,w92,w131,w150,w159],[w67,w76,w92,w131,w146,w150,w159],[w18,w58,w67,w92,w146,w150,w159],[w18,w67,w86,w130,w146,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_3 : LevelN true n117_T 6 n117_d6_3 :=
  levelStep_fast (nl := 22) (nx := n117_x5) (hintWords 256 8 [0x1b1b5b361b1b4736,0x3636090925252e16,0x2543c92543252543,0x431b1b1b1b43251b,0x2525252525432543,0x363636362e1b1b2e,0x25252553251b1b25,0x91b261c1b361b36,0xd20902d1091b251c,0x3640720909d37209,0x90909365b363609,0x95a5a5b5b40d309,0x5a09090909363609,0x8b0402365b36365a,0x7509595aca3f]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_4 : List (List Nat) := [[w18,w67,w86,w146,w150,w159],[w22,w67,w86,w92,w130,w150,w159],[w67,w92,w130,w133,w146,w150,w159],[w67,w92,w133,w146,w150,w159],[w5,w22,w67,w92,w130,w150,w159],[w67,w92,w130,w146,w153],[w18,w22,w67,w92,w146,w150,w159],[w18,w67,w70,w92,w146,w150,w159],[w11,w18,w67,w92,w146,w150,w159],[w15,w18,w67,w92,w146,w150,w159],[w67,w84,w92,w130,w146,w150,w159],[w67,w84,w92,w146,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_4 : LevelN true n117_T 6 n117_d6_4 :=
  levelStep_fast (nl := 22) (nx := n117_x5) (hintWords 256 8 [0xd4d0ca5ab65a0909,0x36365b5a5a5ad3d5,0x590904b05a09d7d6,0x595a5a3c3c3c3c04,0x3d5f045959595959,0xb2b2b236b0635b3d,0x40404b2b2b2b2b2,0xb2b2b2b2b2b2b204,0x40404b221b2b2b2,0x4b2045bb9b95b04,0x4040404b2b2b2b2,0x90909ccd8b0595a,0x3659095909b0d8d2,0x72ba72baba74b0d8,0x5a36215a3609095a,0xd9725a]) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6_5 : List (List Nat) := [[w67,w68,w92,w131,w146,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l6_5 : LevelN true n117_T 6 n117_d6_5 :=
  levelStep_fast (nl := 22) (nx := n117_x5) (hintWords 2 64 []) n117_cfg n117_l5 n117_len5 rfl (by decide +kernel)
def n117_d6 : List (List Nat) := ((n117_d6_0 ++ (n117_d6_1 ++ n117_d6_2)) ++ (n117_d6_3 ++ (n117_d6_4 ++ n117_d6_5)))
theorem n117_l6 : LevelN true n117_T 6 n117_d6 := (LevelN_append (LevelN_append n117_l6_0 (LevelN_append n117_l6_1 n117_l6_2)) (LevelN_append n117_l6_3 (LevelN_append n117_l6_4 n117_l6_5)))
def n117_x6 := toC16 n117_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len6 : 61 = n117_d6.length := by decide +kernel
def n117_d7_0 : List (List Nat) := [[w67,w92,w113,w131,w150,w159],[w10,w92,w104,w131,w155,w159],[w52,w92,w131,w146,w150,w155,w159],[w52,w88,w104,w131,w155,w159],[w52,w92,w131,w146,w155,w159],[w52,w92,w104,w127,w131,w155,w159],[w23,w52,w92,w104,w131,w155,w159],[w52,w92,w104,w130,w131,w155,w159],[w25,w52,w92,w104,w131,w155,w159],[w52,w92,w104,w131,w154,w155,w159],[w50,w67,w92,w131,w146,w150,w159],[w52,w67,w86,w131,w146,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_0 : LevelN true n117_T 7 n117_d7_0 :=
  levelStep_fast (nl := 61) (nx := n117_x6) (hintWords 256 8 [0x1000100020002,0x2000000020002,0x101000200020200,0x500090909090101,0x101070707070005,0x5050001040101,0x5050001010101,0x500050009090909,0x1c001c1b00091b1b,0x1b001b1b1b1b,0x1b1b1b001b000a00,0x81b1b1b1b1b1b,0x1b1b080808080800,0x1b00001b1b1b1b1b,0x1b00001b1b1b1b1b,0x1d001d1b1b1b1b,0x25131c1c1b1b0202,0x707252513131315,0x261313c413130725,0x2222250707252613,0x252020251d091d09,0x29021d0228272721,0x2a1d1d1d1d020229,0x20a000803002a,0x8000800220008,0x23000a00000800,0xa030a030a030a24,0x30a030a0a0a0303,0xa1d2b22c52b22,0x242223220a0a000e,0x23240a0a000e000a,0xa0a0e000a2423,0x1b131b1309020202,0x13131c021c021309,0x1313131313132615,0x2609131326130913,0x26c51313260202c6,0x2e26132613132613,0xc81d091dc7090d32,0x2cbca1d091dc909,0x1d1d0248021d021d,0x800494909091d1d,0x1b1b091109000809,0xa0a034a03090a0a,0x20d0922cc090209,0x900000909c7094b,0x906094c090a,0x1b001b0a1d240909,0x3030a001b0a1b08,0x900002202020a4d,0x60a0a0f4c0a0a09,0xa1b1b49490909cd,0xa4d0a0a0a0a4d0a,0x900091d1dc81d2e,0x49490909242400,0x1b09ce0900080908,0x4f0809030924241b,0x90209242403cf09,0xc90951020d0922d0,0xa00000909090909,0x909060924090609,0x306000608000624,0x4c06220202065203,0xd10a06000e00060a,0x1b1b494909090909,0x1d2e520624242424,0x9060924241d1dca,0x1d5455540a0a06,0x23030a0a0a0a004c,0x22020a1d1d0a0a03,0xa0a0a09230902,0x207000a0e060000,0x213090404090202,0x362a2a36250b0b25,0x707020229292020,0x20721d202210702,0x204040201010102,0x202070213010101,0x2c6c40229292020,0x210207070702d302,0x21d402]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_1 : List (List Nat) := [[w52,w67,w92,w130,w146,w150,w159],[w25,w52,w67,w92,w146,w150,w159],[w52,w67,w92,w131,w144,w146,w150,w159],[w11,w67,w92,w104,w131,w150,w159],[w52,w92,w104,w131,w138,w150,w159],[w18,w52,w67,w104,w131,w150,w159],[w52,w67,w92,w131,w145,w150,w159],[w52,w72,w92,w104,w131,w150,w159],[w85,w92,w104,w131,w150,w155,w159],[w88,w92,w104,w131,w139,w150,w159],[w85,w92,w104,w131,w155,w159],[w88,w92,w104,w131,w139,w155,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_1 : LevelN true n117_T 7 n117_d7_1 :=
  levelStep_fast (nl := 61) (nx := n117_x6) (hintWords 256 8 [0x90909093c3c095a,0x3d5b5b3d405959d2,0x93c5a3c36363636,0x9c92709095a0909,0x909090957360909,0x9410940d4d5093f,0x3636043604365d36,0x936362136423636,0x5f5f214444365e09,0x363636465b5b4647,0x36202036445e4436,0x472136363636ca27,0x36d6133621364736,0x3609571d02d73661,0x1000900000036,0x900040004,0xce00000400060000,0x900090009090000,0x900000000,0x9090003000006,0x902000000200029,0x209d80209020202,0x60664640909090c,0x9cf240909090950,0x950090965060909,0x7066609090909d5,0x209040409020202,0x615646415020101,0x902020702060606,0x202d02402292902,0x9020206,0x40062090004,0x29000300000006,0x20000000e000020,0x90968685206,0x91b1b091c151c09,0xa090a0009090900,0x909080808081b1b,0x1b091b09491b491b,0x696969690909,0x509050a09090909,0x146a6a0a0505080a,0x6c0a0a0a6b262614,0x1b1b1b0a146c6c6c,0x1b1c09d91c09091b,0x9091b1b1b1b0909,0x909090a09090909,0x1b1b091b49491b09,0x808080808091b1b,0x91b091b1b080808,0x1b491b491b491b1b,0x91b091b091b0949,0x1b0000696969691b,0xa091b1b091b0202,0xa091b000a000909,0x80808060a6d0a0a,0x2614146a6a0a0000,0x6c6c0a0a0a0a6b26,0xa140a6c6c0a0a0a]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_2 : List (List Nat) := [[w92,w131,w139,w146,w155,w159],[w92,w104,w127,w139,w155,w159],[w23,w92,w104,w139,w155,w159],[w67,w92,w121,w131,w150,w159],[w12,w67,w92,w104,w131,w150,w159],[w63,w67,w92,w104,w131,w150,w159],[w67,w92,w114,w131,w150,w159],[w17,w67,w92,w146,w150,w155,w159],[w67,w88,w92,w131,w146,w150,w159],[w67,w86,w92,w131,w146,w150,w155,w159],[w67,w92,w127,w146,w150,w159],[w23,w67,w92,w146,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_2 : LevelN true n117_T 7 n117_d7_2 :=
  levelStep_fast (nl := 61) (nx := n117_x6) (hintWords 256 8 [0x91b1b1b1b1b091b,0x1b1b1b1b1b1b1b1b,0x6f14136f13141314,0x91b1b1b1b1b1b1b,0x1b1b091b1b1b1b1b,0x1b1c1b1c1b1b1b1b,0x1b1b1b1b1b1b091b,0x1b1b1b1b1b1b1b1b,0x491b6f14146f1b1b,0x9090909091b49,0x6d6a0a00000a0900,0x9091b09091b6a6d,0x1b091b004b001b,0x909491b491b0a00,0x90909091b1b1b09,0x9000900000000,0x1b1b1b1b000a000a,0x1b1b1b1b1b1b,0x1b1b1b091b1b1b1b,0x1b1b1b1b1b1b1b1b,0x1400000a0a1b0000,0x1b001b6a6d6d6a0a,0x1b1b00001b1b1b00,0x1b00001b001b1b1b,0xa000a001b001b00,0x101010202020200,0x202020204040201,0x20202020202d915,0x409010101010202,0x707070707070904,0x104010101010707,0x101010101010101,0x409040904090409,0x200000215151515,0x409040101040909,0x300000505000904,0x606090909090406,0x2066475750909,0x401010400000300,0x5050009040309,0x909000006060306,0x909060605050909,0x1000100020002,0x2000000020002,0x101000200020200,0x500090909090101,0x101060606060005,0x5050001040101,0x5050001010101,0x500050009090909,0x141b0b0b09091b1b,0x760414042504761b,0x1b1b131336362525,0x79791a7913787978,0x713261326131376,0x7a761b141b760713,0x1414141478787a14,0x25022502172a2a17,0x2525252625142525,0x425040909250b25,0x2525da0101250904,0x252a252525020202,0x5b25252526131336,0x2c5b5b25140b2d5b,0x915c4022625142c,0xb0725250b26250b,0x933093304db7625,0x3333090933090933,0x909330909333333,0x909090909330933,0x2525353333db09dc,0x9095b7d7d5b2525,0x90909330909090b,0x2533253609090909,0x172525337d335b33,0x404040404252525,0x404041404040404,0x404040404040404,0x404040404040404,0x212539252539dd36,0x3925253904040404,0x404253925392525,0x2514252525250404,0x40404045b7d7d5b,0x2525040404040404,0x2525]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_3 : List (List Nat) := [[w67,w92,w131,w142,w146,w150,w159],[w19,w67,w92,w104,w131,w150,w159],[w67,w92,w131,w143,w150,w159],[w67,w92,w104,w131,w132,w150],[w92,w98,w104,w131,w155,w159],[w67,w92,w120,w131,w155,w159],[w67,w82,w92,w146,w155,w159],[w17,w67,w92,w146,w155,w159],[w67,w88,w92,w131,w146,w155,w159],[w92,w131,w146,w149,w155,w159],[w67,w86,w92,w131,w146,w155,w159],[w67,w92,w127,w146,w155,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_3 : LevelN true n117_T 7 n117_d7_3 :=
  levelStep_fast (nl := 61) (nx := n117_x6) (hintWords 256 8 [0x1c01152502011b1b,0x140202021c1c0202,0x9252625de072576,0x2d04250409040925,0x102255b5b1b1b02,0x2a25011c02020202,0x25b1c25021c3625,0x909040000042514,0x904030004010104,0x60c0c0600050500,0x7f7f090909090909,0x1709090909dc0980,0x20202020202020a,0x202020101010102,0x902020202020202,0xa01010101090909,0x1070707070a0a0a,0x909090401010101,0x162090909090909,0xa01010101010101,0x40a4e0a4e0a0a0a,0x4e04040404040404,0xa4e0a0a4e0a4e0a,0x40404040404040a,0xa0a0a0606060604,0x404dd040404040a,0x404040404040404,0x404040404040404,0x9090a0a0a4e0404,0x8080808091b0000,0x800000809090909,0x91c00096f08086f,0x1b091b0009001c,0x90a0000000900,0x909090909090009,0x6f14146f14000014,0x909090909000009,0x20202020014006f,0x21c1c1c1c021302,0x202020202090202,0x1c1c020202020215,0x1326130909090902,0x21c022613266f26,0x21c021c021c0902,0x9090909091c021c,0x826f14146f090909,0x909820909820909,0x982268282130982,0x982098263090982,0x909830909130909,0x909090925090909,0x2613268282263609,0x82142613266f2613,0x146f8214826f8214,0x781b1b131b1b6f14,0x1b1b1b0b1b090909,0x1b25761b14251b13,0x26137836141b8636,0x1b1b1b1b78131378,0x137813781a131378,0x261313261b1b7626,0x1b76261326132613,0x14141b5c1b141b14,0x2502250225021414,0x14c5132525251525,0x250b252525252625,0x2509251b251b0909,0x257d252525df1c1c,0x5b25252526131336,0x25252514250b2d5b,0x261b25142c2c5b5b,0x1c1c1c1c1b1b1b1b,0x1c1c1c1c261c261c,0x2626262626262626,0x1b0d1c1b1c1c1b1c,0x1be11b1b1b1b1be0,0xe21c1c1c1c1b1b1b,0x1c1c1c1c1c1c1c1c,0x1c1c1c1c1c1c191c,0x2028b8b8b8b1c1c,0x202020202022626,0x21c1c1b1bc62602,0x261b0909261c1c15,0xb26250226090b1b,0x261b26367d263625,0x22e261c1c02761b,0x330909332ee42ee3,0x90933090933c709,0x909330933e03333,0x909090933093325,0x25353333e309e509,0x95b7d7d5b252525,0x909092509090b09,0x5b33253325360909,0x2525142525337d33,37]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_4 : List (List Nat) := [[w23,w67,w92,w146,w155,w159],[w67,w92,w130,w146,w155,w159],[w25,w67,w92,w146,w155,w159],[w67,w92,w131,w142,w146,w155,w159],[w19,w67,w92,w104,w131,w155,w159],[w67,w92,w131,w143,w155,w159],[w67,w92,w104,w131,w132,w155],[w92,w104,w131,w138,w155,w159],[w18,w67,w92,w104,w131,w155,w159],[w67,w92,w131,w145,w155,w159],[w67,w83,w92,w104,w131,w155,w159],[w67,w92,w104,w128,w131,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_4 : LevelN true n117_T 7 n117_d7_4 :=
  levelStep_fast (nl := 61) (nx := n117_x6) (hintWords 256 8 [0x251b391b1b251b1b,0x1b1b251b14251b25,0x25251b090909141b,0x2539e63625251b25,0x1b1b1b39c8253925,0x392539252525391b,0x2525253b1b1b2e25,0x255b7d7d5b251425,0x7d1b5b1b14251b25,0x9093c252525251b,0x93c09093cc9093c,0x93c093ce13c3c09,0x9093c09093c5b09,0x3ce409e709090909,0x36365b5b5b5b403c,0x909094109093636,0x3c5b360909250909,0x36363c363c363c5b,0x441b361b3636365b,0x361be8361b36361b,0x3636251b481b1b1b,0x90909e92536361b,0x1b44ca3644363644,0x445b3636441b1b1b,0x5b471b1b2e364436,0x48363636365b5b5b,0x1b36361b5b1b5b36,0x2363636361b4836,0x1c192502021b1bcb,0x21ce21c02021c1c,0x25ea262576142502,0x1b091b0925092526,0x251b1b25022d2525,0x251c1c02255b5b25,0x5b1c25021c36257d,0xeb001b1b09251402,0x1c1c1b0909021100,0x1b091b03001b,0x804a09064c4c060a,0xa09090a09090909,0x909e509807f7f0a,0x20202020a140909,0x20202090202cc02,0x202021c1c1c1c02,0x90909020202020a,0xa0a0a021c1c0209,0x21c02267d265b0a,0x90909090909021c,0x21c025b09090909,0xa0a0a1c021c021c,0x1bcd0a4e0a0a4e0a,0x1b1b4e1b0a4e490a,0xa4e060a4e4e1b1b,0x1b49491b0a0a0a0a,0x60606064e1b1b4e,0x14761b1b0a0a0a0a,0x1b061b141b141be6,0x4e1b4e0a1b0a1b06,0xa0a4e1b4e1b4e1b,0x9090988514f880a,0x6409ce0000090909,0x906060606640000,0x1c00090909090909,0x6640000641c0900,0x9001b0009060606,0x96409000009091b,0x900090909,0x60006000900090a,0xce00ec0002020900,0x91b1c1c1b090902,0x1b0a00000a091b03,0xcf4f090909060603,0x909640909090950,0x950060664640909,0x2066409090909e7,0x90202d002020202,0x1c1c1c1c02020202,0x202020215020202,0x21c1c0209090909,0x606060626642664,0x90909021c021c02,0x909090964090909,0x1c021c021c021c02,0x2000206060606,0x64061b1b06495206,0x1b091b1c1c1b1b1b,0x3090a00000a031b,0x142e06061b1b0906,0xa530a0a531414e8,0x531b0a53490a1bd1,0x1b1b530a0a1b0a0a,0x1b0a530a53531b1b,0x530a0a0a0a1b4949,0x1b06060606531b1b,0xe914761b1b0a1b0a,0x61b061b141b141b,0xa0a0a53531b1b53,0x1b531b53]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_5 : List (List Nat) := [[w59,w67,w92,w120,w131,w159],[w59,w67,w82,w92,w146,w159],[w17,w59,w67,w92,w146,w159],[w59,w67,w86,w92,w131,w146,w159],[w17,w60,w67,w92,w146,w150,w159],[w60,w67,w86,w92,w131,w146,w150,w159],[w60,w67,w92,w130,w146,w150],[w18,w60,w67,w92,w104,w131,w150],[w67,w92,w104,w131,w147,w150],[w31,w67,w92,w130,w146,w150,w159],[w17,w67,w82,w146,w150,w159],[w67,w92,w119,w131,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_5 : LevelN true n117_T 7 n117_d7_5 :=
  levelStep_fast (nl := 61) (nx := n117_x6) (hintWords 256 8 [0x215929215021502,0x1509090909029393,0x202020202151515,0x202020202029393,0x902939302020202,0x292139294090909,0x293029309020293,0x963090909090993,0x6392929509090909,0x6395639595828295,0x982098209820982,0x982098282828282,0x909830909130909,0x9282829236090909,0x8216829492139294,0x7896139679969a96,0x9696967696090909,0x1336769616369613,0x967913929279131a,0x9278167916797996,0x1378789696781378,0x1392969676921378,0x9616967692139213,0x202152592250215,0x992939302020202,0x292097696929609,0x9692969236169236,0x9c029b9293930276,0x720909170486049b,0x2a2a36361786361e,0x5c7a7a1713070717,0x1313787879171479,0x131713762a782a78,0x7209483607365c17,0x36093609ed761636,0x409090909363636,0x5b3636363c3c363c,0x3c093c093c363636,0x3c3c3c09093c0909,0x909093c09093c3c,0x3c3ced09ee090909,0x4109095b5b5b5b40,0x3c5b3c5b09090909,0x909090902020606,0x664757506060906,0x6464090909090909,0x202020909ee091e,0x404040101010102,0x202020202020204,0x401010101020202,0x706060606040404,0x401010101070707,0x101010101010101,0x404040404040401,0x593c590606060604,0x59211e595904593c,0x3d59595959590959,0x3659592a59593d59,0x595a5a3c3c3c3c36,0x43d3d5f04597259,0x404090404040404,0x404040404040404,0x404090909090404,0x909090909090404,0x904090409090909,0x409090909090909,0x6304040404040404,0x102020202636363,0x202020202010101,0x202020202020202,0x909090101010102,0x606060707070709,0x101040101010106,0x901010101010101,0x609090909090909,0x60606]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_6 : List (List Nat) := [[w67,w81,w92,w146,w150,w159],[w48,w67,w92,w146,w150,w159],[w58,w67,w82,w92,w146,w150,w159],[w16,w67,w92,w146,w150,w159],[w17,w67,w92,w135,w146,w150,w159],[w67,w92,w135,w146,w150,w159],[w17,w67,w92,w130,w146,w150,w159],[w17,w67,w86,w146,w150,w159],[w17,w67,w92,w144,w146,w150,w159],[w67,w92,w99,w131,w146,w150,w159],[w67,w92,w112,w131,w150,w159],[w58,w67,w91,w92,w131,w146,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_6 : LevelN true n117_T 7 n117_d7_6 :=
  levelStep_fast (nl := 61) (nx := n117_x6) (hintWords 256 8 [0x909090909090909,0x909090909090909,0x909090909090909,0x909ef0909a20909,0x5a5a5a3609090909,0x3636365a5b5a5b5a,0x3636365a5b5a5b36,0x93636365b363636,0x3636360436093636,0x3616363636363616,0x909093636363636,0x3609360936093609,0x3609363609363609,0x5e5b5e5e5e5e3609,0x3616363636365e5b,0x363636365e5b5e5b,0xa3a3363636363616,0x8207820782098209,0x8217821482958282,0xa382a3828209822a,0x3609820904048282,0x404040404040782,0x404040404040416,0x3604040404040404,0x404040436363636,0x3636363636363636,0x5e5b040404043636,0x404363636365e5b,0x3636040404040404,0x1704360476043636,0x5b04040404042a04,0x4042a0404041404,0x1776761417787678,0x2117040407210709,0x79171479047a7a04,0x3636171404040404,0x436363636363636,0x3636363636363604,0x936363636363636,0x5a04045a36a23636,0x363636365a5b5a5b,0x72360404363636a4,0x5b04040436363636,0xa436043636045b04,0x43636365b363604,0x4090409043c0409,0x43d045b04045959,0x90978097836042a,0x409210709090909,0x479096309040904,0x404040404636304,0x47a0404047a0404,0x40404040404047a,0x407780778040404,0x7978767678047a7a,0x407047678767876,0x707070707070707,0x7a047a047a047a04,0x40407041a791a79,0x404363604040404,0x7876783636040404,0x707071776761417,0x79042a0707040407,0x2a047a7a7a791714,0x3636362a3617147a,0x2a022a0236363636,0x40436040909362a,0x362a252a01013609,0x361eac3602023625,0x101010202020236,0x202020202020201,0x102020202020202,0x709090909010101,0x707360707070709,0x101040101010136,0x901010101010101,0x909090909090909,0x2a0236360c0c3636,0x36f0010409aeae02]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_7 : List (List Nat) := [[w45,w67,w92,w131,w146,w150,w159],[w25,w67,w91,w92,w146,w150],[w67,w91,w92,w104,w131,w153],[w24,w67,w92,w146,w150,w159],[w67,w92,w134,w146,w150,w159],[w18,w67,w92,w104,w146,w150,w159],[w7,w67,w92,w104,w131,w150,w159],[w67,w92,w130,w146,w149,w150,w159],[w58,w67,w92,w130,w146,w150,w159],[w67,w86,w92,w130,w146,w150,w159],[w67,w92,w131,w146,w151,w159],[w67,w92,w131,w146,w147,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_7 : LevelN true n117_T 7 n117_d7_7 :=
  levelStep_fast (nl := 61) (nx := n117_x6) (hintWords 256 8 [0x7010107022af102,0x909360404042a09,0xad36252a0b253636,0x14f0070736070101,0x707070707172aaf,0x213674743607b007,0x3674172a36adad36,0x936743636743674,0x7474363674363674,0x3636743636747474,0x3636363636363636,0x3636363636747436,0x7436361636363636,0x5e36363636213674,0x5b5e5b5e5b5e7474,0x606060606745b74,0x674060674060303,0x603060306067474,0x7406067477060606,0x306b2067474b206,0x317037303740603,0x7474030303030374,0x73030374741e7417,0x404040474030364,0x101070404040404,0x404040401010101,0x202360404040404,0x202010101010202,0x202020202020202,0x707070701010101,0x101070707070707,0x101010101010101,0x202020215151515,0x101010104040404,0x202020202020202,0x404040407040202,0x707070701010101,0x101360707070736,0x404040401010101,0x101040404043604,0x101010101010101,0x41e090936151536,0x45a5a041e5a5a04,0x501e095a09505a04,0x5a5a5a5a5a1e5050,0x1e090936365b5a5a,0xa4362a5a365a5b5a,0x40606020000021e,0x9040409040101,0x606030701000505,0x706060606060101,0x7575b4b41e070606,0x5959593c5a3c0664,0x3c3c3ce13d3c593c,0x59595a5a595a093c,0x5f0441590959095a,0x5936593d593d5959,0x3cd25959363d5936,0x3c3c3c093c093c5a,0x3c363c363c5b3c3d,0x3c3c593c593c3c09,0x3c093f3cf2093c3c,0xd23c5a3c36b50404,0x5959ed9c9ce4d45a,0x972725a5a09095a,0x5a365a5b5a3d5a5a,0x5af4f35a5a5a362a,0x9c04045af55a5959,0x40404020202029c,0x202020101010104,0x402020202020202,0x101010404040407,0x707070707070701,0x404040401040107,0x101040404045b04,0x1515010101010101,0x404020202021515,0x202010101010404,0x202020202020202,0x101040404040704,0x707360707360101,0x436040104010707,0x104040404040404,0x3601010101010101,0x153615]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_8 : List (List Nat) := [[w5,w67,w92,w130,w146,w150,w159],[w18,w67,w92,w131,w146,w150,w159],[w22,w67,w92,w131,w146,w150,w159],[w25,w67,w92,w130,w146,w150],[w18,w67,w92,w130,w146,w150,w159],[w18,w67,w92,w146,w150,w159],[w22,w67,w92,w130,w146,w150,w159],[w22,w67,w92,w146,w150,w159],[w67,w92,w131,w146,w153,w159],[w67,w83,w92,w146,w150,w159],[w25,w67,w92,w146,w153,w159],[w25,w67,w92,w144,w146,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_8 : LevelN true n117_T 7 n117_d7_8 :=
  levelStep_fast (nl := 61) (nx := n117_x6) (hintWords 256 8 [0xf6595a593c593c59,0x595b3d59595959f7,0x59162a5959633d59,0x5a3c3c3c3c363659,0x59f8b6595a59595a,0x20909023d3d5f04,0x421045a09090909,0x2101017209090904,0x4070704250b0b25,0x909090909090909,0x9215a0909090909,0x936365b5b212109,0x2a750963095b091e,0x902636321367509,0x409210707720209,0x409090409010104,0x4010104250b0b25,0x90404090904043c,0x904040909090909,0x4090404b0040421,0x404090404090409,0xb00436045b046304,0x404090404637204,0x904040404040404,0x5b04040404040404,0x9090904040404f9,0x404040909090909,0x909090909090904,0x404040921090909,0x409045b5b5b5b04,0x404040409090909,0x95a09093c09093c,0x3d5b5b3db3595972,0x909090936363604,0x909090909090909,0x5b5bb3f309095a09,0x5b095b09fa093636,0xfcfb09365b213609,0x5a5a72fd09090909,0x436635b5b63b3b3,0x9b35a0936362a5a,0x5b09f2095a09d540,0x9a43609a46309e7,0xb35a5a5af45aee36,0x36365a5b5b5b5a63,0x5a5b5a6336362a5a,0x2aa42a36362a5a36,0x5a723c09093ca436,0x59043d725b3dfe5a,0x909093c093c3636,0x5a09090909090909,0x5b09b0f8b0f509fa,0x5b5b5b0404043d09,0x3c3672363636365b,0x725a5a72723c7272,0x3d72723d090909ff,0x5a3c363672590404,0x5b3c3c59593c413c,0x3c72363c413d3c41,0x5a3d5a59595a4136,0x593d36725a365a5b,0x365972593636593d,0x21b2bb363d727236,0x4040404040421b2,0x6014b2140bb20404,0x404170436b236b2,0xb14040404040404,0x36167d7d1736140b,0x404041704040404,0x40404f936040404,0x404040404040404,0xb25b0b3604040404,0x47365e3616361636,0x36e85b3621040436,0x404363636361616,0x1621160404161604,0x362a5e0936165b5b,0x5b5e165e04045e36,0x1636362a5e36365e,0x36042a0436045b04,0x404040404362a2a,0x404041604040404,0x4045b0404040404,0x40436363636f936,0x3636363636360404,0x404040436363636,0x363636365b5b5b5b,0x404040404043616,0x3636363604040404,0x404040404040404,0x5f0404045f040404,0x404040404045f04,0x3644364436440404,0x3644045f5f043644,0x3636363636364436,0x5e46045f5f043621,0x3636360436045e5b,0x5f045f0436]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_9 : List (List Nat) := [[w67,w92,w131,w146,w148,w150,w159],[w7,w67,w92,w131,w146,w150,w159],[w67,w92,w131,w146,w152,w159],[w18,w20,w67,w92,w131,w150,w159],[w20,w67,w92,w131,w153,w159],[w18,w34,w67,w92,w104,w150,w159],[w18,w67,w92,w131,w145,w150,w159],[w18,w21,w67,w92,w131,w150,w159],[w18,w67,w70,w92,w104,w131,w150,w159],[w67,w70,w92,w104,w131,w150,w159],[w11,w18,w67,w92,w104,w131,w150,w159],[w18,w67,w92,w104,w107,w131,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_9 : LevelN true n117_T 7 n117_d7_9 :=
  levelStep_fast (nl := 61) (nx := n117_x6) (hintWords 512 7 [0x804020b809ae02,0x804020a16c0436,0xd9ac071b1d82e36,0x2408091b02404ac,0x404361b0106c04,0x44a36058940202,0x9ad00010040402,0x100804108246c36,0x1c0201038241217,0x1c0e011282c1625,0x2f17814008040e07,0x1c6c070381c0e17,0x1d4ea36038786c07,0x82e145a2d04236,0x100804020080402,0x80402008040201,0x80402010080402,0x40804020100e04,0x1c0e07038040201,0x46c070381c0e36,0x100804020100204,0x40204020100836,0x40201008040201,0x7808360a8546c01,0x24040904808081e,0x2c5a09020101209,0x7808b0038105a0b,0x241209520243c1e,0x2a95409048241209,0x103c633a9d558ac,0x100804020100804,0x100804020100804,0x2c80804020100804,0x100804020856421,0x2c9520b5902c16b2,0x100804022b164ac,0x2f43cac0582c160b,0x100804022b02cbd,0x2b00804020100804,0x241204022c8160b,0x290b409020100804,0x24120904824ea75,0x78c6bf5faf8b409,0x241209010241202,0x780201020240804,0x180c040a990c815,0x241209048241206,0x18c8640f0781209,0x241209521681206,0x780806320241206,0x241209048240862,0x2cc809020101209,0x78080603010c80b,0x241209520243c1e,0x241209048241209,0x190ea7503018c864,0x2412d8010001206,0x480000fb,0x400040000c0009,0x20001200,0x240006000180000,0x3f1d809000240409,0x2d010021e]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7_10 : List (List Nat) := [[w6,w18,w67,w92,w104,w131,w150,w159],[w67,w92,w104,w130,w131,w153]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l7_10 : LevelN true n117_T 7 n117_d7_10 :=
  levelStep_fast (nl := 61) (nx := n117_x6) (hintWords 256 8 [0xb25a1e01060c1e04,0xb204040404b2b2b2,0xb204040404b2b2b2,0x40404b2b2b2b2b2,0x4b221b2b2b2b204,0x464b9b964040404,0x40404040404b204,0x40404040404f904,0xb2b2b204b2040404,0x4040404b2]) n117_cfg n117_l6 n117_len6 rfl (by decide +kernel)
def n117_d7 : List (List Nat) := (((n117_d7_0 ++ n117_d7_1) ++ (n117_d7_2 ++ (n117_d7_3 ++ n117_d7_4))) ++ ((n117_d7_5 ++ (n117_d7_6 ++ n117_d7_7)) ++ (n117_d7_8 ++ (n117_d7_9 ++ n117_d7_10))))
theorem n117_l7 : LevelN true n117_T 7 n117_d7 := (LevelN_append (LevelN_append (LevelN_append n117_l7_0 n117_l7_1) (LevelN_append n117_l7_2 (LevelN_append n117_l7_3 n117_l7_4))) (LevelN_append (LevelN_append n117_l7_5 (LevelN_append n117_l7_6 n117_l7_7)) (LevelN_append n117_l7_8 (LevelN_append n117_l7_9 n117_l7_10))))
def n117_x7 := toC16 n117_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len7 : 122 = n117_d7.length := by decide +kernel
def n117_d8_0 : List (List Nat) := [[w67,w92,w131,w146,w150,w159],[w49,w67,w92,w104,w131,w150,w159],[w10,w67,w92,w104,w131,w150,w159],[w51,w67,w92,w104,w131,w150,w159],[w52,w92,w104,w131,w139,w150,w159],[w52,w92,w104,w131,w150,w155,w159],[w52,w92,w104,w131,w155,w159],[w52,w67,w92,w131,w146,w150,w159],[w52,w67,w92,w104,w130,w131,w150,w159],[w25,w52,w67,w92,w104,w131,w150,w159],[w57,w92,w104,w131,w139,w150,w159],[w92,w104,w131,w139,w150,w155,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_0 : LevelN true n117_T 8 n117_d8_0 :=
  levelStep_fast (nl := 122) (nx := n117_x7) (hintWords 256 8 [0x904040213020702,0x20d140202010102,0x1809170216020d15,0x701010709180404,0x716071707140715,0x9040904090d0d04,0x1501151904090419,0x1514150116011701,0x8090909090017,0x90100c401090904,0x9000909090d0409,0x9000a0009000b00,0x9060909000c09,0x9000900090009,0x9000000090909,0x808000900090900,0x500090909090808,0x909171717170005,0x5050009090909,0x5050017171717,0x500050009090909,0x400090404080400,0x404040401000104,0x4000b00040004,0x404000c0404000a,0x400040009000906,0x800000004000400,0x908000800c51a,0x404040404040009,0x808000505000404,0x404040404040808,0x404040400050500,0x404040400050500,0x606060005000500,0x100010604000806,0x400040609000406,0x6000b000a000906,0x600060606060a00,0x600060006000600,0x606000006000000,0x1e0c1e0006060600,0x505000c170c170c,0x171e1e0606060600,0x6000505001e1e1e,0x600050500060606,0x905000500060606,0x90020001f000909,0x900090809000820,0x8090800000700,0x8000014000800,0x202009201f1f2008,0x709000700090909,0x808080005050009,0x2020212021202008,0x505000720000700,0x808201f201f2000,0x2009200900050500,0x9000e00210000,0x5000500000c090c,0x15001508000a0a0a,0x81a0008080022,0x8000800110a08,0x7000a000a08,0x2224002300080a08,0x3080308030803,0x308000805080508,0x240a07030007000a,0xd22c60d22032303,0xe050e050d001d,0x22070a0007000a0d,0x50e051100242223,0xa0021000a11000e,0x808002423232421,0xe050f000e051100,0x808000c0a0c000a,0x8080d0808080808,0x8110808c5080808,0x808080808080808,0x808080808080808,0x8080808080808c7,0xd0d0d0dc80d0d08,0xc90d0f0f0d0d0e0e,0xcdcc0f0fcbca0e0e,0x2020707070e0f0e,0x904130413090902,0x1301020102ce1309,0x1314131313151313,0x1316131313171315,0x702020707020217,0x202091302210902,0xc613130202070207,0x57130213131302c8,0x1313071309131302,0x1313070202cf0709,0x2107130713071307,0xd009210921090d32,0x2600228d1210921,0x60486028024802d2,0x46262040909090c,0x900080908090900,0x9040409090909d3,0x606060663646463,0x2095109090c09,0x90900080902d409,0x5606090909cb2409,0x94f080907090909,0x921d609020909d5,0x90909d00951020d,0x906090005050009,0x400040667090906,0x6040604080806,0x20600d700060216,0x202065206070608,0x50e0506000c0621,0x9060c0909110006,0x404090462620409,0x606066364646309,0x20061f06090c0906,0x6060606cc240620,0x92121d121215206,0x900090900060906,0x404040009040021,0x80409000409,0x900090000090063,0x404040404040404,0x5050004000004,0x404040417171717,0x500040000040404,0x404040404040005,0x404040005050004,0x400040000000004,0x49491b0500050000,0xd809091b1b091b,0x508051a00091a00,0x140000d90a080014,0x141b1b6a6d6d6a0a,0x1b0015001b1b141b,0x1b0549051b0015,0x1b491b0a00001b49,0x1b0509000a0a1b49,0xa09091b000905,0x1b091b090a1b0900,0x9001b000a0900,0x110a0900110a1b,0x900090a000900,0x14051400090900,0xa000a140514]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_1 : List (List Nat) := [[w92,w104,w131,w139,w155,w159],[w67,w85,w92,w104,w131,w150,w159],[w67,w91,w92,w104,w131,w139,w150,w159],[w67,w92,w131,w139,w146,w150,w159],[w67,w92,w104,w131,w137,w150,w159],[w14,w67,w92,w104,w131,w150,w159],[w62,w67,w92,w104,w131,w150,w159],[w57,w67,w92,w115,w131,w150,w159],[w67,w92,w115,w131,w150,w159],[w56,w67,w92,w104,w131,w150,w159],[w67,w71,w92,w104,w131,w150,w159],[w57,w67,w92,w131,w146,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_1 : LevelN true n117_T 8 n117_d8_1 :=
  levelStep_fast (nl := 122) (nx := n117_x7) (hintWords 256 8 [0x91b1b091b49491b,0x8db09c51b1bda09,0x1b1b080f08140814,0x1b0d1b1b1b0d1bdc,0x491b491b491b0d1b,0x1bdd0908081b491b,0x91b091b09de1b09,0x91b09111b091b12,0x90209141414141b,0x909090909020909,0x904090904090909,0xdad8090909090404,0x909090909090909,0x109090404040404,0x90d0409040109df,0x909090404040409,0x90a0909090b0909,0x4060909090c0909,0x404040409046262,0x808080808080809,0x404090409040408,0x962046204620462,0x1a04090409040904,0x600020002707170,0x617061706060608,0x80606060606146a,0x904040904020204,0x6040006090906,0x5050009090604,0x608070807080606,0x772077217170606,0x6414747406060673,0x74060c0674061464,0x209090206140606,0x404040402042109,0x404040404090404,0x2dc140909020404,0x409020902090909,0x409040404040409,0x404040904040404,0x1613176314136304,0x404040404040417,0x404040904040404,0x401040104040404,0x409040404090404,0x409040404090404,0x404040404040404,0x909091763146304,0x404090409090409,0x902090909020909,0x909090909090909,0x6262040909090909,0x909090904040904,0x6464640909e00907,0x904040606060664,0x401090404040904,0x462046204010904,0x904040909060406,0x904090409040409,0x909090404090404,0x404040a0909090b,0x400060606640606,0x404000704040006,0x401000104040021,0x400040004040404,0x110a040004000e0b,0x400090009090404,0x40004000400,0x900090600000600,0x404040404040400,0x606060005050004,0x404040404062106,0x404040005050004,0x404040005050004,0x905000500040404,0x902090408080802,0x176017604210909,0x408040802090421,0xb140b140a630909,0xc160c1606170a63,0x808090808090617,0x921090908090809,0x863090808090908,0x808080817090809,0x863090908080909,0x2109170808176308,0x6314146309762176,0x6309630917161617,0x1763146317091709,0x7090900090900,0x20d760909760909,0x900630009000202,0x900170909001500,0x2000200021709,0x202090002020002,0x209000009000009,0x913020276000200,0x1700050500090909,0x909090209171717,0x1702170005050002,0x909090005050002,0x207020500050009,0x209020201010213,0x20d15020d140209,0x907010107170216,0x1707140715096207,0xd620d0109071607,0x1601170115011501,0x962096209620901,0x909001715141562,0xe109090007090900,0x100e20109090400,0x909090d040909,0x90a0009000b0009,0x9000900090609,0x900090009,0x9000909000009,0x90909091e1e1e1e,0x606060600050500,0x500090909090909,0x500060606060005,0x500090909090005,0x209060602090500,0x609060906090406,0x609090909090609,0x906060906060906,0x606070606060606,0x106010604061606,0x406040602090406,0xe0b06060a060909,0x909110a06060606,0x1717091e1e1e1e09,0x606066464646409,0x1e1e171e09061606,0x606066464646409,0x609096409640906,0x406060606060909,0x909070909090404,0x7609090202027609,0x90909630909090d,0x909091709090915,0x402020902090217,0x204040204020404,0x902090902090902,0x976040409090902,0x6363636313040421,0x976090417171717,0x409040909040904,0x1704170463046317,0x6363636304]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_2 : List (List Nat) := [[w17,w67,w92,w104,w131,w150,w155,w159],[w67,w88,w92,w104,w131,w150,w159],[w67,w92,w131,w146,w150,w155,w159],[w67,w92,w104,w127,w131,w150,w159],[w23,w67,w92,w104,w131,w150,w159],[w67,w82,w92,w104,w131,w155,w159],[w17,w67,w92,w104,w131,w155,w159],[w67,w88,w92,w104,w131,w155,w159],[w67,w91,w92,w104,w131,w155,w159],[w67,w92,w131,w146,w155,w159],[w67,w92,w104,w127,w131,w155,w159],[w23,w67,w92,w104,w131,w155,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_2 : LevelN true n117_T 8 n117_d8_2 :=
  levelStep_fast (nl := 122) (nx := n117_x7) (hintWords 256 8 [0x21a001b000a021b,0x3030b02020b0909,0x51b0b05140a001b,0x14040a040a00760b,0xa0a760400040b00,0x4949080806777706,0x1a63080963091b1b,0x808090303096363,0x1476070807080808,0x4491b491b1414e3,0x91b091b09070407,0x1414140909040904,0x3020a170c0c1714,0xa030a0a0a02030a,0xa0a2b0a0a0a0a03,0xa0a0a0ad90a0a0a,0xa0a0a0a0a030a03,0x103040a0b0a030a,0x403090a0403010a,0xa030a030903040a,0xa0a0a030203080a,0xb06030a0a0c030a,0x303080308030803,0x640a030a030a0803,0xe42b0b6403770364,0xa030e030a142b0b,0xe030a640b770b0a,0xa647777640a0a03,0x136002030a0a0e03,0x1402140902c61302,0x202150215020209,0x1915602502021502,0x95b027d02151525,0x202e509e3141314,0x25140b130b192513,0x25140b070be42513,0xb0b0b5b7d7d5b07,0x14250909140b0909,0x909040be6250909,0x97d5b09e7250425,0x1415020219255b5b,0x140b0102e8250202,0x202027d025b0102,0xb1425140b142502,0xb1425140b172514,0x909090909090917,0x911090909020909,0x909090909090904,0x909090909090909,0x4a0b090909090909,0xe909070909090b4b,0xa0a090909090909,0x409647777640a0a,0xd090409ea090109,0x9e6094b09090109,0xb0a0a0a0a090909,0x909090909640b77,0x9090209080a0909,0x909090c09090904,0x909090a09090906,0xa64090909090909,0x404040a0a0a170a,0x40404020404040a,0x404041404040407,0x404040404010401,0x404080a04040404,0xc04040404090404,0x9eb06040404040f,0x40404210a090a0a,0x90a040404040404,0x90a090a0a090a0a,0x40404040404040a,0x640a140a0a0a0a04,0xe704040404647777,0x404040404040404,0x404040404040404,0x4046404040a0404,0x2090a0a0a0a0404,0x8090209ec090909,0x809090909090909,0x909090909810909,0x963090909090909,0x909080909090909,0x9090209ed020909,0x909090909090d0b,0x909090a0909090b,0x808080609090977,0x909090909080908,0x6f08086f08080808,0x90909ee09810909,0x14146f1414141409,0x90909090909096f,0x21b1b6f14146f09,0x9c5081b1b080808,0x21b0b1b09090902,0x1b08081b0b1b021b,0x1b0a760b1b0b140a,0x90614771b778406,0x49491b0808090808,0x1b1b1b1b091b4909,0x80908091a080809,0x81b09091b49491b,0x808080808098509,0xef76761b1b080808,0x491b491b761b761b,0x1b091b09491b491b,0x141414141b091b09,0x2030a03080a020a,0xa030a0a110a0a0a,0x2b0a0ac7080a0a03,0xa0adb0a0a0a0a0a,0xa0a0a0a0a0a0a0a,0xa02030a0a0b0a03,0xa7603090a0b0302,0xa0a0a0a0309030a,0x30b06030a0a7703,0x803030803080308,0x364640a030a030a,0x2b0bf02b0b640377,0xb0a0a030e030a14,0xa030e030a640b77,0xe030a647777640a,0x606060206030a0a,0x606060606060602,0x606060687060608,0x6406060606061406,0x606060606060606,0x602060206060677,0x60606140609060b,0x606060b060a0609,0x4c084c880606060a,0x644c64644c084c6f,0x60606060806644c,0x646f148814148806,0x6060f0606646464,0x1406066464646406,0x606640606060606,0x2c81302130d0206,0xf10202090d02dc09,0x4802190d60020d02,0x9ef7613ee091402,0x131413f0130202f2,0x90d0d7613481314,0x14f509f4140914f3,0x14021402f7f61409,0x914141414024802,0x4b0909c909090909,0x909090209090909,0x909090809020912,0x9090909dd090909,0xb090909090a0909,0x9080909090b4b4a,0xa090909090909f8,0x9647777640a0a0a,0x90b09f909020909,0xf3094b090902090d,0xa0a0a0a09090909,0x9090909640b770b,0x909770909090a09,0x909090a09090609,0xa64090909090909,0x21b1b0a0a0a140a,0x9110a1b1b0a0a08,0xa0a1b080a0a1b02,0x1b021b021b0a1b14,0x1b0909090b0a1b0b,0xa0a1b0f770a0a0a,0xa090a0a09fa060a,0x91b0a09490a1bca,0xa091b1bde1b0a1b,0x1b0a090a090a0a0a,0xa091b1b091b4949,0x7777640a140a0a0a,0x141bf414761b1b64,0x491b0a1b0a1b141b,0x9090a1b0909491b,0xa641b091b64090a,0xa0a0a]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_3 : List (List Nat) := [[w67,w92,w104,w130,w131,w155,w159],[w25,w67,w92,w104,w131,w155,w159],[w67,w92,w104,w131,w154,w155,w159],[w59,w67,w82,w92,w104,w131,w159],[w17,w59,w67,w92,w104,w131,w159],[w59,w67,w92,w131,w146,w159],[w17,w60,w67,w92,w104,w131,w150,w159],[w60,w67,w91,w92,w104,w131,w150],[w60,w67,w92,w131,w146,w150,w159],[w60,w67,w92,w104,w130,w131,w150],[w29,w67,w92,w104,w131,w150,w159],[w5,w67,w92,w104,w131,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_3 : LevelN true n117_T 8 n117_d8_3 :=
  levelStep_fast (nl := 122) (nx := n117_x7) (hintWords 512 7 [0x259609048241209,0x8120904824a209,0x2404097d8241209,0x241209048241208,0x241264048241209,0x1449e88048241209,0x3f01208048241288,0x1901209048241209,0x180c0603190c864,0x25fa09010241209,0x24120204834120b,0x24120904bd41251,0x180c0632190c864,0x241209048241206,0x24120a04824120b,0x1901209048241206,0x241209048181209,0x6c0c06031900c06,0x812060d8180c02,0x180c1b040180c1b,0x836020d81836fe,0x2836770306c161b,0x180c1b0702c0c06,0x24120904bfc1406,0x1836cc030240c06,0x6c36090d8181249,0x24c80603024361b,0x6c92490d8181206,0x190c8640486c3609,0x181e06030180c64,0x5036f60a1d8361b,0x6c921b2486c281b,0x243664048183606,0x240c1b04824c81b,0x280c06030180c09,0x2814cd05028140a,0x50140a050281455,0x28140205028140a,0x28140a05028040a,0x2c140a05028140a,0x1bc28543782caa54,0x28ee0a3b828140a,0x180c0a05028140a,0x5016140a02c0c06,0x2c140205028146f,0x18140a05028040a,0x1dc1409050180c06,0x28140a05028120a,0x281406030180c0a,0x18140a03028140a,0x18c120a05028140e,0x281263048241209,0x18cc6633198c1209,0x2412090498cc663,0x2404093198cc663,0x241209048081209,0x241209048241209,0x241209048241209,0x241209048201209,0x1d81209010260002,0x24120904824120d,0x201006048241216,0x241209040241008,0x252808042501209,0x241209808250209,0x2412940b0592809,0x2581c97052581209,0x2010024b028c60e,0x241209010241096,0x258049601258ec96,0x580c96040212c76,0x6810063b0592c16,0x2612c0831820c608,0x18c12964b0252c98,0x20120804858c616,0x2592c094b0253096,0x2612c08048201209,0x241096048252c98,0x2581008040201299,0x258ec96811d8ec96,0x25812984b2612c76,0x4c2a0d0c9812c09,0x54121531824c015,0x582a160a8540402,0x81202098082602,0x580402010080409,0x408ec13808249002,0x4c32130100a0609,0x64120d069d82616,0x5804190c8581216,0x3c2e84020000802,0x80c000b8102e04,0x8e409048080000,0x140a0006030e402,0x5c180f062100c00,0x1c0e17060300c06,0x1012040381c0808,0x24c6170a18c1204,0x30120c048201009,0x1d81017048301809,0x1812090b85e0817,0x200c06030180c06,0x180c06010180c06,0x180c06030180c07,0x5c0c06030180c07,0x18c806030180c06,0x180c06010180c06,0x180c06030180c02,0x180c06030180c06,0x180c06030180c06,0x180c06030200c06,0x181206030181206,0x303c0c0f0180c06,0x19018640605c1817,0x783c1e0b8783c0c,0x190c86432190c864,0x5c2e360b05c6c64,0x2412480b81c6c07,0xd81209020d80817,0x1202e01010040417,0x16c2e360a16c2a36,0x82602010080415,0x80409010240413,0x5004142d8080402,0x804171b0080448,0x2608170b85c1217,0x16cb614098080505,0xd890170b85c6c13,0x5c125b048783c1e,0x241217830d81209,0xd8045b010506c36,0x16c6c022405c0417,0x180c09030246c5b,0x240c06030180c06,0x240809040240c09,0x101204030241202,0x180c64030181209,0x241209048241206,0x241209010241209,0x241209048241202,0x781209048241209,0x241209048783c1e,0x1901209048241307,0x24120904990c864,0x418121e048241209,0x190c864048241209,0x241209048241264,0x40209048241209,0x40401008040401,0x43001008040801,0x42a01008041201,0x300201008280201,0x80402030040201,0x100401008040202,0x80402010080404,0x40202010080402,0x1c1204020240201,0x1c0e070381c0e07,0x40209008040201,0x40201008040201,0x240809020240809,0x402150a8542a04,0x40401008040401,0x40201008040e01,0x382a01008040204,0x4220a008040201,0x4020f060040201,0x80402840180201,0x100801008040202,0x80402010080804,0x40202010080402,0x1008044f0040201,0x1c0e070381c0e04,0x100201008040e07,0x40201008040201,0x100804020100201,0x542a150a8100804]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_4 : List (List Nat) := [[w30,w67,w92,w104,w131,w150,w159],[w31,w67,w92,w131,w146,w150,w159],[w1,w31,w67,w92,w104,w131,w150,w159],[w31,w67,w92,w104,w130,w131,w150,w159],[w67,w92,w98,w104,w131,w150,w159],[w17,w67,w82,w104,w131,w150,w159],[w67,w82,w92,w120,w131,w150,w159],[w67,w92,w104,w120,w131,w150,w159],[w67,w92,w120,w131,w150,w159],[w41,w67,w82,w92,w131,w150,w159],[w67,w81,w92,w104,w131,w150,w159],[w48,w67,w92,w104,w131,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_4 : LevelN true n117_T 8 n117_d8_4 :=
  levelStep_fast (nl := 122) (nx := n117_x7) (hintWords 512 7 [0x40201010040201,0x40201038040202,0x40201020040201,0x40215008040209,0x80406008041401,0x80201008040402,0x80402010080402,0x40402010080402,0x1c0e07038040201,0x180c060381c0e07,0x4c401008040206,0x40201008040201,0x180c6231188c401,0x40c06030180c06,0x80201008080201,0x40201008100201,0x240201008053a04,0x40201008040201,0x40201040040201,0x40215008040215,0x82e01008042c01,0x80804010080402,0x80402008040201,0x80402010080402,0x40e07020100e07,0x40e01008040201,0x1c0e070381c0e08,0x10c401310040e07,0x10c404849880862,0x40201008040262,0x142a150a8540201,0x1880a213102c0201,0x2d3e0200804c409,0x18808210381c1602,0x544204058040201,0x78180c058100862,0xc0804048140a09,0x1881409020101203,0x188c60a310141605,0xc081505990c477,0x100815311880803,0x24c421048541662,0x41201060300804,0x1880262008843c62,0x1881204020241209,0x5818620318cc464,0x8a20203018c40c,0x30081e28944a21e,0x100e2103878080c,0x4421e02004c401,0x30185931424c459,0x1008040a82c1615,0x24121e50010180c,0x241200040001200,0x1209000240009,0x501200000240009,0x12090002400ec,0xe00048240009,0x201008040081204,0x140a00048241209,0x101217040202e00,0x240800008240200,0x240004048100009,0x1200058001200,0x24120c00024120a,0x241209048240c00,0x582e00028140009,0x240005028002e16,0x140005000241209,0x240804020100804,0x100804020100808,0x100804020100804,0x101209048240804,0x100804020100804,0x241209048241209,0x101204020241209,0x241204048100804,0x101209048241209,0x100804850100804,0x100804020100804,0x100804020100804,0x18cc663318100804,0x240409048240409,0x241209048241209,0x241209048241209,0x241209048241209,0x241262048241209,0x241209048241a21,0x242a0904824c609,0x5c12090485c1209,0x240e090381c0e07,0x18c0e63048241209,0x2412070b81c2e07,0x241209048601207,0x5c0e170398c0e63,0x241209048241207,0x8c6633198c1209,0x40202008080402,0x40401010040201,0x100402008040201,0x80402010080404,0x1c0202010080402,0x40e01008040201,0x100201008040207,0x1c0e07048100809,0x402070381c0e07,0x1880201008240201,0x402010a8040201,0x40217008040215,0x41201008042c01,0x280201008100201,0x402010a8040201,0x4020c008040206,0x240809020240809,0x1c04150a8542a04,0x80401008082602,0x9da14010240409,0x1c2e020b00a0015,0x24c4070481c0201,0x580e17038500e15,0x41a62068041207,0x580217008540215,0x1881262049881201,0x102e150a054c409,0x601221048240809,0x840804108106404,0x101204048103009,0x5c08170218c0863,0x241209048241209,0x101209048241209,0x241209048241204,0x100809048241209,0x241209048241204,0x24126304824120b,0x103c0904824e409,0x18c1209020100832,0x5c2e170b98cc663,0x240809020240809,0x812633198cc604,0x241209010241209,0x241209048241209,0x241209048241209,0x241209048241209,0x1012a1048241209,0x240209858041209,0x241209048340809,0x2812090482c1209,0x303c0c0f0181209,0x1901864048241209,0x241206030180c0c,0x24120904c30121e,0x180c0632190c864,0x241209048241206,0x1900c06048241209,0x180c02048180c06,0x180806010240c06,0x100c16030180c07,0x240806008180206,0x241204030100c09,0x181c0b030181406,0x241211050180c06,0x181206048181209,0x241209048240c09,0x181206030240c06,0x24181e060780c09,0x30c80c320242e0c,0x240c16030180c06,0x243c1e8685c3c1e,0x180c6432190c81e,0x24c809320240c06,0x180c06048240c09,0xc06]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_5 : List (List Nat) := [[w67,w82,w92,w104,w146,w150,w159],[w67,w82,w92,w131,w146,w150,w159],[w67,w82,w92,w146,w150,w159],[w20,w67,w82,w92,w131,w150,w159],[w34,w67,w82,w92,w104,w150,w159],[w67,w69,w92,w104,w131,w150,w159],[w67,w92,w104,w106,w131,w150,w159],[w16,w67,w92,w104,w131,w150,w159],[w17,w67,w92,w104,w131,w135,w150,w159],[w67,w92,w104,w131,w135,w150,w159],[w17,w67,w92,w104,w146,w150,w159],[w17,w67,w92,w131,w146,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_5 : LevelN true n117_T 8 n117_d8_5 :=
  levelStep_fast (nl := 122) (nx := n117_x7) (hintWords 512 7 [0x2080e8204a081282,0x254607518240807,0x20904a351a084204,0x5904814aa090214,0x240804020102e82,0x8408095181d4604,0x18c12071081c1a04,0x5c12170f0252a09,0x1d46075181c081e,0x1d46075181c0e04,0x1c0e070381c0e07,0x18c080904a8c0e07,0x100ea30a0100ea3,0x1d46160201d4617,0x1d46075181d4607,0x812174a8512aa3,0x241209010241209,0x240809048241209,0x100809048241204,0x241209048241209,0x100804048241209,0x2744209048241209,0x241209318241209,0x241217048241215,0x840804038102e09,0x100807048261404,0x1c2e073181cc607,0x241221048100e17,0x24c60404824c604,0x5c08090485c0809,0x5c08170218c0863,0x2412633198cc604,0x242609038241209,0x25dc1404c381207,0x842e090b0260263,0x18c129d4e884310a,0x5c121786024c609,0x1cc6070381c0f0d,0x18c0e160385c0e14,0x1c2c070b81c2807,0x1012040b98c2863,0xc80818048841209,0x103009108104204,0x5c08170218c0863,0x241209048241209,0x101209048241209,0x241209048241204,0x100809048241209,0x241209048241204,0x24126304824120b,0x103c0904824e409,0x18c1209020100832,0x5c2e170b98cc663,0x240809020240809,0x1146633198cc604,0x2012040228c08a3,0x1008a30201012a3,0x254604020254607,0x28c08a30228c3007,0x250409410114604,0x28d460404a081282,0x241282048250404,0x10080404a081282,0x2408a304a8c0804,0x241209048241204,0x28d46040f0241209,0x1c0e070381c0e04,0x114604518100e07,0x18d2a634aa8c08a3,0x240008048100800,0x240009000101000,0x20100800,0x240009040000008,0x81207000201000,0x1880200020101200,0x100002048100001,0x1400048000804,0x18ec0a0002c000b,0x100c00062101800,0x24080404810c462,0x201008000140a00,0x10ec043b0100808,0x10c404000140a00,0x101200028140062,0x80a00028000809,0x40201008080402,0x40201020040801,0x100804020100201,0x80402010080402,0x40204008080402,0x40201020040201,0x100804020100201,0x1c0e070381c0e07,0x40201008040207,0x40201008040801,0x40801008040201,0x100201008100201,0x40201020040201,0x40204008040204,0x100804020100804,0x1008150a8542a04,0x100404020100c04,0x100204020102c04,0x100804020100801,0x10080e058100804,0x180804088280804,0x100804030180c06,0x180c04020100804,0x180c06030180c06,0x100804020100806,0x181864061900804,0x100804020180c06,0x10080402010090f,0x100804020100804,0x100804020100804,0x10ec04030180c06,0x1008040205c0806,0x190080c060100804,0x101804020102804,0x502e093b0240804,0x1018040205cec76,0x104217038840e09,0x100804020122004,0x100804020100804,0x10c6170a18c0804,0x180c060305c2804,0x100806020180c04,0x80c06030080c06,0x180c06030180c06,0x180c06030180c06,0x100817021881804,0x2840c07030240c0c,0x181864061900c06,0x100806508180c06,0x78081e024442e1e,0x180804008180804,0x100862021880801,0x101206030100806,0x10c804020240c04,0x100c04020180864,0x180c0b030280c04,0x180c04020101406,0x100804030180c64,0x100804038100804,0x1008043d010f40d,0x10f4043d0100804,0x100804020200804,0x1e03c04020100804,0x1cf4040201cf007,0x1e8f404020100e7a,0x1d8f2783b1d8f004,0x1e808043b1e0ec78,0x1008040201cf407,0x1c0807021e8087a,0x1c0e070381c0e07,0x1cf40402010087a,0x1e80804039e80804,0x1e808073d0100807,0x1e4f4043d010f404,0x1d8080402068f21a,0x240804010100804,0x40804020100804,0x100804020100204,0x100815020100814,0x242e04020102c04,0x1008130204c1207,0x1008043b0100804,0x1d8c6093b0501204,0x1042040b8242c09,0x10080702010090a,0x1cc604020100804,0x100e160385c0e14,0x1008040d0100804,0x10091202010081a,0x100804020114804,0x50c604020100804,0x2e63]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_6 : List (List Nat) := [[w17,w67,w92,w146,w150,w159],[w17,w20,w67,w92,w131,w150,w159],[w17,w34,w67,w92,w104,w150,w159],[w17,w67,w92,w104,w130,w131,w150,w159],[w0,w67,w92,w104,w131,w146,w150,w159],[w0,w67,w92,w131,w146,w150,w159],[w0,w20,w67,w92,w131,w150,w159],[w67,w92,w99,w104,w131,w150,w159],[w67,w92,w104,w122,w131,w150,w159],[w67,w92,w104,w131,w140,w150,w159],[w44,w67,w92,w104,w131,w150,w159],[w67,w91,w92,w104,w131,w146,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_6 : LevelN true n117_T 8 n117_d8_6 :=
  levelStep_fast (nl := 122) (nx := n117_x7) (hintWords 512 7 [0x62142109810ec04,0x101a04020101a04,0x11450f02068081a,0x4c26070384e2310,0x4ddee3099d80804,0x1e08135204e041a,0x1c3418038100913,0x680ea4038600e28,0x1148048a0103404,0x10080452069481a,0x100804020100804,0x10120402010ec04,0x100804020101204,0x10c604020101604,0x780804021c80804,0x100804020100804,0x600804020100804,0x100804020100804,0x100832048c81204,0x18c12760a0240804,0x100817048581276,0xc8c604530100804,0x102e161905cc614,0x100804020100804,0x1008040b98c2863,0x240804020100804,0x1008043d1e80804,0x100804020100804,0x1e8087a021e83c04,0x10f404039e80804,0x1e8087a021e83004,0x1cf0073c010f404,0x1d82878021e8f404,0x5cf0163c1d8f278,0x1c0e07021e8f404,0x1e808070381c0e07,0x1e4f4043d010f404,0x2408090205cf214,0x100804020101204,0x10c804020101809,0x241206020300863,0x241209048241209,0x101204020244207,0x100804310240804,0x240804890100804,0x1008630498c1204,0x8c663020240804,0x1016070a8081660,0x40207008040e04,0x24080404810080b,0x1402010382c0e05,0x1c0e110382c0201,0x1c0e0b0f02ce40b,0x54160505014140b,0x1c0e070381c0e07,0x1c0e070a80c0e03,0x1c0e0b0581c1607,0x29c2a0703a9c2a07,0x2c0e0b0382c0e07,0x29c145b2daa15007,0x1900e0a538140e05,0x816150581c1807,0x5404130a02cc014,0x2c08140482c2a15,0x40e1405824c604,0x1c0e07140500207,0x16c280b0a16c2e0b,0x50c6130381c2617,0x54c0070384cc613,0x1f4b6600a82c280b,0xa028070a18cb67d,0x542a070381c0e07,0x1cb6150381c0e07,0x2c2a0b0582c0e7d,0x1f4b65b0a0541614,0x540e070a96cb67d,0x540e7d0396c0e07,0x10160b0a054280b,0x2c080b0582c160b,0x24160b05aa41609,0x1016090598c160b,0x2c160b0482c080b,0x2c160b3902c160b,0x2c160b0582c161e,0x2c16140582c160b,0x2c160b0582c160b,0x50c632190c8640b,0x2c160b0582cc632,0xc8c6aa55aad54a9,0x2c160b0582cc614,0x2d54ab55aa81632,0x2ad54140582c160b,0x50160b0582d54ab,0x300006000180c0b,0xc00030180c00,0x180000000180006,0x180006030180000,0xe00030180c00,0x30180c060080c0c,0x140a0006030180c,0x100c06030180c00,0x180800008180200,0x240004030100009,0xc00060001400,0x80c06000180c0a,0x21c3d15438780c00,0x180c00028140017,0x180005028000c06,0x140005000180c06,0x40201010080402,0x40202008080201,0x80402010040201,0x80402010080402,0x40e01010080402,0x40207008040201,0x1c0e07020040201,0x1c0c070381c0e07,0x40201008040c07,0x40201009880201,0x40201008180201,0x40801008041201,0x540201008280201,0x40201030040201,0x188c462310040204,0x301806030301806,0x10080c030300c06,0x100804020100804,0x5c0804020100802,0x18ec1403050c806,0x100804020180c06,0x100804020101804,0x24080402010080c,0x30180606030180c,0x100804020100806,0x100804008100804,0x100804020100801,0x100804020100804,0x100804030100804,0x2c0804020280804,0x100804030100804,0x18180c030100809,0x241209048240409,0x241204048241202,0x41209020241809,0x340809048041316,0x2c1209048241209,0x241209050241209,0x181209048240809,0x241209048241208,0x241209048241209,0x241209048241209,0x30180c048241209,0x24180904824120c,0x30180606030180c,0x241209048241206,0x30180631990c81e,0x241209048241206,0x180c09048241209,0x21c046303030180c,0x183c36038d83c02,0x790e870a21c0c07,0x40e04020d80e72,0x10082a008046c01,0x100836020781236,0x402070301c0c09,0x541807060040206,0x1c0e0703854160b,0x1c0e070381c0e07,0x780e073901c0e07,0x780e07038783c07,0x1c0ead1b01cb607,0xd80e72038d95a2a,0x1900e140f0d8e874,0x2b4180703ab40c07,0xf0500c06]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_7 : List (List Nat) := [[w67,w91,w92,w131,w146,w150,w159],[w20,w67,w91,w92,w131,w150,w159],[w36,w67,w91,w92,w104,w131,w150],[w25,w67,w91,w92,w104,w131,w150],[w67,w86,w92,w104,w131,w150,w159],[w34,w67,w92,w131,w146,w150,w159],[w67,w92,w131,w146,w150,w156,w159],[w36,w67,w92,w131,w146,w150,w159],[w67,w92,w104,w130,w131,w146,w150,w159],[w67,w92,w104,w130,w146,w150,w159],[w25,w67,w92,w104,w146,w150,w159],[w67,w92,w104,w131,w144,w146,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_7 : LevelN true n117_T 8 n117_d8_7 :=
  levelStep_fast (nl := 122) (nx := n117_x7) (hintWords 512 7 [0xd804368a8d80436,0x5c6c131b01c6c17,0xda2e36038d82e36,0xd86c190a0d8285b,0x582e2a0b8d86c19,0xd8082a860246c36,0x5c6c091543c0836,0xda302a008d80207,0x5454171b0505415,0x5c0e170b81c0e36,0x500e070381c0e18,0xa82e070381cb607,0x5c3c1e0f01c6c17,0x5c54361b05cb65b,0x1c29191b05c6c2a,0xd85407038d80e5b,0x5c6c2a0a0a86c07,0x2c008ac561c83cac,0x2c0e41e56011601e,0x2a8e4170f0783cb0,0x2b1601e582b03c72,0x25588756025581e,0x2b064ac582b03cac,0x2b028aa5605d5817,0x2b15887562b10e14,0x2c012ac391c9601e,0x795809580115804,0x2b0c6b005ab016b0,0x5160175805c3c1e,0x2c0e432582c154b0,0x5d54aa0b8795872,0x2b03cac5805d60ac,0x2b95a1e562c028b0,0x180cad570195a06,0x2b40806032b41006,0x180c065681c0c06,0x2b42e065681c0cad,0x195a64032b40c06,0x195c06570195c06,0x2b95cad56ab80cae,0x2b80c06570195c06,0x100c07030180c06,0x180806032b40cad,0x180c06030180c06,0x1c0e0703ab55a07,0x2b40e070381c0e07,0x1d5a07568780e07,0x18e873321cd62ad,0x180c7403018e806,0x1d01206031d01006,0x180c063a01c0c06,0x1d0e8063a01ce874,0x468c806031d01806,0x180c06030180c74,0x18e806030180c06,0x180c743a018e806,0x180c06030180c06,0x240c7403018e816,0x181206031d00c74,0x1d0e60c3a0180c06,0x1901864061d0e817,0x1d232170f1d0e80c,0x1cce8733a078e81e,0x1c04023a190e864,0x1c0481038080407,0x402044081c0407,0x2040421020100404,0x90202408540481,0x40804008040281,0x1c0801008600207,0x100804020240e04,0x1c0e070501c1207,0x1c0e06038280e0b,0x1c02040301c1807,0x100e07020040201,0x1c0e07038100804,0x408070381c0e07,0x100204008840807,0x102a01020040801,0x540821020840821,0x10020100a702a9c,0x40201020040201,0x40204008040204,0x40208008040204,0x40801008040801,0x100201008100201,0x100804010080402,0x80401008040204,0x80402010080402,0x100804020240802,0x1c0e07008040201,0x1002070381c0e07,0x240804020100801,0x40201020100804,0x542a01008040201,0x80402010082a15,0x40201008080804,0x40402010080402,0x80201008040202,0x100e07010080402,0x402010081c0e04,0x40e070381c0e07,0x1c0201008040207,0x4c4010381c0e07,0x41201021880862,0x40801008040201,0x18808620216cc51b,0x40201008280201,0x40211008040201,0x40201008040201,0x542a01020040201,0x402010b8042a15,0x80201008040214,0x40201010040201,0x40207008040207,0x402018e0100201,0x40201008041201,0x41e01008040201,0x540201008540201,0x80402010100201,0x40201010100802,0x80402010080401,0x100e07010080402,0x402010081c0e04,0x1c0e360381c0e07,0x1880262008d80e07,0x18808361b010c404,0x40201008046c04,0x41801008040201,0x2412041b0542a36,0x107809010240404,0x241204020241204,0x10c462020241209,0x100809048840e09,0x10080c020104209,0x100804008240204,0x101204020041201,0x100809021643c04,0x10c40431010c404,0x24e404048101236,0x10080402054120b,0x240804020240809,0x10c804318100804,0xf03c63020300806,0x144b20902144785a,0xf0123c0f0101259,0x16c783c2c9647809,0x1446c3c288f47851,0x2ccb21e020786c3c,0x1683c090f0121259,0x168b2592d0263a1e,0x1c8b4362d16cb43d,0x103c59048100836,0x24b2092c8343c04,0x16c085b2c8780809,0x103c591b010c659,0x24e472390d8b21e,0xf40804020f4125b,0x1c818591b1647a59,0xd87a19390d8b20c,0x10080402010081e,0x100804108100804,0x1008042f810be0d,0x10be042f8100804,0x1008040203c0804,0x178881e020100804,0x17cc45f020104244,0x10be5f020100836,0x110ec46221d8b644,0x188be04020d88836,0x17cbe0402010c45f,0x786c5e2d9788c04,0x10085f1b084e45e,0x17c08043117c0804,0x1008622f8100862,0x10be042f8106c5f,0x17c180402010be04,0x402041b118e436,0x40402010080404,0x100402010080401,0x1c0e04038100201,0x1c0e010081c0e07,0x43c04008100207,0x40201008100801,0x40201008040804,0x40204008100204,0xd80801008040801,0x10080402010081e,0x1c80804020106c01,0x42a150a8541801,0x402010a8042a01,0x542a0100804e401]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_8 : List (List Nat) := [[w67,w92,w104,w131,w144,w150,w159],[w9,w67,w92,w104,w131,w150,w159],[w67,w92,w131,w146,w149,w150,w159],[w58,w67,w92,w131,w146,w150,w159],[w67,w86,w92,w131,w146,w150,w159],[w5,w67,w92,w131,w146,w150,w159],[w67,w92,w131,w146,w150,w157,w159],[w1,w67,w92,w131,w146,w150,w159],[w67,w92,w130,w131,w146,w150,w159],[w67,w92,w130,w146,w150,w159],[w25,w67,w92,w131,w146,w150,w159],[w25,w67,w92,w146,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_8 : LevelN true n117_T 8 n117_d8_8 :=
  levelStep_fast (nl := 122) (nx := n117_x7) (hintWords 512 7 [0x40204030080c02,0x80406020100404,0x80c06010080c06,0x180406030080c06,0x40204030180406,0x180c07020102e04,0x540c068f0180e06,0x180e060301cc807,0x780817008100c06,0x640c01008100801,0x40801008180804,0x100c01008100204,0x100809030040206,0x1900815020101206,0x100806020100c04,0x180c06058181406,0x1900c0600804020a,0x80201008180c06,0x40201010040201,0x40207008040207,0x40201020040201,0x40201008382a01,0x8040600804220a,0x100201008040402,0x80402010100804,0x40402010080402,0x100804020040201,0x180c060381c0e07,0x40201008180e06,0x40201008040204,0x100801020040201,0x180804020100804,0x80402010180c06,0x40804020100e02,0x40201008040202,0x3c42a02010080202,0x80402010080402,0x1008040201c0802,0x40e01008040201,0x1c0201008040207,0x1c0e070381c0e07,0x40801008100207,0x47c080402010080d,0x40201020100804,0x40201008040201,0x540201008540201,0x402010b8040201,0x542a150a8040216,0x804ce010040201,0x101202010080e02,0x80402010100804,0x500402010540402,0x804020b8080402,0x80402010080416,0x80404020100802,0x80202008040202,0x80402010080402,0x1d80804870240402,0x4c0401010040409,0x1200f17039800e15,0x240809011d80807,0x1d80809024801204,0x80202008080202,0x804600a9802a01,0x99c07010080e07,0x1004cf038080e07,0x80401008084204,0x27005030a809e4e5,0x1c0e01008060a02,0x100e04020103009,0x1c0e07038240e0d,0x1c0e140381c0e15,0x1c2c070381c2e07,0x1c08040201c0e07,0x402070081e2604,0x1c0e070381c0e01,0x1c42040381c0e07,0x124221020840815,0x40e01038840821,0x5538150081c0207,0x4020200804029c,0x40207008040401,0x40201008053a04,0x40201910540201,0x40201008642a01,0x5c0201008043216,0x100802010080523,0x80201008040804,0x80402010080402,0x100804038100402,0x1c0201008040204,0x1c0e070381c3001,0x1002040081c0e07,0x100924020100804,0x40201008040804,0x542a150a8040201,0x100804108244209,0x2c1204020100804,0x100404318541214,0x1f41263020100804,0x10080431810b609,0x18c2a04020100804,0x10c6040a850160b,0x1f4b607020100804,0x10080402010b67d,0x100804020100815,0x1008040216c0804,0x100804020100804,0x40804020040804,0x101204020100804,0x10c604058541615,0x812040218c0804,0x240409048241209,0x6812090481c1209,0x2e03409048241209,0x5c1209048100804,0x2412090b8241209,0x101209020101209,0x241209048241204,0x241209048241209,0x100821048680804,0x1f4b6150582c2a21,0x24120b04810b67d,0x241215020100804,0x5408152d8101204,0x2c2a043e810b604,0x2412090598c2a17,0x81209048081209,0x101204048241209,0x240804048241209,0x241209048241209,0x241209048241209,0x241209928240e09,0x241312022cc0809,0x16cb663108100821,0x2412360b85c6c63,0x2412b8930241209,0x102a0904824c609,0x24121e048100804,0x10c60404824b604,0xd80804048242e04,0x106c042d810c727,0xd8b6632d8d80817,0x2412d004acc1263,0x2640098f8241209,0xd8121931825ea5b,0x2da1809830d81219,0x2ce48b3908265328,0x582c363196cb663,0x24b60995ae25436,0x16cb6630cc9c6c5b,0x16c6c360b0586c63,0x1008040c8d8b619,0x100802020100816,0x102c04020100e04,0x100204020100804,0x100804020100801,0x540804020125814,0x244209048100819,0x100804020d80821,0x240804020102e04,0xd8121631824285b,0x1008040b8106c09,0x1008040205c0804,0x5c2e363196cb663,0x100804020d82c17,0x10085b020100817,0x100804938d80804,0x100804020102e04,0x16c6c04020100804,0x106c041b0106c5b,0x34092d0b0102d0f,0x4b8b604068100804,0xd833271b064b604,0x1d808041b3446c21,0xd832161b3d8b636,0x840804108d86c36,0x5a32360b16cb616,0x10b6040b0d83216,0xd808190b0125e36,0xd8b65b]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_9 : List (List Nat) := [[w67,w92,w131,w146,w150,w158,w159],[w2,w67,w92,w131,w146,w150,w159],[w67,w92,w131,w144,w146,w150,w159],[w9,w67,w92,w131,w146,w150,w159],[w20,w67,w92,w131,w150,w157,w159],[w1,w20,w67,w92,w131,w150,w159],[w20,w67,w92,w130,w131,w150,w159],[w20,w25,w67,w92,w131,w150,w159],[w67,w79,w92,w104,w131,w150,w159],[w33,w67,w92,w104,w131,w150,w159],[w67,w92,w104,w108,w131,w150,w159],[w34,w67,w92,w104,w130,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_9 : LevelN true n117_T 8 n117_d8_9 :=
  levelStep_fast (nl := 122) (nx := n117_x7) (hintWords 512 7 [0x100804010080402,0x80401008040204,0x40401010080402,0x80402008040201,0x100804038100402,0x1c0e01008040204,0x40e010381c0e07,0x1c0e07008040201,0x100801020040e07,0x123601020040804,0x4020402010085b,0x40201008040215,0x540201008040201,0x5c02150a8542a01,0x802010a0040201,0x804140a8542a02,0x540e070381c2815,0x100804020242a15,0x402150a8541215,0x502a150a85c2a01,0x8c002038082a15,0x802010118c0804,0x82a15010502a02,0x1008143196c047d,0x540e010081c0e1a,0x1cb607038540e07,0x102a15058100e7d,0x10b65b020102a04,0x402150a96c087d,0x42a010a8540201,0x82a150a8502a15,0x5c0804013480407,0xd80402980d80402,0x16c0402008040417,0x646c020c8540414,0x1008170b85c6c02,0x5c0e070b8d80f14,0x1c02010381c6d31,0x1c0e360396c0e15,0x646c091b01c6c17,0xd808040485c0804,0x16c08150f078080d,0x102e04020d86c04,0xd82c170bcbc6c04,0x542a171b050b615,0x42a010a8040201,0x402170b85c0201,0x42e360a850b636,0x80201008080201,0x40201038040201,0x4031c020040207,0x4c82a01008040201,0x43215008040201,0x100402010082e01,0x40201008100804,0x80402010080402,0x100807020080402,0x1c0201008040804,0x1c0e071b01c0e07,0x100801020046c07,0x1008041b0100804,0x40201008040204,0x546c17008040201,0x100804020106c15,0x100804020100804,0x100804020100804,0x100804020100804,0x841221048100804,0x2c1609020100804,0x1008090218c1609,0x255609318100804,0x18c16040201008aa,0x10c6040582c160b,0x2ad5463020100804,0x10080b0201154ab,0x100804020100804,0x2c1604048100804,0x1008040f010160b,0x641609048100872,0x241209048241209,0x241232048241209,0x100809048243409,0x241272048241204,0x101204048103c09,0x10120b0202c080b,0x2c080b0202c080b,0x100809048241209,0x241209048241209,0x100809048241209,0x2ad540b0582c1609,0x1008040482554ab,0x2c0809020241604,0x24080b3182c160b,0x243c040f0101204,0x64121e02064121e,0x10e4040f0115404,0x2412090482412ac,0x241209048241209,0x241209048240804,0x241209048241209,0x4cc1232048241209,0x18c1204020241209,0x2b0e4725618d54aa,0x2c1209048241209,0x100804318241209,0x1c80804020240809,0x18ce4ac020101209,0x100804020795872,0x100804020100804,0x100804020100804,0x100804020103204,0x100804020100804,0x101204020102c04,0x580804020c80804,0x100804020100804,0x18c080402012680b,0x2442090481008b8,0x2a81204020100821,0x2558090b18c1214,0x2a8c6040201008ac,0x58e4720f2b0c6aa,0x1008040201008ac,0x1c95872020100804,0x100e04020115872,0x1c0407010100802,0x100804020040204,0x1d82a023b0500404,0x402010b8082c02,0x100201008040804,0x100804020100804,0x100e04020100804,0x1c0804020280804,0x40204030100804,0x100804020100201,0x1c0e070381c0804,0x1008010201c0e07,0x100204008100204,0x100804020040801,0x542815020100804,0x40202008040217,0x40e01008040401,0x6402010081c0201,0x540201008240201,0x100201050040201,0x40201010080402,0x80402020100401,0x80402010080402,0x101201008040202,0x180e070381c1204,0x40201008180c06,0x40201008040209,0x101204048040201,0x180c06020240809,0x40806010180406,0x100c04020100801,0x100804020100802,0x80c06010180c02,0x100201020180406,0x102c04038100804,0x1c2a04020100804,0x580c06030180e64,0x100801008100806,0x100804008100201,0x40801020040801,0x100804008040801,0x100804020100804,0x41404020101604,0x100804020100201,0x180c04020100804,0x1640859021640c06,0x643c092c810b204,0x24b20f048100859,0x1640859021640804,0x1008092c8300804,0x164b204048f0123c,0x2478091e0247804,0x24123c048247809,0x10b25902024123c,0xf41335048241209,0x2fce45a5f9697c5a,0x240804049640804,0x1640859021640859,0x10120904824b204,0x2fc7a63392fc0804,30]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_10 : List (List Nat) := [[w25,w34,w67,w92,w104,w150,w159],[w67,w89,w92,w104,w131,w150,w159],[w67,w92,w104,w129,w131,w150,w159],[w24,w67,w92,w104,w131,w150,w159],[w67,w78,w92,w104,w131,w150,w159],[w67,w92,w104,w131,w134,w150,w159],[w67,w92,w102,w104,w131,w150,w159],[w67,w90,w92,w104,w131,w150,w159],[w35,w67,w92,w104,w131,w150,w159],[w67,w87,w92,w104,w131,w150,w159],[w67,w92,w104,w105,w131,w150,w159],[w67,w92,w105,w131,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_10 : LevelN true n117_T 8 n117_d8_10 :=
  levelStep_fast (nl := 122) (nx := n117_x7) (hintWords 512 7 [0x100804020100804,0x102c04020100804,0x1008040217cbe04,0x240804020100804,0x17c085f0217c085f,0x10be1902010be04,0x30be040217c085f,0x17c0821221788804,0x11888145f110085f,0x17c08bf222fc8816,0x2fcbcbe2f118085f,0x17c08bf0b1c8bc1e,0x2fcbe042f810be04,0x1c0602012fc8c72,0xc06020701c0403,0x1880402008040407,0x54060e018082802,0x40664011dc040e,0x40201018100e01,0x1c08030481c0803,0x1c060a018240604,0xc0c070500c0803,0xc0e06018300e07,0x1c0607018040201,0xc16030380c0603,0x1c02070181c0607,0x40603038043407,0xc06150081c0207,0xc2a623b988c862,0x101202048080615,0x241202010100201,0x100802048240402,0x241202048240409,0x40204048081202,0x1881207048241204,0x541204020241209,0x1cee073201c1607,0x102209008040804,0x40801008341204,0x100201048101201,0x40801020040801,0x1881209048040201,0x241209020100804,0x10120604824120c,0x240809020241262,0x10080b0a82c2a04,0x100404020102804,0x5008040201c0804,0x40201068100804,0x40201020100204,0x100804058100804,0x10080c020100809,0x104202038080c04,0x100804020100201,0x81c15010501602,0x100201021900477,0x1c4215020100804,0x1cee073201c280b,0x10091b020040204,0x40801020100201,0x100801020040862,0x1008040202c0804,0x8040b0a82c2a04,0x8e407010080e07,0x404c0038080e07,0x82e02310080401,0x1804c00a8098064,0x100e01008040c02,0x1c0807008040201,0x240e04038100e09,0x1c16070381c1407,0x300e07038100c0a,0x402010081c0c06,0x1c0e070381c0e07,0x180e07030180e07,0x4e407038040e06,0x1c02060081c0207,0x300c62321882a01,0x80c0c060180c0c,0x100201020840407,0x100404020100804,0x1900417020100804,0x80c023b0540414,0x100804008040806,0x1008040b8100804,0x1cc8070a81c0804,0x100c723901c2e06,0x408048e0100201,0x100801008100801,0x40801008340804,0x100862008100204,0x100804008040201,0x100804020180804,0x101604020101404,0x240804020180804,0x80c15390180804,0x241202010240409,0x40204048240402,0x240409020100404,0x81202048240409,0x1881207048241209,0x240801008101209,0x1cc8070a8240804,0x40804031c80e06,0x2408010083c0209,0x241201008041a04,0x10140904824c409,0x181209048100804,0x41204048040204,0x40801020040801,0x240809020240204,0x1c80c06020240809,0xc42030118c0c15,0x30406036098cc602,0x10086302188c404,0x18cc6030700cc663,0x100803321dcee64,0xc02620080c0804,0x10080401824c604,0xc16030500c1203,0x300606320280609,0x18806040300c1877,0xc08040200cc603,0x190060b0182c0603,0x10c6040200cee03,0x10c403018100863,0x100603319880862,0x1900664021dc0864,0x40204008040203,0x40801008040801,0x40201008100201,0x100201008100201,0x40201020040201,0x40204008040204,0x40402010080801,0x100804020040201,0x80402010080402,0x40201008080402,0x1c0e07020100804,0x1c0e070381c0e07,0x40204008040201,0x40201020040201,0x100804020100201,0x542a150a8100804,0x3804030700c0409,0x3812c20180c120e,0x241209048241609,0x1dc120e3180c1c03,0x1016090480cc809,0x240803008680203,0x240604108100609,0xc08030580c1403,0x30ee0c01818c80a,0x2406210182c0c03,0xc0609018840609,0x1dc06640182c060b,0x24340b0d0841203,0x2cee0b0580c060b,0x84c6031080c1264,0x38066432024ee09,0x804020100c3464,0x40201008040401,0x40201008080202,0x80404020080401,0x80402010080402,0x40201038040402,0x402070081c0201,0x100809038040201,0x1c0e070381c0e09,0x240201008040e07,0x40201310040201,0x40215008040215,0x41601008041601,0x100201008240201,0x40201020040201,0x40206008040215,0x240809008041801,0x542a04048101204,0x81c02038082a15,0x240409010080201,0x81c15010381602,0x1c0201039900477,0x2c0e15049880e09,0x412073b81cc807,0x54021500834c40d,0x1881201058041601,0x54c40931024c409,0x2c2a0b]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_11 : List (List Nat) := [[w67,w92,w104,w131,w138,w150,w159],[w18,w67,w92,w104,w130,w131,w150,w159],[w18,w67,w92,w104,w131,w150,w159],[w67,w92,w104,w131,w145,w150,w159],[w67,w92,w130,w131,w145,w150,w159],[w67,w92,w131,w145,w150,w159],[w21,w67,w92,w130,w131,w150,w159],[w25,w67,w92,w104,w130,w131,w150],[w67,w72,w92,w104,w131,w150,w159],[w67,w83,w92,w104,w131,w150,w159],[w67,w92,w104,w109,w131,w150,w159],[w25,w67,w92,w104,w131,w153,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_11 : LevelN true n117_T 8 n117_d8_11 :=
  levelStep_fast (nl := 122) (nx := n117_x7) (hintWords 512 7 [0x25a800048001209,0x240009048001200,0x9048001200,0x240009003ecc809,0x780c00048001209,0x24120904878a24f,0x25a600038001209,0x180c00028140009,0x241209048240c06,0x100001000101209,0x180005028000209,0x100009048180c06,0x140a00020241200,0x240009048241200,0x241400048001600,0x100002048180009,0x241209028000a00,0x10c462020241209,0x2408040481c120c,0x180c0432190c864,0x241209048241206,0x241209048241209,0x190120904824120c,0x4d8121e048180c64,0x4a0121e04cdc121e,0x24c809048241209,0x240c09108181264,0x4e6700204818c809,0x24120901025a73a,0x78033c00cec081e,0x104204060241204,0x19016640518c1209,0x1c180403028c60b,0x30c180903018180c,0x78125004b549e09,0x3f0c809048241209,0x25420604a84c609,0x2418210607a0e06,0x30c609048841809,0x300c0606190c864,0x4963a21048180c0c,0x1903d3504ccc3d29,0x240c0c06018c664,0x24420c0498c1264,0x1818a1060184206,0x802020100804a1,0x80401008040201,0x40202008080804,0x80402010040201,0x80402010080402,0x40201008040e01,0x1c0209020101207,0x1c0e01008040201,0x180e070301c0e07,0x4c401008041201,0x42a01008040201,0x180201008540201,0x402010f0040201,0x100201008040209,0x240809020240809,0x540201008280204,0x40201030040201,0x182a15030040204,0x240409048241209,0x241209048081209,0x241209048241209,0x241209048241209,0x241209048241209,0x24120904cd81207,0x1903c62310781209,0x180c0603190c864,0x343c09048241209,0x241209320241209,0x241209030241215,0x24120904824321e,0x240c09048241209,0x188c862320241209,0x1900c06030180c06,0x3580407010180c06,0x40202048081202,0x642a027e9900402,0x1880e09030080c02,0x1c2a07008040e09,0x240c16038180e64,0x188120d310041a01,0x540c0931024c409,0x43c01030042a01,0x10120403054c806,0x78121e020780809,0x64121e020103209,0x10c804048101204,0x241206020180864,0x241209048241209,0x240804048241209,0x241209048241209,0x241209048241209,0x2412099b8244209,0x190c864320240804,0x241209030180c06,0x241209058241209,0x240809020100864,0x101209030100804,0x180c06320180c04,0x100804020240804,0x100804020100804,0x100804040240804,0x10093d320100804,0x101209048240804,0x241209048100804,0x241209020100804,0x100804020241209,0x101221048241209,0x190c864320100804,0x100804020240804,0x100804938100804,0x240804020100804,0x100809048241204,0x181204020000804,0x18800046b8001200,0x100800048000c09,0x6000000004,0x180009000181206,0xc06038000c06,0x40c01000100816,0x100800010240800,0x18000a000240004,0x280c00030001c0b,0x81206000180c11,0x240862310101200,0xa05000240804,0x100c16030180c06,0x1400040b0102c04,0xc04030100005,0x240809048000a05,0x180a00028000809,0x582c02030842c02,0x18c404290181806,0x1900c17020100c04,0x180c060b0580cfe,0x1880804020100806,0x242e0402004c401,0x58120c020100804,0x282c0b3202cc80a,0x18180c038301206,0x102e04310300806,0x1901816060100804,0x180c0c060180c0c,0x58092d0b0840804,0x10c404310102c04,0x10c8040b818080c,0x301806020300806,0x40202010080406,0x40201020040201,0x100804020100201,0x80402010080402,0x40201008080402,0x40201008040801,0x1c0e04020100804,0x1c0e07038180e07,0x40201008040206,0x40201008040801,0x40201008040801,0x40204008040204,0x40801008040801,0x100201008100201,0x100804020100201,0x182a15030100804,0x100804030100804,0x100816020100806,0x100804020102c04,0x100804020100804,0x4f40c0402044c804,0x100804030180c06,0x180c04020100804,0x180c06030180c06,0x100804020100806,0x18c864321900804,0x1008060b0180c06,0x100804024b80804,0x100804020100804,0x100804020100804,0x180c06020100804,0xc06]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8_12 : List (List Nat) := [[w67,w92,w104,w131,w153,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l8_12 : LevelN true n117_T 8 n117_d8_12 :=
  levelStep_fast (nl := 122) (nx := n117_x7) (hintWords 512 7 [0x18c404070184206,0x2c0c17020100c04,0x180c06070380c0e,0x102e04311880806,0x18420b058382e04,0x100806091dcef1a,0x10c404024d0092c,0x102e06021880862,0x48ee049e818080b,0x63202c0c04]) n117_cfg n117_l7 n117_len7 rfl (by decide +kernel)
def n117_d8 : List (List Nat) := (((n117_d8_0 ++ (n117_d8_1 ++ n117_d8_2)) ++ (n117_d8_3 ++ (n117_d8_4 ++ n117_d8_5))) ++ ((n117_d8_6 ++ (n117_d8_7 ++ n117_d8_8)) ++ ((n117_d8_9 ++ n117_d8_10) ++ (n117_d8_11 ++ n117_d8_12))))
theorem n117_l8 : LevelN true n117_T 8 n117_d8 := (LevelN_append (LevelN_append (LevelN_append n117_l8_0 (LevelN_append n117_l8_1 n117_l8_2)) (LevelN_append n117_l8_3 (LevelN_append n117_l8_4 n117_l8_5))) (LevelN_append (LevelN_append n117_l8_6 (LevelN_append n117_l8_7 n117_l8_8)) (LevelN_append (LevelN_append n117_l8_9 n117_l8_10) (LevelN_append n117_l8_11 n117_l8_12))))
def n117_x8 := toC16 n117_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len8 : 145 = n117_d8.length := by decide +kernel
def n117_d9_0 : List (List Nat) := [[w52,w67,w92,w104,w131,w150,w159],[w67,w92,w104,w131,w139,w150,w159],[w57,w67,w92,w104,w131,w150,w159],[w67,w92,w104,w131,w150,w155,w159],[w67,w92,w104,w131,w155,w159],[w59,w67,w92,w104,w131,w159],[w60,w67,w92,w104,w131,w150,w159],[w31,w67,w92,w104,w131,w150,w159],[w67,w82,w92,w104,w131,w150,w159],[w17,w67,w92,w104,w131,w150,w159],[w0,w67,w92,w104,w131,w150,w159],[w67,w91,w92,w104,w131,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l9_0 : LevelN true n117_T 9 n117_d9_0 :=
  levelStep_fast (nl := 145) (nx := n117_x8) (hintWords 512 7 [0x201008040201008,0x20100d04020100d,0x218c08040218a08,0x381008040441008,0x201008638201008,0x20100804020100f,0x201a08040201008,0x2010c8040201008,0x2194c9040201008,0x20ac08040201008,0x201008040201008,0x201008040201008,0x32c1a0d040201008,0x341c0e068341a0d,0x381c110683c1e0d,0x3822cd0783d9811,0x201208068241c0f,0x2012040498808c8,0x3412ce04820080d,0x25a0cf0683812ce,0x3c120f048341c0d,0x10080902188c404,0x3180808023441209,0x348100e040681009,0x11a604020201e08,0x101a0406810080d,0x188086202034080d,0x20100431010c404,0x240809020240809,0x38120e020441204,0x241e046a0242204,0x381e0e0d354080f,0x2010c5048359c09,0x1d81a096b1d81009,0x34ec0d04b601ad7,0x441208040241a0d,0x242263070241c63,0x3682e0f0483c2ed9,0x24ec09040241009,0x2012ce048201276,0x34c60906850120d,0x3410760b8242c09,0x20c6093b0201208,0x242e160405cc614,0x50c609069d9b676,0x242e160b05cc614,0x5c12170498c1263,0x201c0a0b98c2863,0x281a0e05324100a,0x3814cf07028160e,0x28100a070201414,0x281c0e050481c0e,0x2c1a08059901477,0x2c240a043701014,0x3741408050381608,0x190100a0702c100b,0x2dbc0d05990ee77,0x2c1c0b06828280d,0x38160d05034140e,0x2cee0b068281c0b,0x38160e058481464,0x2c1c0b6f828240a,0x190ee7732380140e,0x38161205020100a,0x2c240a0702c1e0a,0x34100e0583c140e,0x341a08650201008,0x21a00d040341a08,0x3c1012068381a0d,0x384100d040341e08,0x201c0871821c408,0x3941a0d0403c10e4,0x341c0e068341a0d,0x381ce60683c1e0d,0x39d4e90783dd0e7,0x20220d090381c0f,0x441c0d070341c08,0x381e0e08838220e,0x201a08040201008,0x3c100d04034100d,0x3ac100d040341e08,0x201e0809021d808,0x341a0d06bb41a0d,0x481e0f090341e0f,0x2010c70303c1e06,0x781a060783c1006,0x3640c0f0f0340c0f,0x181e176a8181e17,0x3cc80e03038c811,0x200c08030201006,0x181e060f0181e06,0x3c1c06079900c17,0x3c1006078181006,0x3b810170f034101e,0x3bc0c08321902417,0x3c01a1e0303c1e08,0x34c8640f05c1a1e,0x190c817030783c06,0x181e170bbc40c14,0x8100103190c806,0x340e0801034020d,0x189e40104020020d,0x44029d313cc029d,0x53a15070041c15,0x274420f0083c42f4,0x40202040080e02,0x34040d011880402,0x81a0206854040d,0x200e08008340e0d,0x1c2a073101c420d,0x1880e9d03a740e9d,0x42a0106989ea01,0x540221008840215,0x18940627b989ec62,0x241009500554015,0x2012c50482012f8,0x244209408241009,0x25c214048241209,0x842e090b025d663,0x3edf4210682420f9,0x341afd10bc812fc,0x38c611048201009,0x5dfc090898c1c09,0x2042ff0b83c120f,0x3e44210040201021,0x5cc6140418c1009,0x40600210485c2c08,0x50c70404c0c4302,0x242e160b05cc614,0x5c12170498c1263,0x1d810040b98c2863,0x3e44208043180905,0x3cc0906020340810,0x440808040101a04,0x10221a070101c1a,0x426100f0203d4307,0x188c404040201008,0x3701076020101004,0x2142087606810e2,0x3e442043118808ee,0x2034a552a941004,0x1010a1040401011,0x121a048642e1404,0x188086202188090e,0x43c081a02068c404,0x28434a10d0114204,0x201c0b07038100b,0x2c1c0b088381c08,0x38160d058381611,0x2c22140702c2214,0x2c1e640702c1008,0x20100804044c80e,0x201c08058201c0b,0x381c0b0702c1014,0x274100b321dcee64,0x381c0808820280b,0x1dcc80e04020100b,0x44817118802cc877,0x44160b0702c1614,0x3816143202cee0b,0x190ee7732044280b,0x181611320381664,0x31c0c080344c0c08,0x190e06040181806,0x1900c17033480c1e,0x480c06090440ce4,0x181e0f063bc0c06,0x3418f403450180d,0x320e068a831fc06,0x380c0e060440d16,0x303c0804018220c,0x4418100605c189d,0x301e0806030c80c,0x7a31170f0200c0f,0x182264320782f19,0x1902f1a03030240c,0x181812060182864,0x480c0c090300d1b]) n117_cfg n117_l8 n117_len8 rfl (by decide +kernel)
def n117_d9_1 : List (List Nat) := [[w67,w92,w104,w131,w146,w150,w159],[w67,w92,w131,w146,w150,w159],[w20,w67,w92,w131,w150,w159],[w34,w67,w92,w104,w131,w150,w159],[w67,w92,w104,w131,w150,w156,w159],[w36,w67,w92,w104,w131,w150,w159],[w67,w92,w104,w131,w150,w157,w159],[w1,w67,w92,w104,w131,w150,w159],[w67,w92,w104,w130,w131,w150,w159],[w25,w67,w92,w104,w131,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l9_1 : LevelN true n117_T 9 n117_d9_1 :=
  levelStep_fast (nl := 145) (nx := n117_x8) (hintWords 512 7 [0x41a04068080e02,0x10040d02034020d,0x41a0104008ec04,0x81a0d010340408,0x101a02068081a15,0x3408f500860020d,0x1c0f0a020120021,0x200ef300820031c,0x640f1703c400e15,0x341a04068340807,0x123a0d00c74020d,0x64020d02478020d,0x41a040c8041a04,0x68081506834091f,0x4880819024864004,0x41c15070042215,0x3c320f00c924611,0x3432150c8564a01,0x36c1ad306b2c1a18,0x395bc0d938364c0d,0x3c01a1906bb4320d,0x4a0310c858620501,0x6622180c8625218,0x341a0d0c0643318,0x665b2c0ccae5419,0x6663300ccbe5c19,0x643219998643332,0x341a0d068341a19,0x341ac4068341a0d,0x341a0d068341a0d,0x341a0d068341a0d,0x341a0d068341a0d,0x2761a9d818341a0d,0x2e13b194ec493ab8,0x2e26cb89acd1709d,0x570b85c2e26eb8,0x20080d008340808,0x10100104011e401,0x3408c406c740338,0x38020e02044020d,0x41e049c8042204,0x340407014e8080f,0x100802020040204,0x342a02068500409,0x402040b8082c02,0x261c04024101204,0x580e17038500e15,0x34091d008340807,0x4080102004080d,0x240809020240204,0x502b3c02024093b,0x81c02038082e15,0x500462010080201,0x81c15010381602,0x380408008380208,0x4020732008ee02,0x482a073101c2807,0x67a07038381607,0x1cc808038380208,0x34c51e009880e77,0x41c15070342a01,0x2c020b07034020e,0x4f8c462059882a01,0x1927e62070041c01,0x541c0e0a988ee62,0x3802123202c2a0b,0x81001070041e64,0x3d0020801034020d,0x68007040041007,0x682629c8041e0f,0x382a1100d08c525,0x341a06088541c01,0x40202068080e02,0x1900417011880402,0x80c0206854040d,0x1c2e07008040e06,0x180e64038540e62,0x4c406091c80f1a,0x54021500834c51f,0x34e40f008340c01,0x1880c62321882a0f,0x380c15390180c72,0x10c462020384221,0x381663318100863,0x38080831838c60b,0x1dcee640718c1004,0x10c604311880864,0x38160b0918cc604,0x3808080250cc663,0x10c8773b9901063,0x18808049a0125404,0x101c0406810c404,0x188086202510080e,0x38080e058382463,0x10ee04320382204,0x2cc80b320381c0b,0x101e64070102464,0x38120e04820120e,0x24100e070241009,0x38160e04d141c08,0x341c0b070268f46,0x381c0b08838120d,0x1901c09079901c09,0x38120e048381212,0x241209048241609,0x1dc120e318241c0b,0x2416f60882cc809,0x18c160b31824341a,0x4ac3409321dcee64,0x2c160b058266a0b,0x2c1c093202cee0b,0x24ee0907048c60e,0x2c24640702cc864,0x24a209660258609,0x20134804820121e,0x24120904825b209,0x18121231825d064,0x3dd861e788181212,0x52a920861bf8121e,0x18c130f618241009,0x182c160318cc864,0x7a9b4ca58781a09,0x4801339048369c0d,0x4ec13360f4b65921,0x783c0631990c81e,0x19022090783c1206,0x53c0c1132038120e,0x482e63049901212,0x1900d4f0303c120f,0x18100409018c812,0x41c0808033540950,0x12a216040101016,0x34092502548080d,0x54cc8110203c1e04,0x44246407012a80e,0x1842060953c0c12,0x100c040318808cd,0x580ce9320182e04,0x1880806030180c12,0x582e040205c0862,0x582d1b03058c864,0x4be5d22020100c12,0x10c4049e0126e04,0x102e06021880862,0x5c1e04a78180864,0xc64320181e12]) n117_cfg n117_l8 n117_len8 rfl (by decide +kernel)
def n117_d9 : List (List Nat) := (n117_d9_0 ++ n117_d9_1)
theorem n117_l9 : LevelN true n117_T 9 n117_d9 := (LevelN_append n117_l9_0 n117_l9_1)
def n117_x9 := toC16 n117_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len9 : 22 = n117_d9.length := by decide +kernel
def n117_d10_0 : List (List Nat) := [[w67,w92,w104,w131,w150,w159]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_l10_0 : LevelN true n117_T 10 n117_d10_0 :=
  levelStep_fast (nl := 22) (nx := n117_x9) (hintWords 256 8 [0xd0d0d0dc40d100d,0xdc8c70dc60dc50d,0x100dca0d120dc912,0x101210cd10cc0dcb,0xd00d101212cf12ce,0x120dd40dd3d20dd1,0x12d7d612d50d120d,0x12121212d91212d8]) n117_cfg n117_l9 n117_len9 rfl (by decide +kernel)
def n117_d10 : List (List Nat) := n117_d10_0
theorem n117_l10 : LevelN true n117_T 10 n117_d10 := n117_l10_0
def n117_x10 := toC16 n117_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_len10 : 1 = n117_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n117_L : LowN true n117_R n117_T 11 :=
  lowSearch n117_B n117_l10 (by decide +kernel)


def raw : Nat := 18389529011332347765
def wit : Circuit := ⟨[⟨.or, [4, 0]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 6]⟩, ⟨.or, [14, 13]⟩, ⟨.not, [10]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n117_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 5) (p3 := 7)
    (by decide +kernel) (by decide +kernel) n117_B n117_L h hlt

end PEqualNP.Outside.V_meta_127795__k13

theorem PEqualNP.Outside.V_meta_127795__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389529011332347765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18389529011332347765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127795__k13.upper, PEqualNP.Outside.V_meta_127795__k13.lower⟩
