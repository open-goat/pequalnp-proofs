import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127374__k13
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
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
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
def w0:=0xaaaaaaaaaaaaaaaa
def w1:=0xf0f0f0f0f0f0f0f0
def w2:=0xff00ff00ff00ff00
def w3:=0xffffffff00000000
def w4:=0xcccccccccccccccc
def w5:=0xffff0000ffff0000
def w6:=0xaa00aa00aa00aa00
def w7:=0xffff000000000000
def w8:=0xffffccccffffcccc
def w9:=0xf0f0f0f000000000
def w10:=0xffccffccffccffcc
def w11:=0xf000f000f000f000
def w12:=0x55ff000055ff0000
def w13:=0xaaaaaaaa00000000
def w14:=0x5050505050505050
def w15:=0xff00cc00ff00cc
def w16:=0xaa00aa00aa00aa
def w17:=0xf000f000f000f0
def w18:=0xff00ff0000000000
def w19:=0xc0c0c0c0c0c0c0c0
def w20:=0x50f050f050f050f0
def w21:=0xf050f050f050f050
def w22:=0xa0a0a0aaaaaaaaa
def w23:=0x55ff55ff00000000
def w24:=0xa000a000a000a000
def w25:=0xf000f00ff00ff00
def w26:=0xaa00aa0000000000
def w27:=0xff00ff00000000
def w28:=0xaa0aaa0aaa0aaa0a
def w29:=0x55ff44cc55ff44cc
def w30:=0xa0a0a0a0a0a0a0a0
def w31:=0xf0f00000f0f00000
def w32:=0x8888888888888888
def w33:=0xff000000ff0000
def w34:=0x5fff00005fff0000
def w35:=0xff000000ff000000
def w36:=0x50505050f0f0f0f0
def w37:=0xf000f00000000000
def w38:=0xaf00af00af00af00
def w39:=0xaaaa0000aaaa0000
def w40:=0xeecceecceecceecc
def w41:=0x55ff0000ffff0000
def w42:=0x5500550055005500
def w43:=0x55cc55cc55cc55cc
def w44:=0xa0a0a0a000000000
def w45:=0x5fff5fff00000000
def w46:=0xaa00aa00ff00ff00
def w47:=0xcc00cc00cc00cc
def w48:=0x55005500ff00ff00
def w49:=0x55550000ffff0000
def w50:=0xaa00ff00aa00ff00
def w51:=0x2a2a2a2a2a2a2a2a
def w52:=0xc0c0c0c0c0c0c0c
def w53:=0xf000f000f000f00
def w54:=0xaa00aa00aaaaaaaa
def w55:=0xf0ff000000ff0000
def w56:=0xaaa0aaa0aaa0aaa
def w57:=0xf0f0000ffff0000
def w58:=0x50ff000050ff0000
def w59:=0x5555555500000000
def w60:=0x55ff000000ff0000
def w61:=0xffffaa00ffffaa00
def w62:=0xaaa0aaaaaaaaaaa
def w63:=0xfff0ccc0fff0ccc
def w64:=0xaafaaafaaafaaafa
def w65:=0xddffccccddffcccc
def w66:=0xffaaffaaffaaffaa
def w67:=0xf0f00000f0f0
def w68:=0xff00ff00ff00
def w69:=0xf00ff000f00ff00
def w70:=0xf0f00000f0f0000
def w71:=0x7700770077007700
def w72:=0xaa00aaaaaa00aaaa
def w73:=0xafafafaf00000000
def w74:=0xf000ff00f000ff00
def w75:=0xfcccfcccfcccfccc
def w76:=0xfffff0f0fffff0f0
def w77:=0xa0a0a0a0a0a0a0a
def w78:=0x50ff50ff00000000
def w79:=0x5555000055550000
def w80:=0x55ff000000000000
def w81:=0x5f5f0000ffff0000
def w82:=0xaa00ffccaa00ffcc
def w83:=0xaa00ffff00000000
def w84:=0xaaffaaff00000000
def w85:=0xf0ffc0cc00ff00cc
def w86:=0xf500f50055005500
def w87:=0xffffaa00aa00aa00
def w88:=0xaa00aaaaaaaaaa
def w89:=0x2222222222222222
def w90:=0x44cc44cc44cc44cc
def w91:=0x5555ffff00000000
def w92:=0x5f005f00ff00ff00
def w93:=0xa0f0a0f000f000f0
def w94:=0xffaaffaaff00ff00
def w95:=0xf0f0f000f0f0f0
def w96:=0xffffff00000000
def w97:=0xa000a00aa00aa00
def w98:=0xa0aaaaa0a0aaaaa
def w99:=0xf0fffff00000000
def w100:=0x3f003f003f003f00
def w101:=0x5fff4ccc5fff4ccc
def w102:=0xa0aaa0aa00aa00aa
def w103:=0xcc00cc00cc00cc00
def w104:=0xf000f0f0f000f0f0
def w105:=0xf050f05050505050
def w106:=0xff00f000ff00f000
def w107:=0xffaaffaa00000000
def w108:=0xffccffcccccccccc
def w109:=0xfff0fff0ff00ff00
def w110:=0xaaaaaaaaaaaa
def w111:=0xf0f0f0f0f0f0
def w112:=0xaa00aa00000000
def w113:=0xaaaaaa00aaaaaa
def w114:=0xf000f000000000
def w115:=0xff00ccffffcccc
def w116:=0xfff00000fff0000
def w117:=0x2222aaaa2222aaaa
def w118:=0x22aa22aa22aa22aa
def w119:=0x3030303030303030
def w120:=0x3030f0f03030f0f0
def w121:=0x3f3f00003f3f0000
def w122:=0x4444444444444444
def w123:=0x5050f0f05050f0f0
def w124:=0x55aa55aa55aa55aa
def w125:=0x55ff00ff00000000
def w126:=0x55ffffff00000000
def w127:=0xaa0aaa0a00000000
def w128:=0xaa0aaa0aaaaaaaaa
def w129:=0xaaaa000000000000
def w130:=0xcccc0000cccc0000
def w131:=0xeccceccceccceccc
def w132:=0xefccefccefccefcc
def w133:=0xf0000000f0000000
def w134:=0xf000f000f0f0f0f0
def w135:=0xf050f05000000000
def w136:=0xf0f0000000000000
def w137:=0xf500f500f500f500
def w138:=0xf8f8f8f8f8f8f8f8
def w139:=0xfcfcfcfcfcfcfcfc
def w140:=0xff00ffff00000000
def w141:=0xff55ff5500000000
def w142:=0xffffff00ff00ff00
def w143:=0xff000000ff00
def w144:=0xf000f0f0f0f0f0
def w145:=0xff0000ffff0000
def w146:=0xccc0ccc0ccc0ccc
def w147:=0xfff0cccffffcccc
def w148:=0xfff0fff00000000
def w149:=0x2020aaaa2020aaaa
def w150:=0x4c4c4c4c4c4c4c4c
def w151:=0x50ff40cc50ff40cc
def w152:=0x50ff50ff50505050
def w153:=0x5544554455445544
def w154:=0x55cc55ccffccffcc
def w155:=0x55f5000055f50000
def w156:=0x55f555f500000000
def w157:=0x55ff000055550000
def w158:=0x55ff44cc00ff00cc
def w159:=0x55ff44ccffffcccc
def w160:=0x5f005f005f005f00
def w161:=0x7070707070707070
def w162:=0x8080808080808080
def w163:=0x8800880088008800
def w164:=0xa000f0f0a000f0f0
def w165:=0xa0a0aaaa0000aaaa
def w166:=0xa0aaa0aaa0aaa0aa
def w167:=0xa0ffa0ec00ff00cc
def w168:=0xa2a2a2a2a2a2a2a2
def w169:=0xaa000000aa000000
def w170:=0xaa00aa22aa00aa22
def w171:=0xaa00ff0000000000
def w172:=0xaa0aaaaaaa0aaaaa
def w173:=0xaa88aa88aa88aa88
def w174:=0xaaaaffff00000000
def w175:=0xaafaaafa00f000f0
def w176:=0xaaff0000aaff0000
def w177:=0xaaff88ccaaff88cc
def w178:=0xaaffaaaa00ff0000
def w179:=0xc000c000c000c000
def w180:=0xcfcccfccffccffcc
def w181:=0xcfcf0000cfcf0000
def w182:=0xdfffccccdfffcccc
def w183:=0xececececcccccccc
def w184:=0xeecceecccccccccc
def w185:=0xeecceeccffccffcc
def w186:=0xeeeeeeeeeeeeeeee
def w187:=0xf050f050f0f0f0f0
def w188:=0xf0faf0fa00aa00aa
def w189:=0xf0faf0faf0faf0fa
def w190:=0xf300f300f300f300
def w191:=0xfaf0faf0aa00aa00
def w192:=0xff00000000000000
def w193:=0xff000000ffff0000
def w194:=0xff000f00ff000f00
def w195:=0xff0fff0f00000000
def w196:=0xff50ff50ff50ff50
def w197:=0xff55ff00ff55ff00
def w198:=0xff55ff55ff00ff00
def w199:=0xfff0ff00fff0ff00
def w200:=0xffffa000ffffa000
def w201:=0xffffaa00ffff0000
def w202:=0xffffaf00ffffaf00
def w203:=0xcccc0000cccc
def w204:=0xa000a000a000a0
def w205:=0xaa000000aa0000
def w206:=0xaa002200aa0022
def w207:=0xaaaaaaaaaaaaaa
def w208:=0xcc0ccc00cc0ccc
def w209:=0xf0000000f00000
def w210:=0xf0f0f0f0f0f0f0
def w211:=0xff000000000000
def w212:=0xa000a000a000a00
def w213:=0xa0aaaaaaaaaaaaa
def w214:=0xaaaaaaa0aaaaaaa
def w215:=0xcae0cae0cae0cae
def w216:=0xccc00cc0ccc00cc
def w217:=0xf00ff00ff00ff00
def w218:=0xfaf0000ffff0000
def w219:=0xfafffff00000000
def w220:=0xff00ff0ff00ff00
def w221:=0xfff0000ffff0000
def w222:=0xfff00f0ffff00f0
def w223:=0xfffffff00000000
def w224:=0x22222a2a22222a2a
def w225:=0x2a2a0a0a2a2a0a0a
def w226:=0x2a2aaaaa2a2aaaaa
def w227:=0x3000330030003300
def w228:=0x30f030f030f030f0
def w229:=0x3232323232323232
def w230:=0x3300330033003300
def w231:=0x3333000033330000
def w232:=0x50005000f000f000
def w233:=0x50005000ff00ff00
def w234:=0x5050f0f0f0f0f0f0
def w235:=0x50f0505050f05050
def w236:=0x50f050f000000000
def w237:=0x50f050f050505050
def w238:=0x50f050f0f0f0f0f0
def w239:=0x50f0f0f050f0f0f0
def w240:=0x50ff505050ff5050
def w241:=0x50fff0ff00000000
def w242:=0x5454545454545454
def w243:=0x5500550000000000
def w244:=0x5500ff005500ff00
def w245:=0x5500ff00ff00ff00
def w246:=0x55aa55aaff00ff00
def w247:=0x55f50000ffff0000
def w248:=0x55f5ffff00000000
def w249:=0x55ff00ff55550000
def w250:=0x55ff555500000000
def w251:=0x55ff555500ff0000
def w252:=0x5f00ff005f00ff00
def w253:=0x5f4c5f4cffccffcc
def w254:=0x5f5f4c4cffffcccc
def w255:=0x88aa88aa88aa88aa
def w256:=0xa000a00000000000
def w257:=0xa000a000a0a0a0a0
def w258:=0xa000a000aaaaaaaa
def w259:=0xa000a000f0f0f0f0
def w260:=0xa000a0a0a000a0a0
def w261:=0xa000aaaaa000aaaa
def w262:=0xa000b030a000b030
def w263:=0xa000fccca000fccc
def w264:=0xa000ffcca000ffcc
def w265:=0xa0a00000a0a00000
def w266:=0xa0a0aaaaa0a0aaaa
def w267:=0xa0a0f0f00000f0f0
def w268:=0xa0aa00aaa0aa00aa
def w269:=0xa0f000f0a0f000f0
def w270:=0xaa000000ffff0000
def w271:=0xaa00aaaa00000000
def w272:=0xaa00aaaa0000aaaa
def w273:=0xaa00aaaaaaaaaaaa
def w274:=0xaa00ff000000ff00
def w275:=0xaa00ffcc0000ffcc
def w276:=0xaa00ffccff00ffcc
def w277:=0xaa00ffccffccffcc
def w278:=0xaa0a0000aa0a0000
def w279:=0xaa0a0000ffff0000
def w280:=0xaa0a0a0aaa0a0a0a
def w281:=0xaa0aaa0a0a0a0a0a
def w282:=0xaa0affff00000000
def w283:=0xaaa0aa00aaa0aa00
def w284:=0xaaa0aaa0aa00aa00
def w285:=0xaaaa0000ffff0000
def w286:=0xaaaa00aa00aa00aa
def w287:=0xaaaa0a0a0a0a0a0a
def w288:=0xaaaa0a0aaaaa0a0a
def w289:=0xaaaaaa00aa00aa00
def w290:=0xaaccaacc00cc00cc
def w291:=0xaaff00ff00000000
def w292:=0xaaff88cc00ff00cc
def w293:=0xaaffaaaaaaffaaaa
def w294:=0xaaffaaeeaaffaaee
def w295:=0xaaffaaffaa00aa00
def w296:=0xaaffaaffaaaaaaaa
def w297:=0xaf000f00af000f00
def w298:=0xaf00af0000000000
def w299:=0xaf00af000f000f00
def w300:=0xaf00ffccaf00ffcc
def w301:=0xaf0faa00ffffaa00
def w302:=0xaf0faf0f00000000
def w303:=0xafaf0000afaf0000
def w304:=0xafaf0f0f00000000
def w305:=0xb300b300b300b300
def w306:=0xc000cc00c000cc00
def w307:=0xc0c00000c0c00000
def w308:=0xc0c0ccccc0c0cccc
def w309:=0xc0c0f0f0c0c0f0f0
def w310:=0xc4c4c4c4c4c4c4c4
def w311:=0xcccc0c0ccccc0c0c
def w312:=0xccccc0c0ccccc0c0
def w313:=0xd050d050d050d050
def w314:=0xd5d50000d5d50000
def w315:=0xdcdcdcdcdcdcdcdc
def w316:=0xdcffccccdcffcccc
def w317:=0xddccddccffccffcc
def w318:=0xddffccccccffcccc
def w319:=0xddffccccffffcccc
def w320:=0xe0e0e0e0e0e0e0e0
def w321:=0xf000f0f000000000
def w322:=0xf000f0f00000f0f0
def w323:=0xf000ff000000ff00
def w324:=0xf0500000f0500000
def w325:=0xf0505050f0505050
def w326:=0xf050f0f0f050f0f0
def w327:=0xf0f000f000f000f0
def w328:=0xf0f000f0f0f000f0
def w329:=0xf0f0505050505050
def w330:=0xf0ff000000000000
def w331:=0xf0ff0000f0ff0000
def w332:=0xf0ff00ff00000000
def w333:=0xf0fff0f000ff0000
def w334:=0xf5005500f5005500
def w335:=0xf555f55500000000
def w336:=0xf5f5555500000000
def w337:=0xf5ffa000f5ffa000
def w338:=0xf5fff000f5fff000
def w339:=0xfaaafaaafaaafaaa
def w340:=0xfaf0faf0faf0faf0
def w341:=0xfafafafafafafafa
def w342:=0xfccc0000fccc0000
def w343:=0xfcccfccccccccccc
def w344:=0xfcccffccfcccffcc
def w345:=0xfcf0fcf0fcf0fcf0
def w346:=0xfcffccccccffcccc
def w347:=0xff000f000f000f00
def w348:=0xff003300ff003300
def w349:=0xff00550055005500
def w350:=0xff0aff0aff0aff0a
def w351:=0xff0f0000ff0f0000
def w352:=0xff0f0f0f00000000
def w353:=0xff33f030ff33f030
def w354:=0xff550000ff550000
def w355:=0xff55555500000000
def w356:=0xff88ff88ff88ff88
def w357:=0xffaa0000ffaa0000
def w358:=0xffaaff0000000000
def w359:=0xffaaff00ffaaff00
def w360:=0xffcc00ccffcc00cc
def w361:=0xffff0f00ffffff00
def w362:=0xffffa0a0ffff0000
def w363:=0xffffaa00ffffff00

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2:=[[w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1080317444951510782
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s1_QM : List Nat := [1,256,4096,8192,16384,32768]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0]]
def s1_d_3:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 9262356915991249034
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,8,128,32768]
def s2_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 4095 4 12 4096 68736258049 281474976710655 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := []
def s2_d_3:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 9259542166223487114
def s3_R : List Nat := [0,1,2,3,4]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (12297829382473034410,4,[3,4,2,1],true) := mkSlice (w := 1) s3_B s1_B s1_L (by decide +kernel)
def s3_Z : List SliceD := [(12297829382473034410,4,[3,4,2,1],true)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,7,15,23,31],[0,2,4,5,6,8,9,10,11,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,128,32768,8388608,2147483648]
def s3_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 67108863 6 26 67108864 (ofL [4503599694479361,17592186306560,1024]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_4:=[[w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 1 [0]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 5 := lowSearch s3_B s3_l_4 (by decide +kernel)

def s4_T : Nat := 12948046500200494
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,32]
def s4_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 4095 4 12 4096 68736258049 281474976710655 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_3:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 10995706271387654296
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,128]
def s5_QM : List Nat := [1,2,4,32,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 31 3 5 32 1057 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1:=[[w229,w0],[w242,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2:=[[w119,w0,w4],[w14,w0,w4],[w0,w4,w341],[w0,w4,w139]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 2 [16]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3:=[[w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [786]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 3182967604875373612
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32]
def s6_QM : List Nat := [1,2,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 31 3 5 32 1057 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,1,2,3]]
def s6_d_1:=[[w4,w320],[w315,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 2 = s6_d_1.length := rfl
def s6_d_2:=[[w89,w4,w1],[w14,w4,w1],[w30,w4,w1],[w4,w186,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 2) (nx := s6_x_1) (decHints s6_P 2 [1]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 4 = s6_d_2.length := rfl
def s6_d_3:=[[w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 4) (nx := s6_x_2) (decHints s6_P 4 [0x1203]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 12442509728149187756
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,32,128]
def s7_QM : List Nat := [1,2,16,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_2:=[[w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 3 := lowSearch s7_B s7_l_2 (by decide +kernel)

def s8_T : Nat := 11076772301649779128
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (3689348814741910323,3,[2,3,0],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
def s8_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false),(17361641481138401520,4,[3,1,0],true),(3689348814741910323,3,[2,3,0],false),(71777214294589695,3,[0,2,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(3,[]),(1,[]),(0,[(1,1,2)]),(1,[(1,0,1)]),(0,[(1,1,2),(3,0,3)]),(1,[(1,1,0),(0,2,3)]),(0,[(1,0,2)]),(1,[(3,0,2)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[3,4,5,7,8,11,12,15],[0,1,2,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [8,16,32,128,256,2048,4096,32768]
def s8_QM : List Nat := [1,2,4,64,512,1024,8192,16384]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 10 10 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4,5,6,7,10,11,12,13,8,9,14,15],[16]]
def s8_d_3:=[[w153,w4,w1,w2],[w153,w4,w1,w10],[w173,w4,w1,w2],[w173,w4,w1,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 4 [0x7766]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 4 = s8_d_3.length := rfl
def s8_d_4:=[[w16,w0,w4,w1,w2],[w89,w0,w4,w1,w2],[w230,w0,w4,w1],[w0,w4,w186,w1,w2],[w0,w4,w1,w2,w66],[w0,w4,w1,w2,w10],[w0,w4,w1,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 4) (nx := s8_x_3) (decHints s8_P 22 [0x34528a1b1122122b,0x4520e190b0]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 7 = s8_d_4.length := rfl
def s8_d_5:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 7) (nx := s8_x_4) (decHints s8_P 26 [0x300283b21e0190b1,0xe0300a215b4b10e0,0]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T : Nat := 9851774511022115000
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,128,2048,32768]
def s9_QM : List Nat := [1,2,4,64,256,512,1024,4096,8192,16384]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 7957419012188434030
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := fun _ h => by cases h
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,4,8,32,64]
def s10_QM : List Nat := [1,16,128]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 7 5 3 8 4681 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3]]
def s10_d_1:=[[w168,w4],[w0,w310]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_1 : LevelN true s10_T 1 s10_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 0) rfl rfl (by decide +kernel)
def s10_x_1 := toC16 s10_d_1
theorem s10_n_1 : 2 = s10_d_1.length := rfl
def s10_d_2:=[[w77,w0,w4],[w52,w0,w4],[w30,w0,w4],[w0,w19,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_2 : LevelN true s10_T 2 s10_d_2 := levelStep_fast (nl := 2) (nx := s10_x_1) (decHints s10_P 2 [1]) s10_cfg s10_l_1 s10_n_1 rfl (by decide +kernel)
def s10_x_2 := toC16 s10_d_2
theorem s10_n_2 : 4 = s10_d_2.length := rfl
def s10_d_3:=[[w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 4) (nx := s10_x_2) (decHints s10_P 4 [0x1302]) s10_cfg s10_l_2 s10_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 9475718203972813696
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s11_B s5_B s5_L (by decide +kernel)
def s11_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [128,256,512,32768]
def s11_QM : List Nat := [1,2,4,8,16,32,64,1024,2048,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x5e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 3237011625050123500
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s10_B s10_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s12_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0x5e0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 9867537350239750384
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s13_B s7_B s7_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,32,64,128,2048,32768]
def s13_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_3:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 9476575823042678656
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s14_B s8_B s8_L (by decide +kernel)
def s14_Z : List SliceD := [(12297829382473034410,6,[1,2,3,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[7,8,9,10,11,15,16,17,23,24,25,31],[0,1,2,3,4,5,6,12,13,14,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [128,256,512,1024,2048,32768,65536,131072,8388608,16777216,33554432,2147483648]
def s14_QM : List Nat := [1,2,4,8,16,32,64,4096,8192,16384,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_6:=[[w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [0x20fe0]) s14_cfg (LevelN_nil true s14_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 3093457196460944110
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s15_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 7668058320836127338
def s16_R : List Nat := [0,1,2]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,64]
def s16_QM : List Nat := [1,4,16,128]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 15 4 4 16 4369 65535 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := [[0,1,2,3,4]]
def s16_d_1:=[[w0,w19]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_1 : LevelN true s16_T 1 s16_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 0) rfl rfl (by decide +kernel)
def s16_x_1 := toC16 s16_d_1
theorem s16_n_1 : 1 = s16_d_1.length := rfl
def s16_d_2:=[[w52,w0,w4],[w119,w0,w1],[w0,w19],[w0,w19,w4],[w0,w19,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_2 : LevelN true s16_T 2 s16_d_2 := levelStep_fast (nl := 1) (nx := s16_x_1) (decHints s16_P 2 [0]) s16_cfg s16_l_1 s16_n_1 rfl (by decide +kernel)
def s16_x_2 := toC16 s16_d_2
theorem s16_n_2 : 5 = s16_d_2.length := rfl
def s16_d_3:=[[w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 5) (nx := s16_x_2) (decHints s16_P 5 [0x10243]) s16_cfg s16_l_2 s16_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 7694517372380015304
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s17_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (17361641481138401520,4,[1,0,3],false) := mkSlice (w := 4) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s17_B s16_B s16_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(14757395258967641292,4,[0,2,3],false),(17361641481138401520,4,[1,0,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_3
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,2)]),(2,[(0,1,2)]),(3,[(0,1,2)]),(1,[(0,0,2)]),(0,[(2,0,2)]),(2,[(2,1,2)]),(3,[(2,1,2)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(1,[(2,0,2)])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,64,128,512,2048,8192,16384]
def s17_QM : List Nat := [1,2,4,16,32,256,1024,4096,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 14 14 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0,1,2,3,5,6,4,7,9,14,16,10,17,18,19,8],[15,20,21,22,23,24,25,26,27,36,38,44,52,28,29,39],[40,41,42,45,46,47,48,49,50,53,11,12,13,30,31,32],[33,34,35,37,43,51]]
def s17_d_3:=[[w56,w6,w4,w1],[w215,w0,w4],[w146,w0,w19,w2],[w118,w6,w4,w1],[w51,w32,w19,w2],[w51,w6,w19,w4],[w51,w6,w4,w1],[w90,w32,w6,w1],[w90,w6,w0,w19],[w90,w0,w19,w2],[w150,w0,w19,w2],[w32,w6,w19],[w32,w6,w19,w1],[w32,w6,w19,w2],[w0,w305,w4,w1],[w0,w4,w313,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 10 [0x5140461e544]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
theorem s17_n_3 : 16 = s17_d_3.length := rfl
def s17_d_4:=[[w16,w52,w0,w4],[w16,w0,w19,w4],[w16,w0,w19,w4,w1],[w56,w0,w4,w1,w2],[w52,w6,w0,w4],[w52,w6,w0,w4,w2],[w146,w0,w4,w1,w2],[w118,w0,w4,w1,w2],[w51,w0,w19,w4,w2],[w51,w0,w4,w1,w2],[w228,w0,w4,w1,w2],[w100,w0,w19,w4,w2],[w100,w0,w4,w1,w2],[w90,w6,w0,w4,w1],[w90,w0,w4,w1,w2],[w150,w0,w4,w1,w2],[w20,w6,w0,w4,w1],[w20,w0,w4,w1,w2],[w160,w0,w4,w1,w2],[w161,w0,w4,w1,w2],[w71,w0,w4,w1,w2],[w162,w0,w19,w4,w2],[w162,w0,w4,w1,w2],[w163,w6,w0,w4,w1],[w163,w0,w4,w1,w2],[w32,w6,w4,w1],[w32,w6,w4,w1,w2],[w32,w0,w19,w1,w2],[w32,w0,w19,w2],[w24,w6,w0,w4,w1],[w24,w0,w4,w1,w2],[w30,w0,w19,w4,w2],[w6,w0,w19,w4],[w6,w0,w19,w4,w1],[w6,w0,w19,w4,w2],[w6,w0,w103,w4,w1],[w6,w0,w4,w11,w1],[w0,w179,w19,w4,w2],[w0,w179,w4,w1,w2],[w0,w19,w4,w11,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 16) (nx := s17_x_3) (decHints s17_P 140 [0xe5656840b885b80b,0xb62e490384b8661,0x21b03c2a210b774b,0xb03125216b13b2b1,0x3430ab2c319b08b7,0x7b744003371b6ab0,0x1cb20db3177bbcb7,0x966bbdb62b655221,0xb763b68b7650ab04,0x9b1446cb6b04466b,0x15a49001b100e5db,0x5a1]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
theorem s17_n_4 : 40 = s17_d_4.length := rfl
def s17_d_5:=[[w16,w0,w4,w1],[w52,w0,w4,w2],[w32,w0,w4,w1,w2],[w30,w0,w4,w1,w2],[w6,w0,w4,w1],[w6,w0,w4,w1,w2],[w0,w19,w4,w1,w2],[w0,w19,w4,w2],[w0,w103,w4,w1,w2],[w0,w4,w11,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 40) (nx := s17_x_4) (decHints s17_P 219 [0xd9885ba5e07e3030,0xb3b1e13e21211e21,0xeb0e02e14b90b4b2,0xc001006d33fb5d22,0xeb02117c6c1004c5,0x2004d330c003c11,0x9ddb778d03028c0e,0x9cac045e04c02d44,0x20c2c11fb0372b44,0x330e04005c003d2,0xeb433dc733cc3bbc,0x2aac6228c16c09b0,0x11220e1cb331c0e1,0x17c168b67d252ec5,0xad12165b569cbc1e,0xc07b0fb151e1bb55,0xc133e1ab221c133c,0x6b11c3dcfc201b00,0x232e230d32ec1]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
theorem s17_n_5 : 10 = s17_d_5.length := rfl
def s17_d_6:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 10) (nx := s17_x_5) (decHints s17_P 28 [0x9302b3b0201b010a,0xb1318b15b217b6b0,0x2329]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 7 := lowSearch s17_B s17_l_6 (by decide +kernel)

def s18_T : Nat := 9852337469565601978
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,128,2048,32768]
def s18_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 3241515293398019324
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s10_B s10_L (by decide +kernel)
def s19_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192]
def s19_QM : List Nat := [1,2,256,512,4096,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[0]]
def s19_d_4:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [0x5e0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 9773523273477425058
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,4,[3,1,2],true) := mkSlice (w := 1) s20_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s20_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (18374966859414961920,4,[2,1,0],true) := mkSlice (w := 8) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,4,[3,1,2],true),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,4,[2,1,0],true),(3689348814741910323,3,[0,3,2],false),(1085102592571150095,3,[3,0,1],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_4
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(2,[]),(4,[]),(2,[(0,1,2)]),(0,[(0,0,2)]),(0,[(2,0,1)]),(1,[(3,0,2)]),(1,[(3,1,2)]),(0,[(1,0,1)]),(2,[(3,1,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,5,7,8,9,10,15],[0,2,3,4,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,32,128,256,512,1024,32768]
def s20_QM : List Nat := [1,4,8,16,64,2048,4096,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 12 12 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0,2,1,3,5,4,6,12,14,13,15,9,18,19,20,21],[22,7,8,11,16,17,23,24,25,36,10,26,27,28,29,30],[31,32,33,34,35,37,38,39,40,41,42,43,44,45,46]]
def s20_d_3:=[[w56,w32,w1,w2],[w71,w32,w255,w1],[w71,w0,w1,w138],[w32,w166,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 1 [4]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 4 = s20_d_3.length := rfl
def s20_d_4:=[[w212,w0,w4,w1,w2],[w77,w53,w0,w4,w2],[w77,w0,w4,w11,w2],[w77,w0,w4,w1,w137],[w77,w0,w4,w1,w350],[w56,w0,w4,w1,w2],[w52,w53,w0,w4,w2],[w52,w0,w4,w11,w2],[w53,w89,w0,w1,w2],[w53,w32,w0,w1,w2],[w53,w30,w0,w4,w2],[w53,w6,w0,w4,w1],[w53,w0,w19,w4,w2],[w89,w0,w11,w1,w2],[w118,w0,w4,w1,w2],[w51,w0,w4,w1,w2],[w100,w0,w4,w1],[w100,w0,w4,w1,w2],[w160,w0,w4,w1,w2],[w161,w32,w0,w1,w2],[w71,w32,w0,w1],[w71,w32,w0,w1,w2],[w71,w0,w4,w1],[w71,w0,w4,w1,w2],[w32,w0,w11,w1,w2],[w32,w0,w1,w138,w2],[w32,w0,w1,w356],[w166,w0,w4,w1,w2],[w168,w0,w4,w1,w2],[w0,w4,w1,w190,w2],[w0,w4,w1,w137],[w0,w4,w1,w137,w2],[w0,w4,w1,w138,w2],[w0,w4,w1,w340,w2],[w0,w4,w1,w345,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 4) (nx := s20_x_3) (decHints s20_P 61 [0x304a00b27663306,0x6b194141150b1101,0x7b6b1147b1e42018,0x2e41fb1847044021,0x6610a]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 35 = s20_d_4.length := rfl
def s20_d_5:=[[w77,w0,w4,w1,w2],[w52,w0,w4,w1,w2],[w53,w0,w4,w1,w2],[w89,w0,w1,w2],[w32,w0,w4,w1,w2],[w32,w0,w1,w2],[w30,w0,w4,w1,w2],[w6,w0,w4,w1,w2],[w0,w19,w4,w1,w2],[w0,w103,w4,w1,w2],[w0,w4,w11,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 35) (nx := s20_x_4) (decHints s20_P 227 [0xda0e39b700122105,0xdc001980e0500fc0,0x10e2121ec1310e21,0x331221cc0071b2b2,0x1bcb3bb95b3b4b35,0x5e05e20200e350b3,0x11d10e023b8b8bdb,0x220e08c9c1133115,0xc102021212121400,0x5e06c7c1bc415c1a,0x1221054b44eb04,0x1035b5051e04c335,0xbb3033e0572d5122,0x133110e212101c01,0xc01cb521222c3c1,0x2210e2513d121210,0x163850ab05dbeb21,0x51e35332b5212]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 11 = s20_d_5.length := rfl
def s20_d_6:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 11) (nx := s20_x_5) (decHints s20_P 26 [0x2b0701b0a20ab9b,0x335b2324b2923b03,8]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 3228004288354331852
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s21_B s16_B s16_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[2,3,6,7,10,11,13],[0,1,4,5,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [4,8,64,128,1024,2048,8192]
def s21_QM : List Nat := [1,2,16,32,256,512,4096,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x8e0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 3228225255831827908
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,3,7),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (18374966859414961920,7,[4,1,2,0],true) := mkSlice (w := 8) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (14757395258967641292,5,[3,2,4,0],true) := mkSlice (w := 2) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (6148914691236517205,4,[1,3,2,4],false) := mkSlice (w := 0) s22_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (3689348814741910323,4,[3,2,0,4],false) := mkSlice (w := 0) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (1085102592571150095,4,[1,4,3,0],false) := mkSlice (w := 0) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (9838263505978427528,4,[2,4,3],false) := mkSlice (w := 3) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_9 : SliceProp true s22_R s22_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s22_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_10 : SliceProp true s22_R s22_T (14699973487531969536,4,[2,4,0],true) := mkSlice (w := 10) s22_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_11 : SliceProp true s22_R s22_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_12 : SliceProp true s22_R s22_T (17361376567555522560,4,[0,1,3],false) := mkSlice (w := 20) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_13 : SliceProp true s22_R s22_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s22_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_14 : SliceProp true s22_R s22_T (5787213827046133840,3,[1,3,4],false) := mkSlice (w := 4) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_15 : SliceProp true s22_R s22_T (3674993371882992384,3,[4,0,2],true) := mkSlice (w := 8) s22_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_16 : SliceProp true s22_R s22_T (1080880403494997760,3,[0,4,1],true) := mkSlice (w := 8) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,7,[1,2,3,4],false),(18374966859414961920,7,[4,1,2,0],true),(14757395258967641292,5,[3,2,4,0],true),(17361641481138401520,5,[0,1,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(6148914691236517205,4,[1,3,2,4],false),(3689348814741910323,4,[3,2,0,4],false),(1085102592571150095,4,[1,4,3,0],false),(9838263505978427528,4,[2,4,3],false),(11574427654092267680,4,[1,3,4],false),(14699973487531969536,4,[2,4,0],true),(12297641735351828480,4,[1,2,3],false),(17361376567555522560,4,[0,1,3],false),(18374686483949813760,4,[0,1,2],false),(5787213827046133840,3,[1,3,4],false),(3674993371882992384,3,[4,0,2],true),(1080880403494997760,3,[0,4,1],true)]
set_option maxHeartbeats 0 in
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_16
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(2,[]),(4,[]),(6,[]),(8,[]),(9,[]),(12,[]),(0,[]),(7,[]),(1,[]),(10,[]),(5,[]),(13,[]),(11,[]),(15,[]),(0,[(0,0,1)]),(0,[(0,0,3)]),(14,[]),(0,[(0,1,3)]),(1,[(0,0,1)]),(1,[(0,1,2)]),(1,[(2,0,2)]),(12,[(2,0,1)]),(1,[(0,1,0),(2,3,4)]),(1,[(0,1,2),(2,3,4)]),(1,[(0,0,2)]),(1,[(0,1,2),(3,4,0)]),(1,[(3,2,0),(3,4,3)]),(1,[(2,1,2)]),(10,[(3,1,2)]),(0,[(0,0,1),(3,4,3)]),(16,[]),(0,[(0,0,3),(3,4,1)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[2,6,7,8,10,12,13,14,15,18,19,22,23,26,27,29],[0,1,3,4,5,9,11,16,17,20,21,24,25,28,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [4,64,128,256,1024,4096,8192,16384,32768,262144,524288,4194304,8388608,67108864,134217728,536870912]
def s22_QM : List Nat := [1,2,8,16,32,512,2048,65536,131072,1048576,2097152,16777216,33554432,268435456,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 33 33 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,6,4,3,5,12,9,10,14,8,7,11,13,15],[16,17,18,19,20,22,23,27,43,21,24,33,37,39,25,26],[34,35,36,38,40,41,42,44,28,30,29,31,32,45,46,47],[48,49,50,51]]
def s22_d_4:=[[w0,w4,w74,w1,w342]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 1 = s22_d_4.length := rfl
def s22_d_5:=[[w216,w0,w4,w74,w1,w5],[w149,w4,w181,w1,w2,w5],[w149,w4,w1,w2,w5],[w224,w4,w1,w2,w5],[w117,w120,w4,w1,w2,w5],[w225,w4,w1,w2,w5],[w51,w121,w4,w1,w2,w5],[w51,w4,w314,w1,w2,w5],[w226,w4,w1,w2,w5],[w227,w0,w4,w74,w1,w5],[w0,w306,w4,w74,w1,w5],[w0,w4,w74,w1,w344,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 1) (nx := s22_x_4) (decHints s22_P 22 [0xa6a2b2b56abfc0e4,0xc0766b6b0b6b0b3b,48]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 12 = s22_d_5.length := rfl
def s22_d_6:=[[w117,w130,w4,w1,w2,w5],[w117,w4,w1,w2,w5],[w51,w19,w4,w1,w2,w5],[w51,w4,w1,w2,w5],[w120,w0,w130,w4,w1,w2,w5],[w120,w0,w4,w1,w2,w5],[w121,w0,w19,w4,w1,w2,w5],[w121,w0,w4,w1,w2,w5],[w266,w4,w1,w2,w5],[w288,w4,w1,w2,w5],[w0,w307,w4,w1,w2,w5],[w0,w308,w4,w1,w2,w5],[w0,w309,w4,w1,w2,w5],[w0,w311,w4,w1,w2,w5],[w0,w312,w4,w1,w2,w5],[w0,w4,w181,w1,w2,w5],[w0,w4,w74,w1,w5],[w0,w4,w1,w190,w5],[w0,w4,w1,w348,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 12) (nx := s22_x_5) (decHints s22_P 457 [0xa51c56b0e55b4454,0x445aa553b55a45a5,0xbb2ba2b6b2b6b2b5,0x54545455b5b2b0e4,0xb3bab6baabb45454,0x54abb3b3bbbbb6b3,0x5ab5a5a540e54b44,0x6445445a0b55652c,0xc2bab2bfb2ba2b0b,0xb0b4545454545459,0xafb60b60bfb60b6f,0x2b440b551c1d0aab,0x10d0b80b552002,0xb552cec20e30b551,0x84c100101102b442,0x634c33553ec554c8,0x31ecb1e05e61e01e,0xb3b2b1e3cb35e01e,0x1e272b72b36633b2,0x3636731e21e73663,0x30b5ac52b45457e2,0x6564535a58530e5,0x3a35003115a5854e,0x1101100e48c0b2e4,0xe30b11300590b80b,0x758530052252b450,0x4545372257351001,0x2175853e05657c56,0xc2e4270722570012,0x30051101010e46c5,0x605e63933119889,0x1e0bc0cccdb1e61e,0x65031e01e31e01e3,0x5951e05e61e06056,0x359951e35e035359,0x959535351e21e71e,0x5e21e31e2]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 19 = s22_d_6.length := rfl
def s22_d_7:=[[w203,w0,w4,w1,w2,w5],[w67,w0,w4,w1,w2,w5],[w52,w0,w4,w1,w2,w5],[w70,w0,w4,w1,w2,w5],[w119,w0,w4,w1,w2,w5],[w231,w0,w4,w1,w2,w5],[w0,w19,w4,w1,w2,w5],[w0,w130,w4,w1,w2,w5],[w0,w4,w31,w1,w2,w5],[w0,w4,w1,w139,w2,w5],[w0,w4,w1,w2,w5,w8],[w0,w4,w1,w2,w5,w76]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 19) (nx := s22_x_6) (decHints s22_P 667 [0xe25b223b0e240e2,0x8d71e2881e232020,0x24947434351150e1,0x1e1221515151542e,0xe21b45e272e21e32,0x223d21210e2bc3b1,0xb63b0e070e280e23,0x31e26767600663,0x223030731e21e73,0xb0060e040e02e21e,0xe07ddc1e0884e04,0x461e060511530e02,0x51515012e0464646,0x41e01e35e0dc0151,0xc0e010e0ac61e01b,0x3006deb1e0884e0c,0xe06222e61e0601e6,0x327e03223eb77eb1,0xe040e140e13322eb,0xe190e180e14b110,0x16e40041e15d0e12,0x300b00b5e1010e01,0x140e140e19339030,0x90e180e12d10103e,0x5e14226e41e15b11,0x2293223393924e19,0x6c4b4b1b4b444b59,0x44b004b65115457c,0xe10e04344b4944b,0x523db59ba85899b5,0x1515110e0109c2c2,0x39b00b09b0b1515,0x1b5b445b59339b03,0x5b5115455c0c5b5b,0x2442423b4945b434,0x8b58c1c0503db50e,0x1515150e18ba8589,0x3938b110e20e1757,0xb67b98b228b73223,0x7b64633467b367,0x13db362236767b63,0x233c773c300310e3,0xe03380e33c30e232,0x3223000e20e03030,0x106e42e042e01e1,0x80e099e05e1013e,0x41e11e30020e030e,0x127e142e1411e25e,0xe101311e21e34e,0x1e612182e1911e2,0xe042e0601e21e61e,0x7012e04d01e21e71,0xe0701e2724e023e0,0x2082]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
def s22_x_7 := toC16 s22_d_7
theorem s22_n_7 : 12 = s22_d_7.length := rfl
def s22_d_8:=[[w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_8 : LevelN true s22_T 8 s22_d_8 := levelStep_fast (nl := 12) (nx := s22_x_7) (decHints s22_P 20 [0xc1e81c6cbc2cde1b,0x5cccac1e88c0cdb9,0x1e87c]) s22_cfg s22_l_7 s22_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 9 := lowSearch s22_B s22_l_8 (by decide +kernel)

def s23_T : Nat := 3082760984134691528
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,3,2],false) := mkSlice (w := 1) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s23_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[1,3,2],false),(17361641481138401520,4,[0,1,3],false),(14757395258967641292,3,[0,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(0,[(0,0,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,64,128,512,2048,8192]
def s23_QM : List Nat := [1,2,4,16,32,256,1024,4096,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,4,3,5,6]]
def s23_d_3:=[[w47,w0,w19,w2],[w51,w19,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := rfl
def s23_d_4:=[[w47,w0,w4,w1,w2],[w0,w19,w4,w2],[w0,w103,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 9 [0x321124543]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 3 = s23_d_4.length := rfl
def s23_d_5:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 3) (nx := s23_x_4) (decHints s23_P 12 [0x1e123261e1519e0]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 3080682872797972672
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,7,[1,3,4,2],false) := mkSlice (w := 1) s24_B s17_B s17_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,7,[1,3,4,2],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[6,7,11,14,15,22,23,25,27,29],[0,1,2,3,4,5,8,9,10,12,13,16,17,18,19,20,21,24,26,28,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [64,128,2048,16384,32768,4194304,8388608,33554432,134217728,536870912]
def s24_QM : List Nat := [1,2,4,8,16,32,256,512,1024,4096,8192,65536,131072,262144,524288,1048576,2097152,16777216,67108864,268435456,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_7:=[[w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x1cfe0]) s24_cfg (LevelN_nil true s24_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 9870352142957185274
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
def s25_Z : List SliceD := []
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := fun _ h => by cases h
def s25_C : List (Nat × List (Nat × Nat × Nat)) := []
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s25_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := []
def s25_d_3:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 12465028069888666876
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s26_B s0_B s0_L (by decide +kernel)
def s26_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def s26_QM : List Nat := [1,2,256,512,4096,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_3:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 1 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 9766046594406807458
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (71777214294589695,7,[0,1,2,4],false) := mkSlice (w := 0) s27_B s20_B s20_L (by decide +kernel)
def s27_Z : List SliceD := [(71777214294589695,7,[0,1,2,4],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,5,7,8,9,10,12,13,14,15,16,17,18,23,24,25,26,31],[0,2,3,4,6,11,19,20,21,22,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,32,128,256,512,1024,4096,8192,16384,32768,65536,131072,262144,8388608,16777216,33554432,67108864,2147483648]
def s27_QM : List Nat := [1,4,8,16,64,2048,524288,1048576,2097152,4194304,134217728,268435456,536870912,1073741824]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_7:=[[w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_7 : LevelN true s27_T 7 s27_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x1cfe0]) s27_cfg (LevelN_nil true s27_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T : Nat := 9836067953055939504
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (1085102592571150095,4,[3,0,1,4],false) := mkSlice (w := 0) s28_B s2_B s2_L (by decide +kernel)
def s28_Z : List SliceD := [(1085102592571150095,4,[3,0,1,4],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,5,7,8,9,11,12,13,15,23,27,31],[0,1,2,3,6,10,14,16,17,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,32,128,256,512,2048,4096,8192,32768,8388608,134217728,2147483648]
def s28_QM : List Nat := [1,2,4,8,64,1024,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4:=[[w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 255020220199601034
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,3,[3,2,1],true) := mkSlice (w := 1) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (1085102592571150095,3,[0,3,1],false) := mkSlice (w := 0) s29_B s0_B s0_L (by decide +kernel)
def s29_Z : List SliceD := [(12297829382473034410,3,[3,2,1],true),(1085102592571150095,3,[0,3,1],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,128,256,512]
def s29_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[0,1,2,3]]
def s29_d_3:=[[w16,w4,w1,w2],[w0,w4,w139,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
theorem s29_n_3 : 2 = s29_d_3.length := rfl
def s29_d_4:=[[w0,w4,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 2) (nx := s29_x_3) (decHints s29_P 4 [0x1320]) s29_cfg s29_l_3 s29_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T : Nat := 255169753781013386
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,11,27)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(18446462603027742720,5,[0,1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,7,8,9,11,15,17,19,23,24,25],[0,2,4,5,6,10,12,13,14,16,18,20,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,128,256,512,2048,32768,131072,524288,8388608,16777216,33554432]
def s30_QM : List Nat := [1,4,16,32,64,1024,4096,8192,16384,65536,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_5:=[[w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [0x5e0]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 9838263720726792378
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (17361641481138401520,4,[3,4,1,0],true) := mkSlice (w := 4) s31_B s1_B s1_L (by decide +kernel)
def s31_Z : List SliceD := [(17361641481138401520,4,[3,4,1,0],true)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4,5,7,11,15,19,23,27,31],[0,2,6,8,9,10,12,13,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,16,32,128,2048,32768,524288,8388608,134217728,2147483648]
def s31_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4:=[[w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 773476399909171376
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s32_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (6148914691236517205,5,[2,3,1,4],false) := mkSlice (w := 0) s32_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (2459565876494606882,4,[2,4,3],false) := mkSlice (w := 1) s32_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (17361641481138401520,4,[4,3,1,0],true) := mkSlice (w := 4) s32_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (18446462603027742720,4,[3,2,1,0],true) := mkSlice (w := 16) s32_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (9838263505978427528,4,[2,4,3],false) := mkSlice (w := 3) s32_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (14699973487531969536,4,[0,2,4],false) := mkSlice (w := 10) s32_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (1229782938247303441,3,[2,4,3],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (5787213827046133840,3,[4,1,3],true) := mkSlice (w := 4) s32_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s32_B s0_B s0_L (by decide +kernel)
def s32_Z : List SliceD := [(14757395258967641292,6,[0,2,3,4],false),(6148914691236517205,5,[2,3,1,4],false),(2459565876494606882,4,[2,4,3],false),(17361641481138401520,4,[4,3,1,0],true),(3674993371882992384,4,[0,2,4],false),(18446462603027742720,4,[3,2,1,0],true),(9838263505978427528,4,[2,4,3],false),(14699973487531969536,4,[0,2,4],false),(1229782938247303441,3,[2,4,3],false),(5787213827046133840,3,[4,1,3],true),(13889313184910721216,3,[0,3,4],false)]
set_option maxHeartbeats 0 in
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_10
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(3,[]),(0,[]),(2,[]),(1,[]),(5,[]),(9,[]),(7,[]),(10,[]),(0,[(0,1,3)]),(1,[(2,0,3)]),(2,[(0,1,2)]),(8,[]),(0,[(2,1,3)]),(6,[]),(0,[(0,1,2)]),(2,[(0,0,2)]),(6,[(0,0,2)]),(7,[(2,0,1)]),(0,[(0,1,2),(2,0,4)]),(0,[(2,1,3),(0,1,2)])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[4,5,7,12,13,14,15,16,17,19,20,21,23,25,27],[0,1,2,3,6,8,9,10,11,18,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [16,32,128,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,33554432,134217728]
def s32_QM : List Nat := [1,2,4,8,64,256,512,1024,2048,262144,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 21 21 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0,1,3,4,2,5,6,7,8,22,23,28,21,24,25,27],[9,10,11,26,29,30,36,12,13,33,35,37,38,42,14,15],[16,17,18,19,20,31,32,34,39,40,41,43,44,45,46]]
def s32_d_4:=[[w67,w116,w0,w4,w2],[w47,w70,w0,w1,w35],[w47,w0,w1,w35,w76],[w47,w0,w1,w194,w5],[w47,w0,w1,w106,w5],[w208,w0,w1,w106,w5],[w95,w70,w0,w4,w2],[w0,w4,w11,w35,w76],[w0,w1,w35,w360,w5],[w0,w1,w2,w353,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [123]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
theorem s32_n_4 : 10 = s32_d_4.length := rfl
def s32_d_5:=[[w67,w47,w0,w1,w2,w5],[w67,w53,w0,w4,w2,w5],[w67,w122,w0,w1,w2,w5],[w67,w0,w4,w11,w2,w5],[w143,w70,w0,w4,w1,w2],[w47,w70,w0,w1,w2,w5],[w47,w0,w31,w1,w2,w5],[w47,w0,w1,w35,w5],[w47,w0,w1,w2,w5,w76],[w95,w0,w4,w1,w2,w5],[w56,w4,w11,w1,w2,w5],[w69,w0,w4,w1,w2,w5],[w70,w0,w4,w1,w35,w2],[w116,w0,w4,w1,w2,w5],[w122,w0,w31,w1,w2,w5],[w0,w4,w133,w1,w2,w5],[w0,w4,w11,w1,w35,w5],[w0,w4,w11,w2,w5,w76],[w0,w4,w74,w1,w2,w5],[w0,w4,w328,w1,w2,w5],[w0,w4,w1,w331,w2,w5],[w0,w4,w1,w35,w2,w76],[w0,w4,w1,w194,w2,w5],[w0,w4,w1,w106,w2,w5],[w0,w4,w1,w106,w5],[w4,w11,w1,w339,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 10) (nx := s32_x_4) (decHints s32_P 77 [0xb91b9c6b06b322b0,0xa2cbab0e09a9b007,0x48ccb7c24b003b,0x707b0432321b04b9,0xa008043200b860b1,0xb8663b8042b0400b,0x36c23c8]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
def s32_x_5 := toC16 s32_d_5
theorem s32_n_5 : 26 = s32_d_5.length := rfl
def s32_d_6:=[[w67,w0,w4,w1,w2,w5],[w143,w0,w4,w1,w2,w5],[w47,w0,w1,w2,w5],[w53,w0,w4,w1,w2,w5],[w70,w0,w4,w1,w2,w5],[w122,w0,w1,w2,w5],[w0,w4,w11,w1,w2,w5],[w0,w4,w31,w1,w2,w5],[w0,w4,w1,w35,w2,w5],[w0,w4,w1,w2,w5,w76]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := levelStep_fast (nl := 26) (nx := s32_x_5) (decHints s32_P 270 [0xd0055b504403223,0x92b1bdb6b6badb11,0x40503350e2535115,0xe070e05ec1151e0,0xe01e2be022e053b5,0x8b1b9b4b1e01e21,0x3e0401031211e00b,0x10e010e06fc15101,0xdc000e1014031219,0x3beb50e18b8665b1,0x323e0231e2be0400,0x71e06a6fb1e01e2,0x7005c023ac323d23,0xc55bb011e04c3e04,0xfb5b00c2b1c10e0c,0xbb554b5b40402323,0x2323071550e1bc00,0xb1bb0b5e047007b0,0x6052e05eb2c00c1a,0x109b82121131310e,0x2c1e15111c414010,0x15010102d11d5]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
def s32_x_6 := toC16 s32_d_6
theorem s32_n_6 : 10 = s32_d_6.length := rfl
def s32_d_7:=[[w0,w4,w1,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := levelStep_fast (nl := 10) (nx := s32_x_6) (decHints s32_P 43 [0x3200323238b00e40,0x400a04004040232,0xb3b1bab0b2b004b4,0x909]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 8 := lowSearch s32_B s32_l_7 (by decide +kernel)

def stop_T : Nat := 6555563420307991090
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,3,11),(4,1,17),(5,13,45)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,9,[4,0,5,2,3],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,8,[4,0,3,5,2],false) := mkSlice (w := 2) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,8,[3,0,5,1,4],true) := mkSlice (w := 4) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446744069414584320,8,[4,1,0,3,2],false) := mkSlice (w := 32) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (12297829382473034410,7,[2,5,3,1,4],true) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (3472328296227680304,7,[3,0,5,4],true) := mkSlice (w := 4) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (3689292520605548544,7,[0,5,2,3],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (14757170082422194176,7,[0,5,2,3],false) := mkSlice (w := 18) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (281470681808895,6,[0,3,1,2,5],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (14757395255531667456,6,[4,0,3,2],false) := mkSlice (w := 34) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (11574427654092267680,6,[5,3,1,4],true) := mkSlice (w := 5) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (6148914691236517205,5,[2,5,4,3,1],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (71777214294589695,5,[5,4,2,0,1],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3674993371882992384,5,[4,0,2,5],false) := mkSlice (w := 8) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (4294967295,5,[0,3,2,1,4],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (2459565876494606882,5,[2,3,5,4],true) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (9838263505978427528,5,[4,3,5,2],false) := mkSlice (w := 3) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (14699973487531969536,5,[4,0,2,5],false) := mkSlice (w := 10) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (281470681743360,5,[0,3,1,2],false) := mkSlice (w := 32) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (1229782938247303441,4,[2,5,4,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (723401728380766730,4,[1,4,5,3],true) := mkSlice (w := 1) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (5787213827046133840,4,[1,3,4,5],true) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (23925738098196565,4,[2,5,4,1],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (4222189076152335,4,[0,5,4,1],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (187647121205930,4,[2,5,1,3],true) := mkSlice (w := 1) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (56294136361779,4,[0,2,5,3],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (264913582878960,4,[5,1,3,0],true) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (12297829379609722880,4,[2,3,1,4],true) := mkSlice (w := 33) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (858993459,4,[0,3,2,4],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (4042322160,4,[1,4,3,0],true) := mkSlice (w := 4) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (17361641477096079360,4,[3,0,1,4],true) := mkSlice (w := 36) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (65535,4,[0,3,2,1],false) := mkSlice (w := 0) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (3458817291183992832,4,[4,0,5],false) := mkSlice (w := 12) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (2459528347070365696,4,[3,5,2],false) := mkSlice (w := 17) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (3472275313511104512,4,[5,3,0],false) := mkSlice (w := 20) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35 : SliceProp true stop_R stop_T (3674937296789962752,4,[0,2,5],false) := mkSlice (w := 24) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36 : SliceProp true stop_R stop_T (3674993371027341312,4,[4,0,2],false) := mkSlice (w := 40) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37 : SliceProp true stop_R stop_T (3689292519746568192,4,[0,2,3],false) := mkSlice (w := 48) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38 : SliceProp true stop_R stop_T (2314885530818453536,4,[3,5,4],true) := mkSlice (w := 5) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39 : SliceProp true stop_R stop_T (9259542123273814144,4,[4,3,5],false) := mkSlice (w := 7) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40 : SliceProp true stop_R stop_T (13835269164735971328,4,[4,0,5],false) := mkSlice (w := 14) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41 : SliceProp true stop_R stop_T (9838113388281462784,4,[3,5,2],false) := mkSlice (w := 19) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42 : SliceProp true stop_R stop_T (13889101254044418048,4,[5,3,0],false) := mkSlice (w := 22) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43 : SliceProp true stop_R stop_T (14699749187159851008,4,[0,2,5],false) := mkSlice (w := 26) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44 : SliceProp true stop_R stop_T (14699973484109365248,4,[4,0,2],false) := mkSlice (w := 42) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45 : SliceProp true stop_R stop_T (14757170078986272768,4,[0,2,3],false) := mkSlice (w := 50) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46 : SliceProp true stop_R stop_T (2814792717434890,3,[1,4,5],true) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47 : SliceProp true stop_R stop_T (22518341739479120,3,[1,4,5],true) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48 : SliceProp true stop_R stop_T (1157442765409226768,3,[3,4,5],true) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49 : SliceProp true stop_R stop_T (176609055252640,3,[5,1,3],true) := mkSlice (w := 5) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50 : SliceProp true stop_R stop_T (9838263503687778304,3,[4,3,2],false) := mkSlice (w := 35) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51 : SliceProp true stop_R stop_T (808464432,3,[4,3,0],true) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52 : SliceProp true stop_R stop_T (187647121162240,3,[2,1,3],true) := mkSlice (w := 33) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53 : SliceProp true stop_R stop_T (56294136348672,3,[0,2,3],false) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54 : SliceProp true stop_R stop_T (61680,3,[1,3,0],true) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(3689348814741910323,9,[4,0,5,2,3],false),(14757395258967641292,8,[4,0,3,5,2],false),(17361641481138401520,8,[3,0,5,1,4],true),(18446744069414584320,8,[4,1,0,3,2],false),(12297829382473034410,7,[2,5,3,1,4],true),(3472328296227680304,7,[3,0,5,4],true),(3689292520605548544,7,[0,5,2,3],false),(14757170082422194176,7,[0,5,2,3],false),(281470681808895,6,[0,3,1,2,5],false),(14757395255531667456,6,[4,0,3,2],false),(11574427654092267680,6,[5,3,1,4],true),(6148914691236517205,5,[2,5,4,3,1],false),(71777214294589695,5,[5,4,2,0,1],false),(3674993371882992384,5,[4,0,2,5],false),(4294967295,5,[0,3,2,1,4],false),(2459565876494606882,5,[2,3,5,4],true),(9838263505978427528,5,[4,3,5,2],false),(14699973487531969536,5,[4,0,2,5],false),(281470681743360,5,[0,3,1,2],false),(1229782938247303441,4,[2,5,4,3],false),(723401728380766730,4,[1,4,5,3],true),(5787213827046133840,4,[1,3,4,5],true),(23925738098196565,4,[2,5,4,1],false),(4222189076152335,4,[0,5,4,1],false),(187647121205930,4,[2,5,1,3],true),(56294136361779,4,[0,2,5,3],false),(264913582878960,4,[5,1,3,0],true),(12297829379609722880,4,[2,3,1,4],true),(858993459,4,[0,3,2,4],false),(4042322160,4,[1,4,3,0],true),(17361641477096079360,4,[3,0,1,4],true),(65535,4,[0,3,2,1],false),(3458817291183992832,4,[4,0,5],false),(2459528347070365696,4,[3,5,2],false),(3472275313511104512,4,[5,3,0],false),(3674937296789962752,4,[0,2,5],false),(3674993371027341312,4,[4,0,2],false),(3689292519746568192,4,[0,2,3],false),(2314885530818453536,4,[3,5,4],true),(9259542123273814144,4,[4,3,5],false),(13835269164735971328,4,[4,0,5],false),(9838113388281462784,4,[3,5,2],false),(13889101254044418048,4,[5,3,0],false),(14699749187159851008,4,[0,2,5],false),(14699973484109365248,4,[4,0,2],false),(14757170078986272768,4,[0,2,3],false),(2814792717434890,3,[1,4,5],true),(22518341739479120,3,[1,4,5],true),(1157442765409226768,3,[3,4,5],true),(176609055252640,3,[5,1,3],true),(9838263503687778304,3,[4,3,2],false),(808464432,3,[4,3,0],true),(187647121162240,3,[2,1,3],true),(56294136348672,3,[0,2,3],false),(61680,3,[1,3,0],true)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_35
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_36
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_37
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_38
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_39
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_40
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_41
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_42
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_43
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_44
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_45
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_46
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_47
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_48
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_49
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_50
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_51
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_52
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_53
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_54
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(13,[]),(8,[]),(10,[]),(12,[]),(18,[]),(11,[]),(6,[]),(9,[]),(32,[]),(23,[]),(22,[]),(16,[]),(14,[]),(5,[]),(36,[]),(3,[]),(35,[]),(33,[]),(19,[]),(21,[]),(1,[]),(17,[]),(31,[]),(0,[]),(24,[]),(20,[]),(28,[]),(39,[]),(25,[]),(44,[]),(29,[]),(7,[]),(37,[]),(26,[]),(34,[]),(41,[]),(40,[]),(6,[(0,0,3)]),(27,[]),(49,[]),(30,[]),(7,[(0,0,3)]),(46,[]),(47,[]),(52,[]),(38,[]),(3,[(0,2,3)]),(50,[]),(0,[(0,1,4)]),(5,[(0,0,1)]),(43,[]),(6,[(0,0,1)]),(9,[(0,1,2)]),(6,[(0,0,3),(3,4,1)]),(48,[]),(54,[]),(4,[(3,2,4)]),(45,[]),(0,[(0,1,2)]),(4,[(2,1,2)]),(5,[(0,1,0),(3,4,3)]),(6,[(0,0,3),(0,4,1)]),(7,[(0,0,3),(3,4,1)]),(2,[(0,2,4)]),(5,[(0,2,3)]),(6,[(0,1,2)]),(51,[]),(6,[(0,1,3)]),(8,[(1,1,2)]),(40,[(0,0,2)]),(6,[(0,2,3)]),(40,[(2,0,1)]),(42,[]),(5,[(0,1,2)]),(0,[(0,1,4),(3,5,0)]),(2,[(0,0,2)]),(32,[(2,0,1)]),(6,[(0,0,3),(0,4,2)]),(7,[(0,0,3),(0,4,1)]),(3,[(3,2,3)]),(6,[(0,2,3),(0,0,3)]),(3,[(0,2,4)]),(3,[(0,3,4)]),(6,[(0,2,1),(3,4,3)]),(3,[(3,2,4)]),(7,[(0,1,2)]),(44,[(2,0,1)]),(6,[(0,0,3),(3,4,2)]),(5,[(0,0,2)]),(7,[(0,0,1)]),(10,[(3,1,3)]),(33,[(0,0,2)]),(35,[(0,1,2)]),(36,[(2,0,1)]),(3,[(2,3,4)]),(6,[(0,0,2)]),(7,[(0,1,3)]),(7,[(0,2,3)]),(9,[(2,1,3)]),(33,[(0,1,2)]),(37,[(0,0,2)]),(37,[(0,1,2)]),(39,[(2,0,1)]),(0,[(2,1,4)]),(2,[(2,0,2)]),(3,[(2,2,4)]),(5,[(0,1,2),(3,4,3)]),(5,[(0,1,3)]),(6,[(2,0,3)]),(7,[(2,0,3)]),(0,[(0,1,4),(3,5,2)]),(2,[(0,2,4),(0,0,1)]),(3,[(0,2,3),(1,5,0)]),(7,[(0,2,1),(3,4,3)]),(53,[]),(5,[(2,0,2)]),(9,[(0,1,3)]),(24,[(2,2,3)]),(2,[(2,0,2),(0,2,4)]),(7,[(0,2,3),(0,4,1)]),(9,[(0,1,2),(3,4,0)]),(0,[(3,1,4)]),(2,[(0,0,4)]),(5,[(2,1,2)]),(7,[(0,0,2)]),(18,[(1,1,2)]),(34,[(0,1,2)]),(39,[(0,0,2)]),(40,[(2,1,2)]),(52,[(2,1,2)]),(0,[(0,1,2),(3,5,4)]),(2,[(0,1,0),(3,5,2)]),(3,[(0,2,3),(3,5,0)]),(5,[(3,2,0),(3,4,3)]),(0,[(3,1,2),(3,5,4),(3,6,0)]),(5,[(3,2,3)]),(35,[(3,0,2)]),(37,[(2,1,2)]),(45,[(0,0,2)]),(0,[(0,1,4),(0,5,2)]),(2,[(0,1,0),(1,5,4)]),(3,[(0,2,3),(3,5,4)]),(6,[(0,1,2),(0,0,1)]),(7,[(0,0,3),(0,4,2)]),(7,[(0,1,2),(0,0,1)]),(7,[(0,1,2),(0,0,3)]),(7,[(2,0,3),(0,1,2)]),(5,[(0,1,0),(3,4,3),(3,5,0)]),(0,[(0,2,4)]),(3,[(3,0,1)]),(5,[(2,0,1)]),(10,[(2,0,1)]),(15,[(3,1,2)]),(23,[(0,1,2)]),(40,[(0,1,2)]),(46,[(0,1,2)]),(0,[(3,1,2),(3,5,4)]),(3,[(0,2,4),(0,5,3)]),(3,[(0,3,4),(0,2,3)]),(3,[(0,3,4),(3,2,4)]),(3,[(0,4,3),(2,2,5)]),(5,[(0,1,0),(3,4,2)]),(6,[(0,0,1),(3,4,2)]),(6,[(0,0,2),(0,4,1)]),(6,[(0,2,1),(2,0,4)]),(7,[(0,0,2),(0,4,1)]),(0,[(0,1,4),(0,5,2),(3,6,0)]),(6,[(0,0,3),(0,2,1),(2,0,5)]),(0,[(1,1,4)]),(0,[(2,2,4)]),(0,[(3,1,2)]),(25,[(3,0,1)]),(32,[(3,0,2)]),(33,[(0,0,1)]),(37,[(2,0,2)]),(38,[(3,0,1)]),(38,[(3,0,2)]),(41,[(0,1,2)]),(42,[(0,1,2)]),(0,[(0,1,2),(3,5,0)]),(0,[(0,2,4),(3,1,4)]),(0,[(2,1,4),(3,5,3)]),(0,[(2,2,4),(3,1,4)]),(0,[(3,1,4),(3,5,2)]),(0,[(3,4,2),(3,5,1)]),(3,[(2,3,4),(3,2,4)]),(3,[(3,2,4),(3,5,3)]),(5,[(0,1,2),(3,4,0)]),(5,[(2,1,2),(3,4,0)]),(6,[(0,0,1),(3,4,3)]),(6,[(0,1,3),(0,0,1)]),(6,[(0,2,3),(0,4,1)]),(7,[(0,0,1),(3,4,2)]),(7,[(0,0,1),(3,4,3)]),(7,[(0,1,3),(0,0,3)]),(7,[(0,2,1),(2,0,4)]),(37,[(2,0,2),(3,3,1)]),(0,[(0,1,4),(3,5,0),(3,5,2)]),(3,[(3,2,4),(0,4,3),(2,2,6)]),(7,[(0,0,3),(0,2,1),(2,0,5)]),(0,[(3,2,4)]),(6,[(3,0,1)]),(35,[(0,0,2)]),(40,[(2,0,2)]),(42,[(3,1,2)]),(0,[(1,1,4),(0,5,2)]),(0,[(3,4,2),(3,5,0)]),(3,[(0,2,4),(3,5,3)]),(3,[(2,2,4),(0,2,3)]),(3,[(2,2,4),(3,5,3)]),(3,[(3,2,3),(3,5,4)]),(3,[(3,4,3),(3,5,2)]),(5,[(0,1,0),(1,4,2)]),(6,[(0,2,3),(2,0,4)]),(6,[(0,2,3),(3,4,1)]),(7,[(0,2,3),(3,4,1)]),(37,[(2,1,2),(3,3,0)]),(3,[(0,2,3),(3,5,4),(2,2,4)]),(5,[(2,1,2),(3,4,0),(0,3,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,4,5,13,15,27,33,36,43,51,53,54,55,59,60,62],[0,7,12,19,20,21,30,35,38,44,47,50,58,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,16,32,8192,32768,134217728,8589934592,68719476736,8796093022208,2251799813685248,9007199254740992,18014398509481984,36028797018963968,576460752303423488,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,128,4096,524288,1048576,2097152,1073741824,34359738368,274877906944,17592186044416,140737488355328,1125899906842624,288230376151711744,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 219 219 16383 16 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,1073807364]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,17592186044415]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,8,4,1,3,14,9,7,16,6,5,10,11,17,22],[12,27,29,13,18,32,37,19,35,39,28,41,30,36,21,44],[26,25,24,42,43,34,51,49,31,60,46,33,15,53,38,40],[52,69,61,77,55,47,62,50,54,65,70,45,59,63,64,67],[71,83,56,57,20,68,73,74,78,223,75,222,80,235,66,79],[86,221,224,225,228,234,236,243,81,87,92,82,84,85,91,95],[220,229,239,249,261,272,88,89,219,226,230,232,238,240,245,252],[254,256,262,263,266,94,96,109,227,231,233,237,242,247,251,264],[270,97,98,100,101,106,108,120,246,253,255,265,269,271,303,350],[453,103,105,119,143,241,244,250,257,260,267,268,274,279,291,292],[307,309,349,358,360,362,416,417,438,99,111,113,116,118,145,248],[258,273,280,287,293,295,298,302,304,305,306,326,339,340,342,347],[353,354,356,359,378,381,401,422,425,428,429,430,444,445,447,451],[452,456,508,48,72,110,115,133,259,275,277,278,281,285,288,294],[296,297,300,316,317,318,319,321,327,345,351,357,361,363,365,367],[368,369,372,377,379,380,382,383,397,398,399,408,414,415,418,421],[431,436,437,449,450,104,122,123,126,127,128]]
def stop_d_4:=[[w15,w36,w0,w11,w7],[w15,w0,w1,w86,w7],[w22,w20,w2,w7,w8],[w22,w29,w1,w2,w7],[w62,w14,w2,w7,w8],[w63,w36,w0,w2,w7],[w167,w0,w1,w2,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 7 = stop_d_4.length := rfl
def stop_d_5:=[[w206,w12,w6,w82,w1,w3],[w16,w12,w6,w82,w1,w3],[w16,w12,w82,w0,w1,w3],[w15,w22,w0,w1,w2,w7],[w15,w14,w0,w11,w7,w3],[w15,w14,w0,w9,w2,w7],[w15,w36,w0,w11,w5,w3],[w15,w36,w0,w1,w2,w7],[w15,w92,w0,w1,w5,w3],[w15,w44,w0,w1,w2,w7],[w15,w93,w0,w1,w5,w3],[w15,w13,w0,w11,w1,w7],[w15,w0,w73,w1,w2,w7],[w15,w0,w1,w86,w5,w3],[w27,w43,w12,w0,w1,w3],[w97,w0,w1,w2,w7,w8],[w22,w14,w9,w2,w7,w8],[w22,w20,w4,w2,w7,w5],[w22,w20,w2,w5,w8,w3],[w22,w29,w1,w2,w5,w3],[w22,w6,w1,w2,w7,w8],[w62,w14,w4,w2,w7,w5],[w62,w14,w2,w5,w8,w3],[w62,w0,w1,w2,w7,w8],[w25,w14,w0,w2,w7,w8],[w25,w0,w1,w85,w2,w7],[w63,w14,w0,w2,w7,w3],[w63,w36,w0,w2,w5,w3],[w63,w13,w0,w1,w2,w7],[w147,w14,w0,w2,w5,w3],[w14,w0,w37,w2,w7,w8],[w14,w0,w85,w2,w5,w3],[w36,w0,w11,w2,w7,w8],[w20,w29,w0,w11,w5,w3],[w20,w101,w0,w2,w5,w3],[w20,w0,w9,w2,w7,w8],[w58,w0,w38,w300,w1,w3],[w43,w12,w23,w0,w1,w3],[w43,w41,w0,w1,w3],[w60,w46,w276,w0,w1,w3],[w12,w6,w277,w0,w1,w3],[w41,w6,w275,w0,w1,w3],[w29,w26,w0,w1,w2,w7],[w29,w13,w0,w1,w2,w7],[w29,w0,w11,w1,w7,w3],[w29,w0,w9,w1,w2,w7],[w29,w0,w1,w2,w87,w3],[w92,w0,w1,w2,w7,w8],[w34,w263,w0,w1,w2,w3],[w34,w264,w6,w0,w1,w3],[w102,w0,w1,w2,w7,w8],[w93,w0,w1,w2,w7,w8],[w167,w0,w1,w2,w5,w3],[w26,w0,w1,w2,w87,w8],[w0,w9,w1,w85,w2,w7],[w0,w1,w86,w2,w7,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 7) (nx := stop_x_4) (decHints stop_P 61 [0xf89390df9390df3b,0x2fa81fd2fd2f6852,0xfcf61f61ffb352fd,0xfecf01f4b61f01f,0xb7bba0dfe0f6e0fe,0xe0f671f71ffbf1f7,0x261f3d2f71fba0df,0xb7b01f2c97b81e3b,0x2f7b84f381ffb997,5]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 56 = stop_d_5.length := rfl
def stop_d_6:=[[w68,w28,w4,w1,w5,w3],[w68,w0,w4,w21,w5,w3],[w16,w43,w6,w1,w5,w3],[w16,w12,w6,w1,w10,w3],[w16,w12,w0,w1,w10,w3],[w88,w50,w4,w1,w5,w3],[w17,w25,w0,w4,w9,w7,w5],[w17,w57,w0,w4,w9,w2,w7],[w17,w49,w0,w4,w9,w2,w5],[w17,w12,w6,w0,w65,w1,w3],[w17,w12,w6,w0,w1,w8,w3],[w17,w29,w6,w0,w1,w5,w3],[w17,w29,w0,w1,w5,w3],[w17,w6,w0,w4,w9,w7,w5],[w15,w22,w0,w1,w2,w5,w3],[w15,w14,w0,w11,w5,w3],[w15,w14,w0,w9,w2,w5,w3],[w15,w14,w0,w1,w2,w7,w3],[w15,w36,w0,w1,w2,w5,w3],[w15,w42,w0,w1,w7,w3],[w15,w48,w0,w1,w5,w3],[w15,w12,w6,w0,w1,w2,w3],[w15,w12,w170,w0,w1,w2,w3],[w15,w12,w0,w1,w2,w3],[w15,w44,w0,w1,w2,w5,w3],[w15,w30,w0,w1,w2,w7,w3],[w15,w13,w0,w11,w1,w5,w3],[w15,w13,w0,w9,w1,w2,w5],[w15,w13,w0,w1,w2,w7],[w15,w0,w73,w1,w2,w5,w3],[w15,w0,w11,w1,w7,w3],[w15,w0,w9,w1,w2,w7],[w115,w14,w0,w1,w2,w5,w3],[w115,w30,w0,w1,w2,w5,w3],[w27,w43,w6,w0,w1,w5,w3],[w27,w12,w6,w0,w1,w10,w3],[w97,w0,w4,w1,w2,w7,w5],[w97,w0,w1,w2,w5,w8,w3],[w22,w14,w4,w9,w2,w7,w5],[w22,w14,w9,w2,w5,w8,w3],[w22,w20,w4,w2,w5,w3],[w22,w12,w4,w1,w2,w3],[w22,w23,w4,w1,w2,w5],[w22,w6,w4,w1,w2,w7,w5],[w22,w6,w1,w2,w5,w8,w3],[w22,w6,w1,w10,w5,w3],[w22,w0,w9,w1,w2,w7,w8],[w22,w0,w1,w2,w7,w8],[w56,w14,w4,w2,w7,w5,w3],[w62,w14,w4,w2,w5,w3],[w62,w0,w4,w1,w2,w7,w5],[w62,w0,w1,w2,w5,w8,w3],[w25,w14,w0,w4,w2,w7,w5],[w25,w14,w0,w2,w5,w8,w3],[w25,w0,w4,w1,w330,w55,w2],[w25,w0,w4,w1,w55,w2,w7],[w25,w0,w9,w1,w2,w7,w8],[w25,w0,w1,w55,w346,w2,w3],[w25,w0,w1,w55,w2,w8,w3],[w25,w0,w1,w85,w2,w5,w3],[w25,w0,w1,w2,w7,w8],[w69,w0,w4,w21,w5,w3],[w57,w0,w4,w21,w2,w5,w3],[w99,w0,w4,w21,w2,w5,w3],[w218,w0,w4,w21,w2,w5,w3],[w219,w0,w4,w21,w2,w5,w3],[w220,w0,w4,w1,w5,w3],[w222,w0,w4,w9,w2,w5,w3],[w63,w14,w0,w2,w5,w3],[w63,w13,w0,w1,w2,w5,w3],[w63,w0,w1,w2,w7,w3],[w147,w0,w1,w2,w5,w3],[w14,w0,w4,w37,w2,w7,w5],[w14,w0,w37,w2,w5,w8,w3],[w14,w0,w11,w2,w7,w8,w3],[w14,w0,w9,w2,w7,w8],[w14,w0,w1,w18,w2,w7,w8],[w36,w0,w4,w11,w2,w7,w5],[w36,w0,w11,w2,w5,w8,w3],[w36,w0,w1,w2,w7,w8],[w20,w12,w0,w65,w1,w2,w3],[w20,w12,w0,w1,w2,w8,w3],[w20,w29,w0,w1,w2,w5,w3],[w20,w45,w0,w4,w2,w5,w3],[w20,w24,w0,w2,w5,w8,w3],[w20,w6,w0,w11,w5,w8,w3],[w20,w0,w4,w9,w2,w7,w5],[w20,w0,w9,w2,w5,w8,w3],[w20,w0,w1,w2,w7,w8,w3],[w58,w0,w38,w316,w1,w2,w3],[w58,w0,w38,w1,w2,w8,w3],[w58,w0,w38,w1,w10,w3],[w58,w0,w132,w1,w2,w3],[w58,w0,w1,w2,w10,w3],[w151,w0,w38,w1,w2,w5,w3],[w151,w0,w1,w2,w5,w3],[w78,w0,w38,w1,w10,w5,w3],[w78,w0,w4,w1,w2,w202,w3],[w78,w0,w132,w1,w2,w5,w3],[w78,w0,w1,w2,w10,w5,w3],[w152,w0,w4,w9,w2,w5],[w241,w0,w4,w1,w2,w5],[w48,w0,w1,w2,w7,w8],[w49,w28,w4,w1,w2,w5,w3],[w49,w0,w4,w21,w2,w5,w3],[w91,w28,w4,w1,w2,w5,w3],[w124,w12,w4,w1,w2,w3],[w246,w0,w4,w1,w5,w3],[w43,w12,w6,w0,w1,w3],[w43,w12,w0,w1,w2,w3],[w43,w12,w0,w1,w3],[w43,w23,w6,w0,w1,w5,w3],[w43,w23,w0,w1,w2,w5,w3],[w43,w23,w0,w1,w5,w3],[w43,w26,w0,w1,w5,w3],[w154,w6,w0,w1,w5,w3],[w154,w0,w1,w2,w5,w3],[w155,w28,w4,w1,w2,w7,w3],[w247,w28,w4,w1,w2,w5,w3],[w248,w28,w4,w1,w2,w5,w3],[w80,w12,w6,w0,w1,w10,w3],[w80,w12,w0,w40,w1,w2,w3],[w80,w6,w0,w65,w1,w2,w3],[w80,w6,w0,w1,w2,w8,w3],[w60,w46,w0,w318,w1,w2,w3],[w60,w46,w0,w1,w2,w8,w3],[w60,w46,w0,w1,w10,w3],[w60,w0,w185,w1,w2,w3],[w60,w0,w1,w2,w10,w3],[w157,w54,w0,w1,w2,w8,w3],[w12,w23,w6,w0,w1,w10,w3],[w12,w23,w0,w40,w1,w2,w3],[w12,w23,w0,w1,w2,w10,w3],[w12,w24,w0,w65,w1,w2,w3],[w12,w24,w0,w1,w2,w8,w3],[w12,w6,w82,w0,w1,w2,w3],[w12,w6,w82,w0,w1,w3],[w12,w6,w83,w0,w1,w10,w3],[w12,w6,w0,w4,w1,w338,w3],[w12,w6,w0,w4,w1,w142,w3],[w12,w6,w0,w65,w11,w1,w3],[w12,w6,w0,w11,w1,w8,w3],[w12,w82,w0,w1,w2,w3],[w12,w83,w0,w40,w1,w2,w3],[w12,w0,w4,w21,w2,w3],[w12,w0,w4,w1,w337,w2,w3],[w12,w0,w4,w1,w2,w87,w3],[w41,w6,w0,w319,w1,w2,w3],[w41,w6,w0,w1,w2,w8,w3],[w41,w6,w0,w1,w10,w3],[w41,w0,w184,w1,w2,w3],[w41,w0,w40,w1,w2,w3],[w41,w0,w1,w2,w108,w3],[w41,w0,w1,w2,w10,w3],[w158,w46,w0,w1,w2,w5,w3],[w158,w0,w1,w2,w5,w3],[w29,w23,w0,w1,w2,w5,w3],[w29,w24,w0,w1,w2,w5,w3],[w29,w262,w0,w1,w2,w5,w3],[w29,w26,w0,w1,w2,w5,w3],[w29,w6,w0,w11,w1,w5,w3],[w29,w6,w0,w1,w2,w7,w3],[w29,w13,w0,w1,w2,w5,w3],[w29,w0,w11,w1,w5,w3],[w29,w0,w9,w1,w2,w5,w3],[w29,w0,w1,w2,w7,w3],[w159,w6,w0,w1,w2,w5,w3],[w159,w0,w1,w2,w5,w3],[w23,w0,w4,w1,w2,w201],[w92,w0,w4,w1,w2,w7,w5],[w92,w0,w1,w2,w5,w8,w3],[w253,w0,w1,w2,w5,w3],[w81,w0,w183,w1,w2,w3],[w81,w0,w1,w2,w10,w3],[w254,w0,w1,w2,w5,w3],[w34,w24,w0,w182,w1,w2,w3],[w34,w24,w0,w1,w2,w8,w3],[w34,w6,w0,w182,w1,w2,w3],[w34,w6,w0,w1,w2,w8,w3],[w34,w6,w0,w1,w10,w3],[w34,w0,w4,w21,w2,w5,w3],[w34,w0,w4,w21,w2,w3],[w34,w0,w131,w1,w2,w3],[w34,w0,w40,w1,w2,w3],[w34,w0,w1,w75,w2,w3],[w34,w0,w1,w2,w10,w3],[w101,w24,w0,w1,w2,w5,w3],[w101,w6,w0,w1,w2,w5,w3],[w101,w0,w1,w2,w5,w3],[w45,w6,w0,w1,w10,w5,w3],[w45,w0,w4,w21,w2,w5,w3],[w45,w0,w4,w1,w2,w200,w3],[w45,w0,w4,w1,w2,w61,w3],[w45,w0,w131,w1,w2,w5,w3],[w45,w0,w40,w1,w2,w5,w3],[w45,w0,w1,w75,w2,w5,w3],[w45,w0,w1,w2,w10,w5,w3],[w24,w0,w1,w2,w7,w8,w3],[w44,w0,w1,w2,w7,w8],[w30,w0,w1,w18,w2,w7,w8],[w102,w0,w4,w1,w2,w7,w5],[w102,w0,w1,w2,w5,w8,w3],[w93,w0,w4,w1,w2,w7,w5],[w93,w0,w1,w2,w5,w8,w3],[w26,w6,w0,w1,w2,w7,w8],[w26,w0,w4,w1,w2,w5,w87],[w26,w0,w1,w2,w7,w8],[w6,w83,w0,w65,w1,w2,w3],[w6,w83,w0,w1,w2,w8,w3],[w6,w13,w0,w1,w2,w7,w8],[w6,w0,w11,w1,w7,w8,w3],[w6,w0,w21,w10,w5,w3],[w6,w0,w9,w1,w2,w7,w8],[w6,w0,w1,w2,w87,w8,w3],[w279,w28,w4,w1,w2,w5,w3],[w127,w28,w4,w1,w2,w7,w5],[w28,w282,w4,w1,w2,w5,w3],[w28,w13,w4,w1,w2,w7,w5],[w13,w0,w4,w21,w2,w7,w5],[w13,w0,w11,w1,w2,w7,w8],[w0,w290,w1,w2,w5,w3],[w0,w175,w4,w9,w2,w5],[w0,w292,w1,w2,w5,w3],[w0,w177,w1,w2,w7,w3],[w0,w178,w4,w1,w2,w7],[w0,w84,w1,w2,w7,w8],[w0,w38,w1,w2,w7,w8,w3],[w0,w301,w4,w1,w2,w5,w3],[w0,w73,w1,w2,w7,w8],[w0,w4,w135,w21,w2,w7,w5],[w0,w4,w105,w1,w2,w7,w5],[w0,w4,w105,w2,w7,w5],[w0,w4,w21,w31,w2,w7,w3],[w0,w4,w21,w9,w2,w7,w5],[w0,w4,w1,w188,w2,w7,w5],[w0,w4,w1,w86,w2,w7,w5],[w0,w180,w1,w55,w2,w3],[w0,w37,w1,w2,w7,w8],[w0,w9,w1,w85,w2,w5,w3],[w0,w1,w55,w2,w10,w3],[w0,w1,w85,w2,w5,w3],[w0,w1,w86,w2,w5,w8,w3],[w0,w1,w191,w2,w5,w8,w3],[w64,w4,w9,w2,w7,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 56) (nx := stop_x_5) (decHints stop_P 1704 [0xf2050691e7691e7,0x1b60e59525991e00,0x7552f95977ec71b5,0xe1b551bdb551f95,0xbdb91b7761f91b99,0x2f1f61e4b3e571b1,0x9c4d31f7b3eb4d7b,0xec7cd50dfa4f233d,0x92b2bec92b6bec3b,0xb7b9ec996b992b2b,0xb2980df69ceb97b6,0x22001e201f03f087,0x863b71f82832fe0f,0xf81f0ad71fe0fe3f,0xbecf3b1e6bb3b6e2,0x6696ecf63b3b63ba,0xb3b66aa62fad00ad,0x1e9fb93b9a3b3ba3,0x5f950f3b951ffbfb,0xecf691ffbad3f002,0xf81f2ad2891f6b6b,0x1f886ab882e622f2,0xab3b6aa6ad66e2f9,0x6e3fad0ab66f2fab,0xf6d3b3b0e694fac,0x6d66dabab0e6f2fe,0x1f91f6ab882e696,0xdaa6688ecf671f6d,0xf04b9ab6abab1e66,0x4a3a1faab3af3ff3,0xb21feb21fa1f2fba,0xb1f9b04f770b0b70,0x74b9b4b0b0b9d0df,0x774b5b0b0b774b4b,0x7c0df4b5bb1f9b4b,0x3f4b04f07a0df72f,0x21b0072f6bfcf4b1,0x7a0df6b1e76b1e72,0xb4b30d7c0df7c0df,0x3374feb34b4b21f4,0xebfbfb3b3b16fa1f,0xeb74f4b4beb72f1e,0x6d26b74feb01f74f,0xf23f9ba5f0e70b72,0xfa5f614f23f66c0d,0xbc1f8bc5fc1f3b14,0xf1fa3fb6dacf1f3f,0x37b4b67f83ab367b,0xfb6da36d4bfb6ddc,0x7bfb60fa7b7b6d4b,0x37b6315fa1fb5f2c,0x7bfb6d99f1f4b4b3,0xb66dc1f6dfbfbb5f,0x3c290e271e62267,0xf33f1e2324b703c7,0xbfb66aa24fd4f232,0xb6d997b24f33f6df,0x2c1e0997b7bfbfb7,0xf23f64b4b7b7b47f,0xf6d682f47fa5f682,0x3eb0d0de0f282f33,0xeeb88abab66eb0e,0xd22adadc1f82f21f,0xc282f4b6adeb71fa,0x4f81fd4f034f31f5,0xbabab9d4c4b4b333,0xebadeb34febebfbf,0xec9eccdadebe2fad,0xe4f202c43f2c92b9,0x3253f2b1fcb343f2,0x253f6d4b3653f04f,0x3bfb3b2a3bfb0e3b,0x3b5771b5f4f3b53b,0x3b53b557753bdd0e,0xb3b2b2a3b51b5a0f,0xb03b0fb2b002b3bf,0xbfbfb1e3b6b6b2b2,0x1e27733115890df3,0x54f4c334b4b5522c,0xfbfb4c7bfb994b4b,0x3c0b667b667b7b4c,0xb539b0b03c0b9b0,0xbb65b65b64b559cd,0x575751b553b53b3b,0x53b59bb7763f5c4f,0x51b57753b3b0e53b,0xf3f5c4f55770e51b,0x3b3b1b0e3bbb3b3b,0x3b1b1e3b73b3b71b,0xf570df79c9c71b3b,0xb3b7180df570dfc4,0x9c79c73b1b3b1b71,0xdf5d02b5650563f6,0xdf55bdbd771b0890,0x5d771b1bfa0df890,0xfd0f0e5751b556bd,0x99505dd0f775d5d5,0xa005dd0f771e51b5,0x90b0b67b6d0f1b5a,0x80df339b0b03c0b9,0xbdb570df2dd9fdba,0xbfb2d3c80f2d5cd9,0x2d34bfb2d0ab2d34,0x3bfb3b6a3bfb0e3b,0x1b3b51b557f3b53b,0x1b1b53b680df3b1b,0x50e1b5a0f3b53b55,0xbdb99f0e563f0a3b,0x9b93b9ecfb9acecf,0xe3bc4fc4f2e3b52f,0x90dfd2fbb61f52f0,0xbdb180df7d390df3,0x3cdb50f9c40df2c1,0x2dbec7cec2cdb9cd,0x93b93b993becec3b,0xbb93b9bba0f51fbb,0xe799cd0bdb7d61f,0x34b49dbdcf59b99f,0xdc949dba80df580f,0xfb7d04a7dfb7d3c4,0xd0f51b5e5f7d557d,0x79b7d559b4b77d5f,0xa0f7d554b4b1e50b,0xb3bfb3b2ba9b51b5,0xb2b2b03b0fb2b002,0x9fb3bfbfb1e3b6b6,0x92b6b2cfb96b6b7b,0x2f7bfb9ad7b82cfb,0xec11f43f6b2b2b29,0x92ffb05f3b6a3b2c,0x226b73f3bad93c7b,0x996b6b2b2bddec6b,0x2b11f83f2c93b92c,0xfbaa3b44f7b7b13f,0x3f3b3bfbfb6fb6fb,0xfb97b44f7b83f7b7,0xd02ba997b7b9fb3c,0xb7b09b04b007b4b7,0xfaa9b4b554b5b0e4,0x3fd3f4bfba4a4b93,0x5a0df1b771baa009,0xa0f9b5b779b4b17f,0xdf5a0df9b71b7a0f,0xf6b6b09b04b00d70,0xafb50fdc0e4ba90d,0xdfb50f3c4dcfb50f,0xf8d558dfb50f04a8,0xb0df660df51b506,0x79b50f9b50f03c77,0x9b50f550b79b50f7,0x551b5f5f50f550b7,0xa9b51b5a0fa0f5dd,0xf6b02bafb8d6be4f,0xb0fb002c2cfb8de4,0xdf8dfbfb2c6b6b09,0x4bfba4ab1a0dffa0,0xb93f4beb4beb4b23,0x7febebfb1e4b0ea4,0x15f264b17f4b91f1,0x4f62f04c54fa15f0,0x92f7b4ba2f94c635,0x84fa2fa80df3ab5d,0xb0ea4b7b4b9d4b66,0x7d931e64b4bfb1e4,0xdf7da37d4b3270df,0xf83ab34b7d4b3270,0x6d83f94f3b3b4c73,0xb9022770722003b2,0x44f83ab53f0da1f4,0x5fab45d27b6d72f,0x9903c6984f0aba2f,0x4f4c4b7b17b9137b,0xe65caa00f2f24f83,0x611227b66cb6c6c0,0xa3b3b7b1efb1e01e,0xb990e7beb3b3b66a,0x4beb4b1e366333d4,0xba4ab1e63b3baa7b,0xb4b0e35083b234bf,0x4be3f0e3baa4c4be,0x66990df7b0e27b3b,0x4c0df0e67b7b667b,0xba2127b21627b1e6,0x6d1b1ba16fad0df7,0x682f9d14f4b55c9f,0xfb0e4b20ea27b4b6,0x67f7b1e624b4b266,0x2cfb5a0fa0f0e1b5,0xfb0fb000e7b2cc5f,0xefb7b7bfb7bfbfb0,0xb616f03ffba4a7b1,0x627b23e61eeb6eb7,0x2ebf1f111e67b7b6,0x1e62]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 244 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w110,w0,w4,w31,w1,w2,w3],[w110,w0,w4,w9,w1,w2,w5],[w111,w33,w0,w4,w1,w2,w3],[w111,w13,w0,w4,w1,w2,w5],[w68,w16,w0,w4,w1,w5,w3],[w68,w17,w0,w4,w1,w5,w3],[w68,w6,w0,w4,w1,w5,w3],[w68,w0,w4,w11,w1,w5,w3],[w112,w48,w0,w4,w1,w5,w3],[w16,w69,w0,w4,w1,w5,w3],[w16,w57,w0,w4,w1,w2,w5,w3],[w16,w99,w0,w4,w1,w2,w5,w3],[w16,w48,w0,w4,w1,w5,w3],[w16,w49,w0,w4,w1,w2,w5,w3],[w16,w12,w6,w4,w1,w2,w3],[w16,w12,w0,w4,w1,w2,w3],[w16,w6,w0,w1,w10,w5,w3],[w16,w6,w1,w10,w5,w3],[w16,w13,w0,w4,w1,w2,w7,w5],[w16,w13,w0,w1,w10,w5,w3],[w16,w0,w4,w11,w1,w7,w5,w3],[w16,w0,w4,w31,w1,w2,w7,w3],[w16,w0,w4,w9,w1,w2,w7,w5],[w16,w0,w21,w10,w5,w3],[w16,w0,w9,w1,w10,w5,w3],[w16,w0,w189,w10,w5,w3],[w88,w79,w4,w1,w2,w5,w3],[w88,w39,w4,w1,w2,w5,w3],[w88,w0,w4,w1,w2,w7,w5],[w113,w59,w4,w1,w2,w5,w3],[w113,w13,w4,w1,w2,w5,w3],[w207,w0,w4,w1,w2,w5,w3],[w114,w25,w0,w4,w1,w5,w3],[w17,w15,w0,w1,w5,w3],[w17,w25,w0,w4,w9,w5,w3],[w17,w57,w0,w4,w9,w2,w5,w3],[w17,w49,w0,w4,w1,w2,w5,w3],[w17,w91,w0,w4,w1,w2,w5,w3],[w17,w12,w6,w0,w4,w1,w5,w3],[w17,w12,w6,w0,w4,w1,w3],[w17,w12,w0,w4,w1,w2,w3],[w17,w23,w6,w0,w4,w1,w5,w3],[w17,w6,w0,w4,w11,w5,w3],[w17,w6,w0,w4,w9,w5,w3],[w17,w6,w0,w4,w1,w7,w5,w3],[w17,w6,w0,w4,w1,w61,w3],[w17,w6,w0,w40,w1,w5,w3],[w17,w6,w0,w1,w10,w5,w3],[w17,w6,w0,w1,w5,w8,w3],[w17,w39,w0,w4,w9,w2,w5,w3],[w17,w13,w0,w4,w9,w2,w5],[w17,w13,w0,w4,w1,w2,w7,w5],[w17,w0,w4,w9,w2,w7,w5],[w144,w0,w4,w1,w2,w7,w5],[w95,w0,w4,w9,w2,w5,w3],[w210,w0,w4,w1,w2,w5,w3],[w33,w22,w0,w4,w1,w2,w5,w3],[w33,w12,w6,w0,w4,w1,w2,w3],[w33,w50,w0,w4,w1,w2,w3],[w33,w13,w0,w4,w1,w2,w7],[w33,w0,w4,w9,w1,w2,w7],[w145,w13,w0,w4,w1,w2,w5],[w15,w14,w0,w1,w2,w5,w3],[w15,w42,w0,w1,w2,w5,w3],[w15,w42,w0,w1,w5,w3],[w15,w59,w0,w1,w2,w5,w3],[w15,w30,w0,w1,w2,w5,w3],[w15,w6,w0,w1,w2,w5,w3],[w15,w170,w0,w1,w2,w5,w3],[w15,w13,w0,w1,w2,w5,w3],[w15,w0,w294,w1,w2,w5,w3],[w15,w0,w11,w1,w5,w3],[w15,w0,w9,w1,w2,w5,w3],[w15,w0,w1,w2,w7,w3],[w15,w0,w1,w66,w5,w3],[w115,w0,w1,w2,w5,w3],[w27,w98,w0,w4,w1,w2,w5,w3],[w27,w25,w0,w4,w9,w1,w5],[w27,w69,w0,w4,w1,w5,w3],[w27,w14,w0,w4,w9,w2,w5],[w27,w91,w0,w4,w1,w2,w5],[w27,w12,w6,w0,w4,w1,w2,w3],[w27,w12,w0,w4,w1,w2,w3],[w27,w6,w0,w1,w10,w5,w3],[w27,w50,w0,w4,w1,w5,w3],[w96,w59,w0,w4,w1,w2,w5],[w96,w30,w0,w4,w1,w2,w5,w3],[w96,w0,w4,w9,w1,w2,w5],[w97,w0,w4,w1,w2,w5,w3],[w22,w14,w4,w9,w2,w5,w3],[w22,w44,w4,w1,w2,w5,w3],[w22,w6,w4,w1,w2,w5,w3],[w22,w39,w4,w1,w2,w5,w3],[w22,w13,w4,w9,w1,w2,w5],[w22,w0,w4,w9,w1,w2,w7,w5],[w22,w0,w4,w1,w2,w7,w5],[w22,w0,w9,w1,w2,w5,w8,w3],[w22,w0,w1,w2,w10,w5,w3],[w22,w0,w1,w2,w5,w8,w3],[w98,w6,w4,w1,w2,w5,w3],[w98,w13,w4,w1,w2,w5,w3],[w213,w0,w4,w1,w2,w5,w3],[w56,w14,w4,w2,w5,w3],[w56,w0,w4,w1,w2,w7,w5,w3],[w62,w0,w4,w1,w2,w5,w3],[w214,w0,w4,w1,w2,w5,w3],[w25,w14,w0,w4,w2,w5,w3],[w25,w0,w4,w37,w1,w5,w3],[w25,w0,w4,w9,w1,w2,w7,w5],[w25,w0,w4,w1,w55,w2,w5,w3],[w25,w0,w4,w1,w55,w2,w3],[w25,w0,w4,w1,w2,w7,w5],[w25,w0,w4,w1,w2,w361,w3],[w25,w0,w180,w1,w2,w5,w3],[w25,w0,w9,w1,w2,w5,w8,w3],[w25,w0,w1,w2,w10,w5,w3],[w25,w0,w1,w2,w5,w8,w3],[w69,w6,w0,w4,w1,w5,w3],[w69,w0,w4,w1,w18,w5,w3],[w217,w0,w4,w1,w2,w5,w3],[w57,w6,w0,w4,w1,w2,w5,w3],[w57,w13,w0,w4,w1,w2,w5],[w57,w0,w4,w9,w1,w2,w7],[w99,w6,w0,w4,w1,w2,w5,w3],[w221,w0,w4,w11,w1,w2,w5,w3],[w63,w0,w1,w2,w5,w3],[w148,w14,w0,w4,w2,w5,w3],[w223,w0,w4,w11,w1,w2,w5,w3],[w232,w0,w4,w1,w2,w5,w3],[w233,w0,w4,w1,w2,w5,w3],[w14,w0,w4,w37,w2,w5,w3],[w14,w0,w4,w11,w2,w7,w5,w3],[w14,w0,w4,w134,w2,w5,w3],[w14,w0,w4,w104,w2,w5,w3],[w14,w0,w4,w9,w2,w7,w5],[w14,w0,w4,w1,w18,w2,w7,w5],[w14,w0,w11,w75,w2,w5,w3],[w14,w0,w11,w2,w10,w5,w3],[w14,w0,w11,w2,w5,w8,w3],[w14,w0,w9,w2,w10,w5,w3],[w14,w0,w9,w2,w5,w8,w3],[w14,w0,w1,w18,w2,w5,w8,w3],[w14,w0,w1,w2,w7,w8,w3],[w36,w44,w0,w4,w2,w5,w3],[w36,w13,w0,w4,w9,w2,w5],[w36,w0,w4,w11,w2,w5,w3],[w36,w0,w4,w1,w2,w7,w5],[w36,w0,w1,w2,w10,w5,w3],[w36,w0,w1,w2,w5,w8,w3],[w123,w0,w4,w11,w2,w5,w3],[w123,w0,w4,w9,w2,w5,w3],[w234,w0,w4,w1,w2,w5,w3],[w235,w0,w4,w1,w2,w5,w3],[w236,w0,w4,w1,w2,w5,w3],[w237,w0,w4,w1,w2,w5,w3],[w20,w12,w0,w4,w1,w2,w5,w3],[w20,w12,w0,w4,w1,w2,w3],[w20,w23,w0,w4,w1,w2,w5,w3],[w20,w24,w0,w4,w2,w5,w3],[w20,w6,w0,w4,w11,w5,w3],[w20,w6,w0,w1,w2,w5,w8,w3],[w20,w6,w0,w1,w10,w5,w3],[w20,w0,w4,w11,w2,w5,w3],[w20,w0,w4,w9,w2,w5,w3],[w20,w0,w4,w1,w2,w7,w5,w3],[w20,w0,w4,w1,w2,w61,w3],[w20,w0,w40,w1,w2,w5,w3],[w20,w0,w1,w2,w10,w5,w3],[w20,w0,w1,w2,w5,w8,w3],[w238,w0,w4,w1,w2,w5,w3],[w239,w0,w4,w1,w2,w5,w3],[w58,w0,w38,w4,w1,w2,w5,w3],[w58,w0,w38,w4,w1,w2,w3],[w58,w0,w4,w1,w2,w3],[w240,w0,w4,w1,w2,w5,w3],[w78,w0,w38,w4,w1,w2,w5,w3],[w78,w0,w4,w1,w2,w5,w3],[w152,w0,w4,w1,w2,w5,w3],[w42,w0,w4,w1,w18,w2,w7,w5],[w42,w0,w1,w2,w7,w8,w3],[w48,w26,w0,w4,w1,w5,w3],[w48,w6,w0,w4,w1,w5,w3],[w48,w0,w4,w1,w2,w7,w5],[w48,w0,w317,w1,w2,w5,w3],[w48,w0,w1,w2,w10,w5,w3],[w48,w0,w1,w2,w5,w8,w3],[w245,w0,w4,w1,w2,w5,w3],[w79,w54,w4,w1,w2,w5,w3],[w49,w6,w0,w4,w1,w2,w5,w3],[w49,w13,w0,w4,w1,w2,w7],[w49,w0,w4,w11,w1,w2,w5,w3],[w49,w0,w4,w9,w1,w2,w5],[w49,w0,w4,w1,w18,w2,w5],[w59,w72,w4,w1,w2,w5,w3],[w91,w0,w4,w11,w1,w2,w5,w3],[w124,w6,w4,w1,w2,w5,w3],[w124,w4,w1,w2,w5,w3],[w43,w6,w0,w1,w2,w5,w3],[w43,w6,w0,w1,w5,w3],[w155,w28,w4,w1,w2,w5,w3],[w156,w28,w4,w1,w2,w5,w3],[w156,w0,w4,w1,w2,w5,w3],[w80,w12,w6,w0,w4,w1,w2,w3],[w80,w6,w0,w4,w1,w2,w5,w3],[w60,w46,w0,w4,w1,w2,w5,w3],[w60,w46,w0,w4,w1,w2,w3],[w60,w0,w4,w1,w2,w3],[w157,w54,w0,w4,w1,w2,w5,w3],[w12,w23,w6,w0,w4,w1,w2,w3],[w12,w23,w0,w4,w1,w2,w3],[w12,w24,w0,w4,w1,w2,w5,w3],[w12,w24,w0,w4,w1,w2,w3],[w12,w164,w0,w4,w1,w2,w3],[w12,w26,w0,w4,w1,w2,w3],[w12,w6,w50,w0,w4,w1,w3],[w12,w6,w83,w0,w4,w1,w2,w3],[w12,w6,w0,w4,w11,w1,w5,w3],[w12,w6,w0,w4,w11,w1,w3],[w12,w6,w0,w4,w1,w2,w7,w3],[w12,w6,w0,w4,w1,w2,w3],[w12,w6,w0,w65,w1,w2,w3],[w12,w6,w0,w40,w1,w2,w3],[w12,w6,w0,w1,w2,w10,w3],[w12,w6,w0,w1,w2,w8,w3],[w12,w6,w0,w1,w10,w3],[w12,w6,w4,w1,w2,w66,w3],[w12,w72,w0,w4,w1,w2,w3],[w12,w50,w0,w4,w1,w2,w3],[w12,w50,w0,w4,w1,w3],[w12,w13,w0,w4,w1,w2,w3],[w12,w0,w4,w11,w1,w2,w5,w3],[w12,w0,w4,w11,w1,w2,w3],[w12,w0,w4,w9,w1,w2,w3],[w12,w0,w4,w1,w18,w2,w3],[w12,w0,w4,w1,w2,w3],[w12,w0,w65,w1,w2,w3],[w12,w0,w40,w1,w2,w3],[w12,w0,w1,w2,w10,w3],[w12,w0,w1,w2,w8,w3],[w41,w26,w0,w4,w1,w2,w3],[w41,w6,w0,w4,w1,w2,w5,w3],[w41,w6,w0,w4,w1,w2,w3],[w41,w13,w0,w4,w1,w2,w3],[w41,w0,w4,w1,w18,w2,w3],[w41,w0,w4,w1,w2,w3],[w125,w50,w0,w4,w1,w2,w5,w3],[w125,w50,w0,w4,w1,w5,w3],[w125,w0,w4,w1,w2,w5,w3],[w249,w0,w4,w1,w2,w5,w3],[w29,w6,w0,w1,w2,w5,w3],[w29,w0,w1,w2,w5,w3],[w250,w0,w4,w1,w2,w5,w3],[w251,w0,w4,w1,w2,w5,w3],[w23,w24,w0,w4,w1,w2,w5,w3],[w23,w26,w0,w4,w1,w2,w5],[w23,w6,w0,w4,w11,w1,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 244) (nx := stop_x_6) (decHints stop_P 7821 [0x7ccb33221144aa44,0xcb3b433bab9c4433,0xb0e1cb11220e39c3,0xb33cbcb5ccb3322c,0xb330eab9cabcb3b3,0xb44ab0ecb9ccb1b1,0xb70e433554473c73,0x61e10e3fb77fb73e,0x6cfbfb1e31b1b336,0x1bebab330eab8c5c,0x6c0e1b2b2b1b111b,0x1b1b761b551b001b,0xb0e7695b1b4452f7,0xd2f1b2e71100770c,0x9671b1b5b7445567,0xb2b5511541414676,0x60e51b0e50570e52,0x4f84f775b5455475,0x1541414205501b58,0x551b1b71b1b1e50e,0xb545547594f94f56,0xe0b60e0b08f1b0b5,0x65b65b64b1b1b5b0,0x4b24477f3e2551b2,0x292002e22b21b11,0x602b4ab1af0d408c,0xf1c5b030290df1b0,0xbca0dfcc0dfa11d,0xb005b0e0b60b551b,0x7b1b9cb0e1b2b2b1,0x341df0d408c064c6,0x3b1b002b0b4b30b4,0xc70b450b3b9bdb0b,0xd95599cd5950e0be,0x59551f70f5570e5c,0xb5540bbb470e501f,0xb0beccb0b0b90b90,0x94b330b1b0b2bf70,0xb570b0b91b99cd0b,0xf1b90b8c70f50b0,0x9f2006b20090e1be,0x1b1e260609092e00,0xf91b1b991b1b3b0,0xb1b1e01e261b61be,0x902b1b2b1b2b1b2,0x2525de0cc20e02b0,0x56501f95995061f0,0xe62e091e05e21e06,0x914c3ab7cf1c5b31,0xb2b3e1b01b067bdb,0x91b2b001b6b222e1,0x2b1b2b1b2b1bdb1b,0xb66b1b1b2b1b1b2b,0xb08c1c6db2b2b3b2,0x449f1c91b27b03c7,0x55f2162c3f7b4b32,0xb2290df2359f1c5b,0xe020009f00621617,0x61b91b91b3e01e2b,0x2e091e05e21e061b,0xb2b1b4e2020721e6,0x22666b226b22b1,0x28c2e2290df998c2,0x90df22290df2260e,0xe2be0200cc6b0062,0x61b61b91b91b3e01,0x62e091e09e21e020,0xb8c8c2b2b4b8c1e,0x4b5664b4b611a0ba,0x8c5b5b0b0b71f54b,0xb0b0e4b8c4b4b8c,0x10b0ba1e0b2b50ba,0x5b0b4b0b5560e0b1,0x5b5b4b4b9b4b1b1b,0x63b339cf8cf0e6aa,0xb664b4b5b5b1e6aa,0xdfb90df667b7b667,0x88331e6ea0df6b90,0x30b4455990e30b11,0x10b8434341e33bdb,0x30b445590b0b0e31,0xe31b0e33b331b1b,0x50057110b00b8044,0x344559b0b31131e4,0xb2e22af72441b1b3,0xb6e024b220e72275,0x1e207fe0a0023e02,0x3e61e262e21e61e9,0x28b27726c0e752e7,0x72267b2266c72772,0x4c2e11df681f224d,0x2f4d780df6127b33,0x43b241df3b409c0e,0xfd50dfa4f03c64b3,0xf9441df3b5b030d3,0x2f9903c73b3b0131,0xb7770f3b1e7bbdd6,0xe797dd91f79557d,0x4cb790e79d0e7ec9,0xb7770f3b70b47bb,0xd4b330e7559797ec,0x75ec79779797799c,0x1079d610f979c757,0x10e050e010e01101,0xe125090e05051551,0x72120e7e6f577673,0x67b0011713e78b27,0xf6609c3b603f1122,0xe703f7b03c7980d,0xe797795579773b3b,0x91e7980df90e7990,0x2b2b0e799cb7970e,0x7222e073b5572b77,0xb0070cb799cb7227,0x92e050cc1b002b2,0x7700f07220060609,0xe2b96b990270022,0xf922002b2b996b99,0xb9922e3f9f2f9962,0x312e6f0e97b006b7,0xf3d6b60df69c27b3,0x881b8861e1668b1d,0x221122166ab111b3,0xb0f3e6116c1d3f9c,0x3b5b4c1b6c61b67b,0xb7b31f91633ab6cf,0xe368866ec1dfeb61,0xf66ab0e6abab1e60,0x7b230f3e69c9c603,0x1681f1e67b7b6262,0x2980df262e2ff1f1,0x61c335b5baa1c2e6,0x667b1e61b1baa6a6,0x21c621c1c1e67b7b,0x31e14343488111e6,0x553233772234b71e,0xb110b3323323244,0x1131e45005440880,0x3445544775c731b3,0x9b6b0b10b06c0473,0x9b0c3bebfcf4b4a3,0xe43b540c90c3ca3b,0x354470e5955a3b50,0xdf4b33575590e51b,0x363eb0e3882e3bb1,0x34b66eb4baa1e383,0x3eb0e3660e33b33a,0xd2e34b0e388331b3,0x6aaeb0deb4b33630,0x1b1e36633661e31e,0x1e3836c36330e133,0x33eb0df31b1b631b,0x20201b3eb3361b1b,0x2b22b22b0e28b2e,0x7f882b3baa2b2002,0xf22a1f222b1e22b4,0xbb2b03bb1f3b2221,0xaa2b02b1e20e0900,0x22e02b226882b9,0xbbb2b66060609092,0x9020202b02b0bb2,0x2b222b2b0e060609,0x223e2ba2ba2b2b6b,0x3b2626b2923b6e2b,0x62b2b0603b96613f,0x2b6b222b8863b88,0xb0e2b82b3baa2b60,0x20883b666b0e82b3,0xe00e22b0e28b0e20,0xe6b0ea6bfb6b26b0,0x2b22b0e26b88c1f0,0x2b2b042fb5f3b0e2,0x2b02b1e20e092b00,0x688614f923f0ea99,0x2b06690022b0e022,0x60092b0020e02b0,0xea992b02b2e01e20,0xe022688614f9a5f0,0x6066900266992b1,0xf22c1f8863b880e6,0xafb72f6ad0e06604,0xe8abab2b2b82bfba,0xbc3b68d4f633f2b0,0x2b02b1e08824f8,0xb62b92b1e0220e09,0xbaa92b02b2e01e22,0x20206690022b8862,0x3e2020202020201e,0x3f6b99fda1f2e22b,0xae2a2a220e06b663,0xe2020fd96682ffd,0xbf3f2bc1f8228b88,0x20e8d4f6b221f22,0xb261e282fbaafb20,0xc5f8ed28ab220e8a,0x80e6ab660ea5e688,0x2e6b1f6d6db5f62e,0x824f8fbababfb13f,0xbababfb1e682f61e,0x686ab1e61e8c5f8f,0xb01e206fe00ea1e8,0xe05e21e0205e2b02,0x66808088be62e0a1,0x4f2c2c43f1e8606a,0x1e61e84b994b1e63,0x7e81e61e84b994b,0x272252720b10b07c,0x24b1e27274d0e71e,0x55441e21b2337227,0xe2baf72322e3222c,0x22eb1e20e10e2cb0,0x2c1e20e7ab2230e8,0x5b5b0b50e43270e2,0x533537003344330b,0xe35c880df335c5c,0xb433453f9cd94c1c,0x3379cb71e90b93b0,0x353799d30e91e355,0x20201b02b0ad035,0xdf0e4f00509092e,0x300901e28853f96b,0x11792b2b91b111b3,0x372e399cd5543347,0x7765b2e30b40b434,0x335c8c335c7c4455,0x4143235b5b33110b,0x1c77c338330e1341,0x744551e30e75c677,0x5588500b537337,0x455aa54553351155,0x3f550b0b11553514,0x76e16c4df4f759b6,0x74d00fccf57f779b,0x114dd5f77114d0e,0xe0b70b10b9b1e0b1,0xb9b5b9b4b77114b0,0xb0b0e10b0e00b4b5,0x9f10b119b1e0b000,0xe0be5f4b0e0b11d,0x83f7744f79b92f5b,0xdf73f77a0df119b,0x10b2b0b0ba0b0b0d,0xb0e0b110b0ba0b0b,0xb5b0b1170b10b119,0x14b4b110e9b4b1b1,0xb5b5b0e15c5bcb2e,0x4b4b5c8c6c19b5b4,0xb16c14b5b1b1b15b,0xf5bd5f5b5b1131c4,0x3aa5b5b1eb105f00,0xb6c1dff4f3375feb,0x73f1eeb5c5caa3b3,0xf3c0df4b4b5b5beb,0xb74feb9beb9b4a0d,0xeeb4a0df1eeb93fe,0xb57f4b4b3238b2b0,0x5881b221b87705f4,0x28caa1b6b001b500,0xb44f71b71b1b7288,0x1b6b1b6b1b6b1b71,0xdf6b6b4a0df6b9b,0x4f226b34b4b74f3c,0xaa4cc1df0063f337,0x1e6b8b3326baa6b4,0xb4b6b6b4b4b6b83f,0x9b9bf3f6bfcffcf4,0xb6b74feb93f74feb,0x1e0b000b1140e046,0x4b0b440b0b41e13b,0x19bdcf772b0df79b,0xe3110b84343473b1,0x114470b113b0b0b0,0xe31b1133b331b1b,0x50057110b00b8044,0xb70b9b0b31131e4,0x2139b441b1b33447,0x20b20b1e120b20b1,0xe22c5e2de120b20b,0x632f6c0df32ff5fc,0xd26bf5f5b340b6c4,0x10b0b00b80551b26,0xb40ba45005670b1,0x506f70e0b9b0b211,0x54f1b1b5b0b4b0b5,0xb80440a0df15f9b,0x1e31e450057110b0,0xb1b33445570b9b0b,0x8b27720b0b1e7441,0xb1b771e2117211e7,0xb0df227b9fa2f771,0x3e501e59b0df25f9,0x5754b4b551b1b71b,0x3ab3ab365c84b5b2,0x7f281f4d25be9f2,0x9f27b4b560f4a3fb,0x1b54d16f227fc9ff,0xfb557c1df6d551b5,0x5a60f53355755c9f,0xb1b71bc9f4b5531e,0x7f571e5c9f411df1,0x3a1dff4f4b0e54d6,0x33a3f63aa60f07fa,0xa60f27f99f1f5b5b,0xf1b1b25f27f16f0e,0x60f7b60f07f60f07,0x627f627f7b60f26f,0xb51b51e62260f27f,0x55755aa55dcdc551,0xc55955460f0e5ab7,0xf60f551b1b71baca,0x54d60f4d1e575560,0x588552550251b51b,0x7c1df07f55dcdc1e,0x1b1b71b6b6b55855,0xf7b1e575560f7b55,0xc1df83ab38b07b07,0x5e9f4b7b4b4b8b39,0x20e588500551b51b,0xc1dfa0f55aa55b2f,0x1b1b2570e250055a,0xf0e20e525255255,0xa1df2b2b63f607f6,0xf44b4b337b20634,0xea7bfb44f9f0ea6,0x2c3022bc1dffb0af,0x267b62ca2f2c8b8b,0xf7b60f224b224b1e,0x55115414141e7b26,0xe520e50570e52b2b,0xcf224b5445547520,0x530e54545455dcfd,0x4554753352551b0e,0x5588500b1150e35,0x50e40050e470050,0x54455c5531b1b530,0xb54eb1df43544547,0x37f4abfb80f50702,0xb3880e360e31133b,0xdf37c34bfb4b1e31,0x8336c1e3e80df090,0x5b0e3680e35b0e38,0xc22f0e5c5beb1ceb,0x3e2f1c334d5b1e35,0xb34ab5c80f55b353,0x54a403cdcf2b0df5,0x4bc0dffb0dffb85f,0x7e202a0e20207e25,0xb3af6b99fb1e287f,0x21dffb04fe26b7b6,0x220b0b2cbfd9fb91,0x52352e22c3e27211,0x4ca0df31f5c7d0df,0x75005588503110e5,0xd551b5153145a455,0x885031153d0e4c5a,0x5a455750e1550055,0xc4c55c551b510014,0xb7677223d4c5b54,0xb1b06f70b70b7722,0x7b2f46f778b72721,0xf5f6f90df36f1e27,0x227236f97f26b3b,0xb5b74b7000b0e020,0x27110e22c2e20b20,0xb744000b0e02000e,0x271127c2e20b20b4,0xb66eb0e3eb881c1c,0xf0eebababcb0eabc,0xf1b0df3b3bcbcbd5,0xb4afebadeb2eb230,0xebe6f1125f36febe,0xab5b63d3debe6f22,0x2702e23b236fa7f3,0x7228b0e271e27700,0x270e00e232f3e2,0xf1e278b2e271e277,0xb006b6b0926b2232,0xb8b6b6b2c26b26b6,0xc46f87f6b226b228,0x7f22a1f6b226b222,0x770e87226b6b32f9,0xe70e877ab887262,0x7226b0e70e6b771b,0xdf6b6be6f6b228b,0x66b0e36b8b8bad1b,0x1e6b0e36b886bab6,0xb6ba2f46f6b6b57f,0x2c21f6b2c2c8b8b6,0xceb4af4ceb8b8b2c,0xb46f4b2b62b6b6b4,0xe3ba7f34f2b7c3b8,0x43b7c429f663beb0,0xf4b3b0e30e3baa3b,0xb97f3b3b0d0e3b39,0xebeb4af4ceb3b3be,0x3b7c4ca7fb1f3b22,0x9b0e0b10b110112e,0x4b77110b0b70bb0f,0x1882e14b5b9b5b9b,0x115c5b15b4bcb661,0xc9b5b5b14b5b5b3d,0xe07111b1b4b4b5c8,0xf79b771e170070b0,0xf6afb0f700f77b0,0xf5af5b71100f00fb,0x1c4c5b5baa33f90d,0xf5c5c1cebaa1ca1e,0xd1c9b1c9b31f0c0d,0xe1c5afebebb7feba,0x82283d1ceb2a0df0,0x9caa76b007500577,0x6b0e76b71b72b887,0xb6b2a0df6b6b76b7,0xb4b32b23ad0c0df6,0xbaa6b4aa49d004c4,0x6b6af6b6b2b332b6,0xf6b4ca90df4b4b0e,0xcebb7f4ceb6b4c04,0x700740e04116b6b4,0xf7ac773b73b771e1,0x88114b7441132f32,0xe171e3112243434,0x47734b33773b7117,0x8800b110b3373114,0xb31131e45005440,0x447739b44779b70b,0xb0b0880e02112033,0xb5b337411410010,0x170270e27c2e20b2,0xa41001770880e071,0xb4b4b77cb5b5b74a,0xb0880e0211205c5,0xb5b1174aa410010b,0x14272e22c2e20b20,0xfec17126b479494a,0xb70b47cb4e1fdd7a,0x70e597cb7ec0b773,0xcbddb21dfcb33757,0xe7ec70b70b7e1f7,0xb661317cb755779b,0xb0e10117380df715,0xf0e511cc20e52150,0x50174e19b35f55c7,0xf0e515511cc20e51,0xf6b35f92b922ccd7,0x7f2cd21df6b7afe1,0xc1b770e20226b2cd,0x7679c7976b00755c,0xe700f6b72525229c,0xf6b6b76b7cc21b20,0xe100110e0120e1e1,0xc5255cc525511251,0x378870e1251122cc,0xe170e377ab1150e,0x2ccf7f772211d9f7,0x6d80dfe7f2211552,0x26bf6f5b3a447cb4,0xb773b70b72e7f56f,0xaa75770e5a7cba90,0xdf70b70bcb7cb7cb,0x755dde1f779b7c80,0x77220e1fe1fcb7cb,0x75000e59b8803c0b,0xc20b20bcb887cb79,0xcb755dd6b229b72,0x22b570020e5001e2,0xe279c8879caa7200,0xe1f1e27225225271,0x2b6b35f992c2b220,0x4b6baa6b4aa42b00,0x6b2c2c26b26b4b33,0xe1f56f3e26bf7f0e,0xe508800b110b6b6b,0xb0b5b1174aa45000,0xc5b755dd9d779b70,0x54408800b110b9d1,0x9b70b0b1e31e4500,0x1222ba3344554477,0xbdd66fdb53b43bdb,0x53bdd431dfa53b53,0xfdb0e51b7751b1b5,0xe57575ec3b55731d,0xe5631df5db4b530,0xb73b1b3b1b06fe47,0xcb71e351b1b571b3,0x5ec3b831dfdb573b,0x1035351e357751e3,0xb10010b002088001,0xb225b335b417144c,0xb224c0e23b1e23b3,0xdf554b8af5c9af33,0x1700708800110b31,0xaaf1b1b554aa4100,0x4b55775c5b4b4b5c,0x10b002088001105b,0xc3e25115b4aa4100,0x81e2bafab0df1e22,0xbda0df6393ab5b36,0x3beb3b0d3b660607,0xb443b3bab7c3b47b,0xbab1df3b3b0ea3b3,0xb3b19f4b3b0e33b3,0x7beb3b3b63b63be,0x667b7b13f3b663b0,0xe50b0e50553b3b99,0x54b5b9b4b5b0e560,0xe52b2b551055100,0x75b2e560e50b5597,0xc4ca333d4c9b4c0b,0x4c995b5b4cf4caa4,0x5c1c0df5c0e4c0ea,0xcaf4c7b4c4cdb0df,0xb51e6990df4c7b4c,0x5dc0e57575065851,0xb57b551b52b5854c,0x2580057b4c7b54c7,0xf5a57b1df60e575,0xdf665651b52b005a,0x4c32b0361c0dfdb0,0xc0ea4c44b4bc8f22,0xdffb4c0ea7bfb444,0xb667b4c2b302b9b1,0x4c664b4b72f7b667,0x500b0051e7bcaf7b,0x4000e47115005588,0x754459b550b53005,0x9220094b0993544,0x2b2b5b5b0b0b4b0e,0x2b0b54943e911aa,0x33b9bdb43b3bdb50,0xe361c0e3880e3a5b,0xc333d5b1c5b3b5b2,0x1b33b335cad335c7,0x4fa4f3bdb542403c,0x4b220e38331b43ba,0xd4b4b0e3230e133,0xdfad0d3b3bcb33d,0xb33a4f35c33a4f09,0xe3cbd3f0d34b1b1,0x30031b881e3e80df,0xb1b31b330e1b80f3,0x339c1b5c30e1b3b1,0x440022000e31b31b,0xe3660e3113b8830b,0xf3bdb52351b333b0,0xc051e00e1005b331,0xf955995502e11e03,0xe12e09006565541d,0x61b61b91b91b1e01,0x1e65e05e18e099e0,0xe09903b2b02b50e0,0xf3b553b91e575250,0x1b22b41df565841d,0x53b55775561f01b0,0xb1b0e2be4f55d53b,0xb7e3b73b3b71b2b2,0xf75700f53b61f1,0x1df3bdaf3b50e3b5,0xa41df55dd41df594,0x700f1b3b2b7c41df,0x2b1b2b1b2b1b2b1b,0x1e3b6b76b73b73b7,0x711700993c96c099,0x66c0b0b116c0e091,0x3990b90b993b1df6,0x669051df99cb4e93,0x996c100171170660,0xdf6c660b0b1b1df,0xe67b0e60b60b88,0x71170880e05b115b,0x4b660b0b4aa41001,0xb64b665b0b5b0b4b,0xf2d586f9b0c3bf65,0x8f34bfb28f2d551d,0xb42d5cbd1002bab1,0xb1662ba2d38fbd35,0xdf851dfdb53b43bd,0xf751dfa53b53b680,0xdb551b53553b680d,0x75680df3b55a51df,0x1b1b51b4b530e575,0xfe44b570e5eaf5db,0x71b3b73b1b3b1b06,0xb0d71e31b351b1b5,0x5680df3b48fdb573,0xa35351e357751e3,0x51df0b0b41b003c9,0x6f555c0df45f32dc,0xb330b3e4b944b47,0x53357cbcb794bdb9,0x9b5c0dffaf0b0b0e,0x126bac55779d9d9b,0x8d9b58fec45949db,0xd9b061dfac5c61df,0xbb9550c9b550b558,0xbec70b4b530e575,0x4dd0e4cb4741e50b,0xb73b0b30e470e47,0x7c1e3577544970d7,0xb4bab54b3377fb77,0x5551f0b54b4b54b9,0xe57575bb9550c9b,0xc53b3b53b70e54b,0xb550cdb551b0e5bb,0x51b54b5357575bb3,0xdf7d0e70e50cdb0e,0x70dfa6f95357daa1,0x1226b78f0bbb4b32,0x96fdbec11f0d3bec,0xbfdd88f511f53bdd,0xf55ecdd0e51b550,0xb0e51b9d0e570e57,0xa70e50c5db77ec71,0x4b453bf4fb0c567b,0xca59586f9b0c0c3,0x550c9b550b553b9b,0xb74b530e57575bb9,0xb70e50c59b0e50b0,0xc0e3cdb9b9bdcdbd,0xbcdcdaa1df551df0,0xffbc0fdbbbdbbbf,0xcb21df0d0d061dfc,0xd7cecec4b334b7c7,0xdb23fbbbbdb7ccdc,0xbdc5db91f88f0c0c,0xbb9b5cd0b55db9bb,0xb745f551f0e57575,0x970e50c59b0e50b0,0x1b568fbb50cdb5a5,0xf5841df0c0e57575,0x1f51b51b77faf551,0x3f5c4f59b5577550,0x9b9bbb03b03ba995,0xd0d58f99ba1df38f,0x9bb9bbfb3b3b7af0,0xec4b334bc0ffbc0f,0xbb62f96f3b993bec,0xedbbbbb23f3bbb3b,0xc79c9c71bdbdb1b0,0x8f361df0cdbbbdb0,0xf01f1b78fc4fc4f1,0x1df0cdaf0c7575e0,0xbecdb776f5c4f594,0xdb1bdb1bdb1b7ec1,0x9c79c70c7db7db1b,0xd959cd59db0cdb0c,0xc541df1b0e570e5c,0xb41b1b0b5770e54,0xb9b0b1e4cb2e40b4,0x350b1b570bcb0b90,0xb330b1b0bcb90b1e,0x1b5443b51e4541b1,0x75bb9550cdb550b5,0xb551b1b535354475,0x3557755bb53b0c5d,0xb51b500fe43b4435,0x57575bb3b50cdb51,0x1b3b73b1b3b1b353,0x4345e373b0d71e37,0xbcb0b90b9b0b8e3,0xe30b9b30b50b1b57,0x31b3cb33b1b1b0b0,0x50fec9db1142403c,0xf4ec50f50f4594ec,0x1b50b1b5550f5450,0xe5bb590c5db51b57,0x74b530e575ec5dd0,0xb0b4e3434339d1e5,0xb78c7e5f70b70f73,0xe34b0e79d79db73c,0x37371e3773757750,0x70f51b5335354343,0xc5db531b551f50b,0x30e5755771e5bb59,0x90b3b0b06fe45535,0x1e350b1b570b3b0b,0x1e35bb90c9579cb7,0xbb3e435351e35775,0xcdb7cfb36e43c4e4,0xccd7c0c7c0d7ceb7,0xdbfbdbfb0dfb1e37,0xf1e3fb3db14ffbbb,0xbdb0b5e30dcd0d50,0xc0f9bdbbbdb9b0bd,0xc50cdbdb57cbcb7,0x9b0ba6f51f51f28f,0x57ec0beccb0b9b0b,0xb0bdb0b5cd0bcd1b,0xbb9b0cdb579bcb7d,0xcb75775db9bdb9b5,0x1bdb91bcd5cd5cb7,0xc0c59db9579c9c7,0xf51fa0f1bf0c9bb9,0xc571bdb7d70dfa0,0xbdb1b91b5e0f1b1b,0xc7975775db1bdb1,0xc9595bbbb99c79c7,0xbb1e40408e490c90,0x99bb3b0d3beb32e4,0x9950f1e33b993b3b,0x9bb991e3fb99fb0d,0xa54b1e3fb2e314f9,0x5551f0b54b5b9b4b,0x756a0df9b556bf9b,0x2b54a4555b0e575,0xfd0f457d4fbd0f50,0x5454a57d457d9b4b,0xb550b557d9be61df,0x56a0df9b55271df9,0x50b0b75b530e5757,0x343470e55bf59b0e,0xbcb0b9b0b9b0b6e,0xe30b9b30b50b1b57,0x31b35b35b1b1b0b0,0xb51f51b53354340e,0x1df55c531b551f50,0x5771e56a0df59b37,0x9b0b04fe4553531e,0xb1b570bcb0b9b0b,0xbfd0f579bcb71e35,0x57751e356a0df9b7,0x5cbd4334335351e3,0xb33552d2dbd5532d,0x4711792b2b91b111,0x353532d2dbd55433,0x1100e3734b0e31b,0xe43003471170880,0x5b335cbd31b55400,0x1100e353532d373,0xe43003471170880,0x34b3933995443400,0x2b02ba2b2b0e3939,0x71df9909b9c0fbb0,0xfb0e2bd21df6b6b8,0x8fc0ffbc0f9bb9bb,0x2b2c2c771df7b7b9,0xbb3b3cf2f9bf2b99,0xbb2b2b9bbabf3c3b,0x900e2b8bf6b6bfb,0xb0bb9a9c0ffbbbbb,0x2b6b270dffb7bfbf,0xb2b2b92b2bbb2b6b,0xc2b7b2ba8f2b92b3,0xb99fb6be3f99bbf2,0x3b3c996b7b6bcbf6,0xfb97b97b3c93b9bb,0x110bb9fb9081df,0xb411410017117088,0xb1c335b336630b30,0x7088001100e31b35,0x3413b14431001711,0x3b0e36633b33b300,0x5b554b2d67b4d1e3,0x7560e560b54b5b05,0x1f9b4b1e52d4b0e5,0x5d380df9d1c1c3]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w23,w6,w0,w4,w1,w2,w61,w3],[w23,w6,w0,w40,w1,w2,w5,w3],[w23,w6,w0,w1,w2,w10,w5,w3],[w23,w6,w0,w1,w2,w5,w8,w3],[w23,w6,w0,w1,w10,w5,w3],[w23,w13,w0,w4,w1,w2,w5],[w23,w0,w4,w11,w1,w2,w5,w3],[w23,w0,w4,w9,w1,w2,w5],[w23,w0,w4,w1,w18,w2,w5],[w23,w0,w4,w1,w2,w61,w3],[w23,w0,w40,w1,w2,w5,w3],[w23,w0,w1,w2,w10,w5,w3],[w23,w0,w1,w2,w5,w8,w3],[w126,w6,w0,w4,w1,w2,w5],[w126,w6,w0,w4,w1,w2,w5,w3],[w126,w0,w4,w1,w2,w5],[w92,w0,w4,w1,w2,w5,w3],[w252,w0,w4,w1,w2,w5,w3],[w81,w44,w0,w4,w1,w2,w3],[w81,w13,w0,w4,w1,w2,w3],[w81,w0,w4,w9,w1,w2,w3],[w81,w0,w4,w1,w2,w3],[w34,w24,w0,w4,w1,w2,w5,w3],[w34,w24,w0,w4,w1,w2,w3],[w34,w6,w0,w4,w1,w2,w5,w3],[w34,w6,w0,w4,w1,w2,w3],[w34,w0,w4,w11,w1,w2,w5,w3],[w34,w0,w4,w11,w1,w2,w3],[w34,w0,w4,w1,w2,w3],[w45,w24,w0,w4,w1,w2,w5,w3],[w45,w6,w0,w4,w1,w2,w5,w3],[w45,w0,w4,w11,w1,w2,w5,w3],[w45,w0,w4,w1,w2,w5,w3],[w256,w0,w4,w1,w2,w5,w3],[w24,w6,w0,w1,w2,w5,w8,w3],[w24,w6,w0,w1,w10,w5,w3],[w24,w0,w4,w21,w2,w5,w3],[w24,w0,w4,w1,w2,w7,w5,w3],[w24,w0,w4,w1,w2,w200,w3],[w24,w0,w4,w1,w2,w61,w3],[w24,w0,w131,w1,w2,w5,w3],[w24,w0,w40,w1,w2,w5,w3],[w24,w0,w1,w75,w2,w5,w3],[w24,w0,w1,w2,w10,w5,w3],[w24,w0,w1,w2,w5,w8,w3],[w257,w0,w4,w1,w2,w5,w3],[w258,w0,w4,w1,w2,w5,w3],[w259,w0,w4,w1,w2,w5,w3],[w260,w0,w4,w1,w2,w5,w3],[w261,w0,w4,w1,w2,w5,w3],[w164,w0,w4,w1,w2,w5,w3],[w44,w0,w4,w1,w2,w7,w5],[w44,w0,w4,w1,w2,w362,w3],[w44,w0,w183,w1,w2,w5,w3],[w44,w0,w1,w2,w10,w5,w3],[w44,w0,w1,w2,w5,w8,w3],[w30,w0,w4,w1,w18,w2,w7,w5],[w30,w0,w4,w1,w2,w140,w5,w3],[w30,w0,w1,w18,w2,w5,w8,w3],[w30,w0,w1,w2,w7,w8,w3],[w165,w0,w4,w9,w1,w2,w5,w3],[w165,w0,w4,w1,w2,w5,w3],[w267,w0,w4,w1,w2,w5,w3],[w268,w0,w4,w1,w2,w5,w3],[w102,w0,w4,w1,w2,w5,w3],[w269,w0,w4,w1,w2,w5,w3],[w93,w0,w4,w1,w2,w5,w3],[w270,w6,w0,w4,w1,w2,w5,w3],[w26,w6,w0,w4,w1,w2,w7,w5],[w26,w6,w0,w1,w2,w5,w8,w3],[w26,w6,w0,w1,w10,w5,w3],[w26,w0,w4,w1,w2,w7,w5],[w26,w0,w4,w1,w2,w201,w3],[w26,w0,w4,w1,w2,w61,w3],[w26,w0,w4,w1,w94,w5,w3],[w26,w0,w184,w1,w2,w5,w3],[w26,w0,w40,w1,w2,w5,w3],[w26,w0,w1,w2,w108,w5,w3],[w26,w0,w1,w2,w10,w5,w3],[w26,w0,w1,w2,w5,w8,w3],[w6,w83,w0,w4,w1,w2,w5,w3],[w6,w13,w0,w4,w1,w2,w7,w5],[w6,w13,w0,w1,w2,w5,w8,w3],[w6,w13,w0,w1,w10,w5,w3],[w6,w0,w295,w4,w1,w2,w5,w3],[w6,w0,w4,w11,w1,w7,w5,w3],[w6,w0,w4,w11,w1,w61,w3],[w6,w0,w4,w21,w2,w5,w3],[w6,w0,w4,w31,w1,w2,w7,w3],[w6,w0,w4,w9,w1,w2,w7,w5],[w6,w0,w4,w1,w18,w2,w7,w5],[w6,w0,w4,w1,w2,w5,w87,w3],[w6,w0,w4,w1,w94,w5,w3],[w6,w0,w4,w1,w199,w5,w3],[w6,w0,w4,w1,w5,w142,w3],[w6,w0,w40,w11,w1,w5,w3],[w6,w0,w11,w1,w75,w5,w3],[w6,w0,w11,w1,w10,w5,w3],[w6,w0,w11,w1,w5,w8,w3],[w6,w0,w9,w1,w2,w5,w8,w3],[w6,w0,w9,w1,w10,w5,w3],[w6,w0,w1,w18,w10,w5,w3],[w6,w0,w1,w2,w7,w8,w3],[w54,w39,w4,w1,w2,w5,w3],[w54,w0,w4,w31,w1,w2,w5,w3],[w54,w0,w4,w9,w1,w2,w5],[w54,w0,w1,w2,w10,w5,w3],[w54,w0,w1,w2,w5,w8,w3],[w46,w0,w4,w1,w2,w363,w3],[w46,w0,w185,w1,w2,w5,w3],[w46,w0,w1,w2,w10,w5,w3],[w46,w0,w1,w2,w5,w8,w3],[w46,w0,w1,w10,w5,w3],[w271,w0,w4,w1,w2,w5,w3],[w272,w0,w4,w1,w2,w5,w3],[w72,w13,w4,w1,w2,w5,w3],[w72,w0,w4,w31,w1,w2,w3],[w72,w0,w4,w9,w1,w2,w5,w3],[w273,w0,w4,w1,w2,w5,w3],[w171,w50,w0,w4,w1,w5,w3],[w171,w0,w4,w1,w2,w5,w3],[w274,w0,w4,w1,w2,w5,w3],[w50,w0,w4,w1,w18,w5,w3],[w278,w28,w4,w1,w2,w5,w3],[w280,w0,w4,w1,w2,w5,w3],[w127,w28,w4,w1,w2,w5,w3],[w127,w0,w4,w1,w2,w5,w3],[w281,w0,w4,w1,w2,w5,w3],[w28,w39,w4,w1,w2,w5,w3],[w28,w13,w4,w1,w2,w5,w3],[w28,w0,w4,w1,w2,w7,w5,w3],[w28,w0,w1,w2,w10,w5,w3],[w28,w0,w1,w2,w5,w8,w3],[w28,w4,w1,w2,w7,w5,w3],[w28,w1,w2,w10,w5,w3],[w28,w1,w2,w5,w8,w3],[w128,w0,w4,w1,w2,w5,w3],[w128,w4,w9,w1,w2,w5,w3],[w128,w4,w1,w2,w5,w3],[w172,w0,w4,w1,w2,w5,w3],[w172,w4,w1,w2,w5,w3],[w283,w0,w4,w1,w2,w5,w3],[w284,w0,w4,w1,w2,w5,w3],[w129,w0,w4,w9,w1,w2,w5],[w39,w0,w4,w21,w2,w5,w3],[w286,w0,w4,w1,w2,w5,w3],[w287,w0,w4,w1,w2,w5,w3],[w289,w0,w4,w1,w2,w5,w3],[w13,w0,w4,w11,w1,w2,w7,w5],[w13,w0,w4,w21,w2,w5,w3],[w13,w0,w4,w187,w2,w5,w3],[w13,w0,w4,w136,w1,w2,w5],[w13,w0,w4,w31,w1,w2,w7],[w13,w0,w4,w1,w2,w140,w5],[w13,w0,w4,w1,w2,w141,w5],[w13,w0,w11,w1,w2,w5,w8,w3],[w13,w0,w9,w1,w2,w10,w5],[w13,w0,w9,w1,w2,w5,w8],[w13,w0,w1,w2,w7,w8],[w0,w174,w4,w1,w18,w2,w5],[w0,w175,w4,w1,w2,w5,w3],[w0,w176,w1,w2,w8,w3],[w0,w291,w4,w1,w2,w5,w3],[w0,w177,w1,w2,w5,w3],[w0,w178,w4,w1,w2,w5,w3],[w0,w84,w4,w1,w18,w2,w5],[w0,w84,w4,w1,w2,w7,w5],[w0,w84,w1,w2,w10,w5,w3],[w0,w84,w1,w2,w5,w8,w3],[w0,w297,w4,w1,w2,w5,w3],[w0,w298,w4,w1,w2,w5,w3],[w0,w299,w4,w1,w2,w5,w3],[w0,w38,w4,w1,w2,w7,w5,w3],[w0,w38,w4,w1,w2,w202,w3],[w0,w38,w132,w1,w2,w5,w3],[w0,w38,w1,w2,w10,w5,w3],[w0,w38,w1,w2,w5,w8,w3],[w0,w38,w1,w10,w5,w3],[w0,w302,w4,w1,w2,w5,w3],[w0,w304,w4,w1,w2,w5,w3],[w0,w73,w4,w1,w2,w7,w5],[w0,w73,w1,w2,w10,w5,w3],[w0,w73,w1,w2,w5,w8,w3],[w0,w4,w37,w11,w1,w2,w7,w5],[w0,w4,w37,w1,w2,w7,w5],[w0,w4,w37,w1,w109,w5,w3],[w0,w4,w11,w1,w18,w2,w7,w5],[w0,w4,w134,w31,w2,w5,w3],[w0,w4,w321,w1,w2,w5,w3],[w0,w4,w322,w1,w2,w5,w3],[w0,w4,w104,w9,w2,w5,w3],[w0,w4,w104,w1,w2,w7,w3],[w0,w4,w323,w1,w2,w5,w3],[w0,w4,w324,w21,w2,w5,w3],[w0,w4,w325,w1,w2,w5,w3],[w0,w4,w135,w21,w2,w5,w3],[w0,w4,w135,w1,w2,w5,w3],[w0,w4,w105,w1,w2,w5,w3],[w0,w4,w105,w2,w5,w3],[w0,w4,w21,w31,w2,w5,w3],[w0,w4,w21,w9,w2,w5,w3],[w0,w4,w21,w1,w2,w7,w5,w3],[w0,w4,w21,w2,w7,w5,w3],[w0,w4,w21,w2,w5,w3],[w0,w4,w187,w2,w5,w3],[w0,w4,w326,w2,w5,w3],[w0,w4,w31,w1,w18,w2,w7],[w0,w4,w327,w1,w2,w5,w3],[w0,w4,w329,w1,w2,w5,w3],[w0,w4,w9,w1,w55,w2,w3],[w0,w4,w9,w1,w193,w2,w5],[w0,w4,w9,w1,w2,w109,w7,w5],[w0,w4,w1,w188,w2,w5,w3],[w0,w4,w1,w55,w2,w3],[w0,w4,w1,w332,w2,w5,w3],[w0,w4,w1,w333,w2,w5,w3],[w0,w4,w1,w334,w2,w5,w3],[w0,w4,w1,w86,w2,w5,w3],[w0,w4,w1,w335,w2,w5,w3],[w0,w4,w1,w336,w2,w5,w3],[w0,w4,w1,w191,w2,w5,w3],[w0,w4,w1,w347,w2,w5,w3],[w0,w4,w1,w349,w2,w5,w3],[w0,w4,w1,w18,w94,w5],[w0,w4,w1,w2,w352,w5,w3],[w0,w4,w1,w2,w195,w7,w5],[w0,w4,w1,w2,w355,w5,w3],[w0,w4,w1,w2,w141,w7,w5],[w0,w4,w1,w2,w358,w5],[w0,w4,w1,w2,w107,w7,w5],[w0,w37,w1,w343,w2,w5,w3],[w0,w37,w1,w75,w2,w5,w3],[w0,w37,w1,w2,w108,w5,w3],[w0,w37,w1,w2,w10,w5,w3],[w0,w37,w1,w2,w5,w8,w3],[w0,w11,w1,w2,w7,w8,w3],[w0,w21,w2,w10,w5,w3],[w0,w21,w2,w5,w8,w3],[w0,w9,w1,w2,w7,w8],[w0,w1,w18,w2,w7,w8],[w0,w1,w2,w107,w10,w5],[w0,w1,w196,w10,w5,w3],[w0,w1,w198,w10,w5,w3],[w64,w4,w11,w2,w5,w3],[w64,w4,w9,w2,w5,w3],[w64,w4,w1,w2,w7,w5,w3],[w64,w1,w2,w10,w5,w3],[w64,w1,w2,w5,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 244) (nx := stop_x_6) (decHints stop_P 8207 [0xd668bd554b2dbdab,0x1df500585d5545fb,0x38f355655fafbdb4,0x7b4b771df7b4b2d9,0x2271b2b2b0665d7b,0x655bd99bd5d003b7,0xfbdc41df5da41df6,0x1a0df1a0df656576,0x2d0e5d2d5d771b1b,0xb65b0b115b51015b,0x570b60e0b3311cb5,0xb4b0b9b0b4b50b0b,0x7b112219b4b1b1b0,0xb50e15b1e25531f6,0xf70b70b338370e15,0x4b4b0e75c6771c92,0x5b0074b0e74b5577,0x50b55335005b50e0,0x56557564b0e56556,0xb7adcdca0b3b3b0b,0x552daa2d59957cbc,0x779b9b0e2dbd0b0b,0x9b8800b8802d2d55,0x55bd99bd50057227,0xb0b661a0df1a0df,0x7b55779b9b2d7b66,0x5d0065722708802d,0xd55bdaabd60062b5,0xd6656566771b1b65,0x9d224b93302d0e62,0x4aa4ba444b2b002b,0x7b4b7b0e4bfbaa4b,0x57b2e4b667b4b1e6,0xb55bd9b550b555b3,0xb7452d45575752d9,0xb2d55bd59b0e50b0,0xd5cbd55b3552d759,0x53359e3bd5b53542,0xbcb0b9b0b9b0b1e4,0x9bcb71e450b1b570,0x753e452d9bbd2d57,0x5588500b0055e457,0x100145a455700500,0x581df59b550b571b,0x1df5b54b575bb0df,0x88500b005fc0df48,0x354000e470050055,0x44754459b550b535,0xb4b5b9b4ba0b4b35,0x9b0b0b781df9b1e0,0x5b0b70b70b70ba4f,0x6e34349b5b770b0b,0xb70bcb0b9b0b9b0b,0xe30b9b30b70b1b0,0xe31b35b35b1b1b0b,0x6c70b7c0b2e34340,0xb0e75c79b5c735b7,0x7371e37732e70e35,0xb0b9b0b9b0b04fe4,0xb71e370b1b0b70bc,0xf9b881dfa4f779bc,0xa5e31e71e39b37a4,0x81df58d4fb95f26b,0xb59ba81dfa58d9bb,0x75ec9b55b8f9b550,0x550b0b70b4b530e5,0xd4fb95f1002b14a4,0xd458d9bdbf95f458,0x8d9bc81df5454a58,0xb55291df9b550b55,0xb74b530e57575ec9,0x70e5ebf59b0e50b0,0xfecfb95f14a403c,0xf4ec50f4550f4ec5,0x1b571b50b1b55450,0xe5ec59b391df5ec5,0x74b530e575ec5dd0,0x9b0b9b0b04fe40e5,0x1e350b1b570bcb0b,0x9b491dfec579bcb7,0x5351e357751e35ec,0x91dfc7f5cc91df33,0xcd91df15b31554ba,0xf554bb91dfc7f1c5,0x5c1cf12310cf380d,0x708800b110b5531f,0xf1c554aa41001711,0xb4b5c2cf0b0b790d,0xb55b4b55779b5b4,0xaa54557500558850,0xb4b550b0b5b54455,0xf2bdbf96b224b5b9,0x6b58f8d35f6b691d,0x220e56b2c2c871df,0xf55db95500f6b575,0xb25250cf565ebf95,0xcc21b5500f6b0e56,0xb3c20b010b8d6b72,0xb990b0b2e1000b0,0xf0b60b091dffbf0b,0xa822c2210b11991d,0xb6f26b35b4a45ab4,0x5aa55dc9b550b552,0xa91df5ab548d0e57,0xd8d9b8d550b0b70b,0x75aa55dc9b550b58,0xb91df5ab5ec8d0e5,0xd8d9b8d550b0b70b,0xdcdc1e5750250b58,0xc91df585b8f95f55,0xb59b6b550b0b20b,0x95f55dc91e575225,0x20bd91df585291df,0x2525259b6b550b0b,0x1df95f55dc91e53b,0x522570e21cf58539,0xf20e525258d2520e,0x491dfa0f55aa5500,0x25522570e22cf585,0xa8d40e6b35f228d2,0xea6b6b44b81df0e,0x334b791df6b591df,0x8db6f3e26b226b4b,0x20b00b800b0b6b6b,0xb5b11540ba41001,0xb0b0e22c220b0b2,0x120b0e10b0b00b80,0x20b5b11540ba4100,0x225b0b4b0e0b220b,0x708800b110b4e22c,0x6c5b1154aa410017,0x1c9d9d775c7cbcb7,0xb800b0b5b74b7dd,0x40b110b4100120b0,0x220b0b20b5b330b4,0x12110b00b804422c,0x220b1e32e40b4100,0xb20e42233440b40b,0x410014408800b110,0xfb7cb477c1e32e47,0x4473344744dd4477,0xb1c5ba5b5baeb5b3,0xea5b1a1a1481df5,0xb5b5c5a0dfeb1c5b,0xe4bc6f4b5c5b9b5,0xe0b4b5b4b3a0df1c,0xb70baa0b0bdc9b1,0xb0b5b0b44b0b70b7,0xb4b5b9b5b9b4b770,0xb70b70b70b09b0e0,0x1df4b0b0bdc4b0b0,0x9b4b770b0b5b0b78,0x5771b74b5b9b5b,0x77681df6b70e0775,0xb6b7881dfa0f70ea,0xb3a0df6b9b71b771,0xb6b4b17f5a0df6b6,0xa4b4581df004b6b4,0xb4b0ea4b4b444b0e,0xdf6b6b4b4b981df6,0x4b9b9bc1f6b4ba90,0xcf65b6b0e4bc6f4b,0xb664b2c1310b3b23,0xd3cf43f2beb3b394,0xb4eb66b6f3b3b0d0,0xbaafb446bab6bab6,0xb4b33eb3c6f4bebf,0x42f221eeb3b0d0d3,0x3b42feb17f3cfb5f,0x7110b7c142f30f3b,0xb804436c0b7c133,0x2e40b450057110b0,0x40b40bcb9b0b1331,0xbcb439b441b1b334,0x450054408800b110,0xb7cb477c13312e47,0x344743fb4dd4477f,0xb0b00b805534473,0xb4004400470b0e0,0x1b9bac1b1b555b33,0xe00b0b00b8055cb,0x100140ba4500570b,0xb4a1df1b1b550b0b,0xb3d0df3a1dfcb1b9,0x45508800b70e070,0xb73b75b337400440,0xb9c7553b3b73b773,0xe508800b70e070,0xcb776c10014aa450,0xbb0dfc8f7dd779c7,0x2d0df4cf9c79c755,0xbbd55002b0b15464,0xf994c63bd34b42df,0xf4b7d5b8a1df5cd0,0xbf94c637d7a1dfd0,0x8f7b4b7d181df2b4,0xe57a1df5d7b4b7b9,0xe41df5d5752561b0,0x5d55bfd0f55db955,0xd60e5d41df5d51b5,0x5b5dd0f7d5d77555,0xb4c5b1c5ba5b5ba6,0xd0f5b0ea5b5b0ea5,0xe4bd8f4b5c5b5b5c,0x50b565b665b5b1c0,0xe57575aa55dc9b5,0xb4b55381df5b544b,0x55dc9b550b54b5b9,0x52d537d0e57575aa,0xb00b0b7d7d9b7d5,0x5b0e0b08f1b0b00b,0xb1b65b65b64b0b0b,0xe575750650b565b1,0x55b56bf4b55dc4b1,0x56650b54b5b9b4b5,0xdfd0f55dc91e5752,0x9b7b1e50b77b5271,0x60e575251b57bd0f,0x371df4b55dc9553b,0xb565b4b655b555b5,0x55f41df60e575251,0x51b5657bfa0f55aa,0x224b0e6d0f7d6566,0x444b0ea4b47b4b9d,0x281dffb4b0ea4b4b,0x4bd8f4b4b3e64b4b,0x47d5cd0fa5357b0e,0xdba1dfd0f50b15b3,0x14c33b3ab3b835b7,0x3b0334b3be8fdb19,0xf2b3b4c94b3a8f83,0xe1b2b0e1b051b5e8,0x1b91b2b001b72273,0x2b1b2b1b2b2b1bdb,0x6b6b1b1b2b2b1b1b,0x3c00dbdb2b2b3b2b,0x94f1c3bacad14c90,0x3b52f8f26bdbf6f5,0xe53b55ac90e51b5,0x51b594f11f0e5ac7,0xb5db77c80df71b0e,0xf11f5975dd11f55d,0x2e11e03c00b0e011,0xb2bf90b0b990b0b0,0x9f0010e00b160b60,0xb4acadc700109000,0x5c821620c7b34b4a,0x3ab3abe7f1cf4f5b,0x3f15cf237ff6f73f,0x393ab35b6837f210,0xab80f6607b2c0df6,0xdfab8a1df43bfab,0x51084f02b0b1dfa8,0xb0e0b00b000b0e09,0x22020e0900100b25,0x77407220072e01b0,0x2b0010e0226744,0x2003c0e066500209,0x25b5b07c4486f942,0x21e02b1e03c90102,0x552252500502200e,0xe51b1e56b20e52b,0x6b552b52b722c21b,0x1e520e52553b75dd,0x22520e500f22e522,0x52525252571e2525,0x1e520e50011f2252,0x22520e500f20e522,0x52525250071e2525,0xb22b22b2211f2252,0x6b96f11fd7f226b2,0x2b222bbbf6b9bf6b,0x293b92996b22c26b,0x6b11ff8f0e20e2b2,0x8b4b63fdc1df4b6b,0xf2b4b3cbf83abf7f,0x5225cf6b7b7b2c83,0xb2b72b2e76b1e757,0xb6b72cc26b744f71,0x2237f7976b000e76,0x37f6b276b6276b76,0x580e5005d37f6b6b,0x255880e54b0df61e,0x6557255651b51b52,0xc0df2c0df6006565,0x3b56f0d0db6f0e62,0x438f0eab0b1df43b,0x1dffbabf0ea7bfb4,0x37b3d8f4b7a1df08,0xe8f3b663b6d6d4b3,0xc7b07b5cf7bf8f7b,0xb7b63bbb3b6084f3,0xb00b07b7b99667,0xb0110b0ba0b0b2b,0xe0b90b000b2000b,0xbac49cb991b1b5b,0x1b003ccb0b10f4a4,0xc0e38cb0e12111e2,0xc1e20022cb1e2cb8,0x1b1e2008c3e2622,0x2268859aa1b5e02b,0x2e02261b91b3e01b,0x2b2c222c1e0901b,0x944c51df0ea942b0,0x1e900224b334b9aa,0xe97b3e07b2c4b4b,0xaa55dc3b551b51b5,0xb2d59543b0e57575,0xb3b55db53b1b1b51,0x3b3b070df553b753,0x1e5757502b51b585,0x585a51dfdb55dc3b,0x552b52b1b1b51b7b,0x5807b553b753b2b,0x5aa553b2b0e57525,0x51b1b5600548fdb5,0x565652b557751b1b,0x226b0332b3b2b656,0x51df0ea3b42b2b6b,0xb571df0ea2b2b448,0x2b2b4b304b671df2,0xb61e2b60e3b66b6b,0xb52b2b3b7b2b64b4,0xb3b2b757501b51b2,0xd565eafdb5db3b52,0xb2b1b2b1b71b2b75,0xb1b2b1b1b2b1b2b1,0x76b73b72b72b72b1,0xdb2e2b3b1e2b6b76,0x7110b00b80333b66,0xb30b440e30b45005,0xb804433cb0e31b1,0x2e40b450057110b0,0xb40b1b0bcb60b1e3,0x30cb0e41b1b33440,0xb1e3110b0b8030,0x1b30b430b4000b20,0x1b0e3cbcb336331b,0xaa110e4cbaa440e3,0x31e24470f43b2233,0x70b7c0b442422443,0x38ccb20b3b5b3371,0x131e41e02110b3e0,0x4003344000b20031,0x50e11e50032240e0,0x3b9552b2b5571f1b,0x53544553b3547115,0xb50e1551e35532e,0x5455711500558850,0x3535533553544553,0x15005588500b1153,0x535350e40050e471,0x45457447d5fb551b,0x530e54554541e534,0xb52b5171f51b510e,0xb35417153353b592,0x90b00b0b0e354553,0xb7110b000b0b3c,0x9251df0b60b90b70,0x91b1b330b0b90b0b,0x11400b800b0b9cb9,0x95b330b411450054,0xb0b6c0b970b70b0b,0xb00b600b0b991b1,0x1df0b90b7000b711,0xb0bac0df0b660b15,0x6cb67b1b1b0b0b60,0x500b800b0b62b1df,0x5b0b40ba45005711,0xb1b1b0b5b0b4b0b6,0xb800b0b65b65b64,0xb40ba4500571150,0xb6c70b70b0b65b11,0xb61c67b1b1b0b60,0xa0b0b2b00b0b00b0,0xb0b3c90b0330b0b,0xb60b117000b1e100,0xb11991b1b441df0,0xb0b3b0b8030b030,0xb1e100b600b33,0xb1b11241df0b90b7,0x66cf1b1b110e67b1,0xb10b35b4a40b6c4,0x5001b07b03c66cf1,0x9aa1b5e02b01b0e2,0x6e0cc01b1e26881b,0xe02061b61b91b91b,0x2b002b6b226b0090,0x6b4b334b9aa94aa4,0x6b667b6e90096b22,0x6c0b6c0b0e97b3e0,0x600e62b1df051df9,0x71e67b9660603c7b,0x706076f6f9f6f171,0x1e693e60d2f8d0df,0x91b91b5e0cc01e29,0x5e21e022e061b61b,0x2c222c1e62e09ce0,0x20027b667b6e9009,0x92627b29292929,0x91e0606009009009,0xb3e099661e9667b,0xb110b40ba41e0211,0x90b1e020b20b1e05,0xe09005b0b60b90b,0x202065b7270b6c0b,0x7972002270e24b2e,0x65b0e270e272e24b,0xb90b1e020b20b1e0,0x8e099e05b0b60b90,0xb3e05b665b5e05e2,0x1e01e31e41e02110,0x1e31e41e020b20b,0xe41e020b20b2e040,0xe31e48e049e01e31,0xe0800b0e01e45e01,0xb5aa0b41e02110b1,0x91e00b25b330b40,0x2110b1e0800b1e02,0x31440b0baa0b41e0,0xb3020e091e00b215,0x30e1330e13220e3c,0x3b5bcbcb5b5b0e32,0xb1b1b1e35c9c5ccb,0xc90b010b3cb339cc,0xb70b20b000b0b3,0x10b132f0b60b1170,0x9cb991b1b0b110b1,0x40047110b00b8055,0xb0b9b5b000b4004,0xb1b1b0bab0bab557,0xb800b0bcb1b9ba,0x110b411450054114,0xb6c70b70b0b9b5b,0xe00e9bab1b1b0b6c,0x1e02110b1e0800b0,0x5b530b40b5aa0b4,0x9000b60b9000b20,0x5af4c5b001e2020e,0x3b1b3d6f31f3b891,0xb20b00b6010b1b3,0x341df0b90b7000b7,0xb1b10b110b10b0e1,0x7cf1b1b6cb0e67b1,0x70b20b00b600b0b6,0x5b0b4b0b90b7000b,0xb0b0b5b0b0b4b0b6,0x1b1b65b65b64b1b1,0x31131315c5b3365b,0x6c0e35c8c3633131,0x34baa0e38c1e31b3,0x7c334c4b1c4b33ac,0x3bcc2f338381e3bc,0xe01004e363b333b3,0x633133166435b410,0xe381c335b3635b6,0xb10e010b0e00e0b,0xb0b4b10b5b10b64b,0xe3865b64b65b1b1,0xaf833b6af24c224b,0x2b0e22b88d6f33f3,0xdf9c88228c0e26b,0x881e6b2b8c6b2b09,0x866090df8c881b1b,0x33e80df885c8c6b8,0x24b224b2b22b8b2b,0xb6b2b4b4b2b88332,0x884b4b7b6b881e36,0x4b0e384bd4f84b7b,0x8f4bb7f4c4bebc6f,0x3ba4b3caf4c4b7bd,0xe8f3beb3beb3e83a,0x3ab7cab3b33b7b3b,0xbab3eb7b7bd6f1e8,0x4f2e83ab7b31e83a,0x5c5c0e388590df82,0x340e043315b5b1,0xc8c3b5b3b5b5b0e3,0x338c435b4336c5b5,0x69c3d6cb66063060,0x551170887b8000e,0x67b3e610014aa450,0x4c668b1df66c1b1b,0x403e41e39e2b1e46,0x6b996b32e42b0e40,0x2b2e31e2b1e31e2b,0x117088000b00b1e3,0x33bdb55400440047,0xb008fe2b553735b3,0x6b2e2b02ba0e2b02,0xe91e6b3b993b6b99,0xb9ab1df3b97b97b1,0x7117088003033b93,0xe366100143345005,0x115513833bb1df1,0x3b5655335005b10e,0xa113360e57564b55,0x5b1a1a14c5b1c5ba,0xb5b65b5b3bdb5baa,0x3b4b773b3b19f0e3,0x71e2b080865b6655,0xadb2b002b5005722,0x3b2b552b67755dba,0x2b2b032b36db2b2b,0x444b7b004b6b224b,0x4b0e2baa2b4aa3ba,0x3b2b67b4b62b666b,0xb152b2b3b3b19f4b,0x5540040055885010,0x5b5533554450e154,0x53b753b3b55041df,0x1150055885010b15,0x555b54455aa54557,0x85010b154b5b4b4b,0x5aa5455700500558,0xd9d555b50e155445,0x5ab4a89d1c59d75d,0x5229f22bdb35b4a4,0xb0e51b7751b1b53b,0x3b0e57575aa55dc3,0xb55db53b8af5ab54,0x21b53b3b53b753b3,0x1e5752502551b225,0x585731dfdb55dc3b,0x753b2b552b52b9af,0x5522522502053b,0xfdb55aa553b20e52,0x255225aaf585831d,0x2b2b3b225252525,0xb2b6b206b2b2b0e2,0x2b2b4466f0ea3b42,0xba31df2b931df0ea,0x220e3b26b6b4b334,0x2b2b3b29f0e20e2b,0x21b71e275021b2b5,0xb2b1b2b1b2b1b2b2,0x3b52b3b2b75252b1,0xdf5ad5631dfdb5db,0x2b272727271e2b31,0xdb22b22b23b2b2b2,0x88010b10b3bdb3b,0x9c774aa450057115,0xb10b4b5b774b4b5c,0x1450054114088010,0x73735b333bdb3741,0x14c5b1c5baa110e3,0xb3bdb5b0ea5b1a1a,0x3b39f3b3b5b3b5b5,0x5b4b3b773b4b773b,0x578871e2b28283b,0xe7dbaadb2b002b50,0xb2b2b3b2b772b3b1,0x334b2b2b232b3dbd,0xaa2b4aa44c004b6b,0x7f2b4b3b6b4b0e2b,0x3b3b39f4b3b2b3b4,0x636d31f5c85f2b2b,0xf5b24b6d2269227f,0xba5ba1b1b36f1c15,0x9f4b5c5b5b5c85f5,0xea260f5b65b4b4b6,0x21c4b665b0ea5b20,0x4b277265b6625b5b,0xb31f68222af27272,0x76c06066393235b7,0xa02290e20207094b,0x5b72270022aa20a0,0x35b7210b10b94b22,0x33450051e3228080,0xc10b10b332322324,0x1e47767808036c77,0x3344771e31e45005,0x22008834b77c1134,0x1e31122030303233,0x883eb33233244002,0xe30d44aa44364466,0xb1534364430d660,0xe5050858031b1b51,0x4711544fb0df5fb0,0xb53445735354000e,0x203c7209cb10b10,0x7f270e00e27290e2,0xe2722c11df767227,0x79780800b0b14140,0x7411450050b0b997,0xb10bcb779775b33,0x727b2e20206cb721,0x2e2b11df79720022,0x1560c1df0e270e27,0xb1e2808065b7210b,0x72e24aa450052724,0xcb0b10b1565b2272,0x67b0e7667808070b,0x21124aa450050b0b,0x68cf6767cb7cb2e7,0xb0b70bcb0b60b60b,0xb60b6c0b6c0b70b1,0x67b6671e67766760,0x676767cb7cb2e74e,0x3e11e69cf6676767,0xe291e20203c720,0x270e00e2aa20a20a,0xf22a11df7671177f,0x7b0e2020885e1949,0xe3272110320301e2,0x22111af797200220,0x35b47247b03c659f,0x10b70659f49f1717,0x3c7b600e67cf10b,0xdf27271e67b96606,0x2f4c0df7060760c1,0x1e11e091e693e605,0x5e28e099e05e11e0,0x20b20b1e01e65e0,0x5b0b60b90b90b1e,0x665b5e05e2ae099e,0xe41e020b20b1e05b,0xe31e48e049e01e31,0xc3b90df4b1e45e01,0xfb3f4ba4ba338389,0x1e360e366390e331,0xe3233a321e31c4b,0x1b1b6c71b710b10b,0xabab7ab77ab78080,0x55b0074004400455,0xb0b141477ab77ab5,0x9b7c7c779b780800,0x17411450050b0b9b,0x1b7c7cb77cb775b1,0x74d7fb4d734b74d7,0x77543340e34b7733,0x270e371e3770e375,0xe232332200cb3eb,0x31312234b3323233,0xf7b2320e3833221,0xb8c236122366926,0x808020226cb22151,0x2063020327b2287b,0x124aa45005628c2e,0xb7c1b655f2210201,0xb1b51e471b7c77c1,0xe47fb0d71e31b351,0x35c9ffbac1df6d53,0x55e41e357751e41e,0x808031b10b10b353,0x37070735b335c99f,0x3553ac5540044004,0x34b38c10b10b4c23,0x23220300e3228080,0x3011243734435005,0x800b504041e32310,0xc7cac59b0e505085,0x5b53541145517157,0x85800b500b0571b,0x1dfcb0df59b0e505,0x5a4551715cb0dfcc,0x21d0df6c1df21154,0x280800b0b10b156c,0x4aa45005121224b2,0xb14144b5b220b0b,0x1735b335c8c80803,0x1030b4114500517,0xdc1df778080cbcb1,0x17713134ddd4d0df,0x10b1515314aa4100,0xab0e505085801b1b,0x50e15455750404ab,0x455ab55b50e1554,0xb0e505085800b504,0x145517157c7cab59,0xe1b1e21e05b11541,0x9e01b4e01e1b1e01,0xe1b01b01e21e01e2,0x9935b10b10b1e01,0x9050537141433808,0x669c5b65b3741143,0x67b965b5b3c5b6aa,0x5b5b03394b7765b6,0xb5b0ea5b0a0a0660,0x380809930b141465,0x30b4114050517173,0x65b5baa660b0b65b,0x5b03394b65b667b9,0xbaa5b0a0a06605b0,0xe1b1e01e21e065b5,0x28e01b9e031b1b31,0x31b1b35e031e231e,0xb2b0aa6611b11b0e,0x5b667b962b5b02b5,0xb01b3394b16c15b6,0xa5b0a1b0a01b6601,0x71b51b1b565b5b0e,0xb54b0e5025751b1b,0x4b5b554b4b1e5254,0x251b1b257251b1b5,0x1e52585f590e5625,0x1b57b85f5585f252,0x20e5751b1b71b51b,0x5b4b63e5254b5952,0x51b1b257251b1b56,0x25a0f5a5b9f20e52,0x4b685f85f25520e5,0x4b6646f2c2b54f2b,0x4b4b444b0ea4b47b,0x6622221dffb4b0ea,0x7b0e4b69f4b4b5e2,0xf97f30f3b6d3bb6f,0x47b0d667bd6f7bf8,0xea7bfb442ab2ab2,0x69f4b6d121dffb6d,0x30f0d667b4b337b3,0x7b667b094f27b07b,0x27b7b99667b7b82f,0xb91b91b5e009f01e,0x5e21e022e061b61,0x96b222c1e62e09ce,0x920026b667b6e900,0x90092627b2929292,0xb91e060600900900,0xbc6f4b99661e9667,0x30f0deb4b93f05fe,0xeb7b7b5cf4afeb0d,0x9f4b0e31e83abab3,0xba4b326fe9f4b7b6,0x30d1e7b30f3e83a4,0x23ab27b33e831eab,0x3cf8590df8c5f2e8,0x7b66d8f4ba7f9d9d,0xe83abab37b667b4b,0x667b4b7b6669f4b1,0x661e31e83abab37b,0x7b063863e803a9aa,0x1e286862e803ab7b,0xe01e1b1e01e1b1e0,0xe1bce01e21e01e21,0xe2b5e02b01e21e01,0xfe01e262e29e05,0x5e02b01e21e62e09,0x900fe05e25e05e2b,0x101e1011e01e62e0,0xe09ce020e05e11e0,0x1e65e01e262e2015,0x2626270260208fe1,0x6226226627b62266,0xe14c7f1f7672267,0xec1df62272272727,0x3b13b13b63b3b2e6,0x602b7c2b04e63b9,0x97c17173e67b962b,0xe6070766ec1df6eb,0xb2e02b01e291e693,0x262e29e05e2b1e02,0x222b1e62e09ce01e,0x9200fe2b000e2b,0x2b22b22b2b292992,0xb0090096b2627b6b,0xe06062b002b002b2,0x3e2b99667b91]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 504 = stop_d_7.length := by decide +kernel
def stop_d_8:=[[w110,w0,w4,w1,w2,w5,w3],[w111,w0,w4,w1,w2,w5,w3],[w68,w0,w4,w1,w2,w5,w3],[w204,w0,w4,w1,w2,w5,w3],[w205,w0,w4,w1,w2,w5,w3],[w112,w13,w0,w4,w1,w2,w5,w3],[w112,w0,w4,w1,w2,w5,w3],[w16,w17,w0,w4,w1,w5,w3],[w16,w42,w4,w1,w2,w5,w3],[w16,w6,w0,w4,w1,w2,w5,w3],[w16,w6,w4,w1,w2,w5,w3],[w16,w39,w0,w4,w1,w2,w5,w3],[w16,w13,w0,w4,w1,w2,w5,w3],[w16,w0,w4,w11,w1,w5,w3],[w16,w0,w4,w21,w2,w5,w3],[w16,w0,w4,w31,w1,w2,w5,w3],[w16,w0,w4,w9,w1,w2,w5,w3],[w16,w0,w4,w1,w2,w7,w5,w3],[w16,w0,w4,w189,w2,w5,w3],[w16,w0,w1,w2,w10,w5,w3],[w16,w0,w1,w2,w5,w8,w3],[w16,w0,w1,w10,w5,w3],[w88,w0,w4,w1,w2,w5,w3],[w113,w0,w4,w1,w2,w5,w3],[w209,w0,w4,w1,w2,w5,w3],[w114,w0,w4,w9,w1,w2,w5,w3],[w114,w0,w4,w1,w2,w5,w3],[w17,w6,w0,w4,w1,w2,w5,w3],[w17,w6,w0,w4,w1,w5,w3],[w17,w28,w0,w4,w1,w2,w5,w3],[w17,w28,w4,w1,w2,w5,w3],[w17,w39,w0,w4,w1,w2,w5,w3],[w17,w13,w0,w4,w1,w2,w5,w3],[w17,w0,w4,w11,w2,w5,w3],[w17,w0,w4,w9,w2,w5,w3],[w17,w0,w4,w1,w2,w7,w5,w3],[w17,w0,w1,w2,w10,w5,w3],[w17,w0,w1,w2,w5,w8,w3],[w17,w64,w4,w1,w2,w5,w3],[w144,w0,w4,w1,w2,w5,w3],[w95,w0,w4,w1,w2,w5,w3],[w211,w0,w4,w1,w2,w5,w3],[w33,w14,w0,w4,w1,w2,w5,w3],[w33,w42,w0,w4,w1,w2,w5,w3],[w33,w79,w0,w4,w1,w2,w3],[w33,w59,w0,w4,w1,w2,w5,w3],[w33,w30,w0,w4,w1,w2,w5,w3],[w33,w6,w0,w4,w1,w2,w5,w3],[w33,w72,w0,w4,w1,w2,w5,w3],[w33,w13,w0,w4,w1,w2,w5,w3],[w33,w0,w293,w4,w1,w2,w5,w3],[w33,w0,w4,w31,w1,w2,w3],[w33,w0,w4,w9,w1,w2,w5,w3],[w33,w0,w4,w1,w35,w2,w3],[w33,w0,w4,w1,w2,w7,w3],[w33,w0,w1,w2,w8,w3],[w145,w0,w4,w1,w2,w5,w3],[w15,w0,w1,w2,w5,w3],[w27,w14,w0,w4,w1,w2,w5,w3],[w27,w42,w0,w4,w1,w2,w5,w3],[w27,w79,w0,w4,w1,w2,w5,w3],[w27,w30,w0,w4,w1,w2,w5,w3],[w27,w6,w0,w4,w1,w2,w5,w3],[w27,w54,w0,w4,w1,w2,w5,w3],[w27,w39,w0,w4,w1,w2,w5,w3],[w27,w0,w296,w4,w1,w2,w5,w3],[w27,w0,w4,w31,w1,w2,w5,w3],[w27,w0,w4,w9,w1,w2,w5],[w27,w0,w4,w1,w18,w2,w5],[w27,w0,w1,w2,w10,w5,w3],[w27,w0,w1,w2,w5,w8,w3],[w96,w0,w4,w1,w2,w5,w3],[w22,w0,w4,w9,w1,w2,w5,w3],[w22,w0,w4,w1,w2,w5,w3],[w98,w0,w4,w1,w2,w5,w3],[w56,w0,w4,w1,w2,w5,w3],[w25,w0,w4,w9,w1,w2,w5,w3],[w25,w0,w4,w1,w2,w5,w3],[w69,w0,w4,w1,w2,w5,w3],[w57,w0,w4,w9,w1,w2,w5,w3],[w57,w0,w4,w1,w2,w5,w3],[w99,w0,w4,w1,w2,w5,w3],[w116,w0,w4,w1,w2,w5,w3],[w148,w0,w4,w1,w2,w5,w3],[w14,w0,w4,w11,w2,w5,w3],[w14,w0,w4,w9,w2,w5,w3],[w14,w0,w4,w1,w35,w2,w5,w3],[w14,w0,w4,w1,w18,w2,w5,w3],[w14,w0,w4,w1,w2,w7,w5,w3],[w14,w0,w1,w2,w10,w5,w3],[w14,w0,w1,w2,w5,w8,w3],[w36,w13,w0,w4,w1,w2,w5,w3],[w36,w0,w4,w1,w2,w5,w3],[w123,w0,w4,w1,w2,w5,w3],[w20,w6,w0,w4,w1,w2,w5,w3],[w20,w0,w4,w1,w2,w5,w3],[w243,w0,w4,w1,w18,w2,w5,w3],[w42,w0,w4,w1,w35,w2,w5,w3],[w42,w0,w4,w1,w18,w2,w5,w3],[w42,w0,w4,w1,w2,w7,w5,w3],[w42,w0,w1,w2,w10,w5,w3],[w42,w0,w1,w2,w5,w8,w3],[w48,w13,w0,w4,w1,w2,w5,w3],[w48,w0,w4,w1,w2,w5,w3],[w244,w0,w4,w1,w2,w5,w3],[w79,w0,w4,w1,w18,w2,w5,w3],[w49,w13,w0,w4,w1,w2,w5,w3],[w49,w0,w4,w1,w2,w5,w3],[w59,w0,w4,w1,w35,w2,w5,w3],[w59,w0,w1,w2,w10,w5,w3],[w59,w0,w1,w2,w5,w8,w3],[w91,w0,w4,w1,w2,w5,w3],[w12,w6,w0,w4,w1,w2,w5,w3],[w12,w6,w0,w4,w1,w2,w3],[w12,w0,w4,w1,w2,w5,w3],[w12,w0,w4,w1,w2,w3],[w23,w6,w0,w4,w1,w2,w5,w3],[w23,w0,w4,w1,w2,w5,w3],[w24,w6,w0,w4,w1,w2,w5,w3],[w24,w0,w4,w11,w1,w2,w5,w3],[w24,w0,w4,w1,w2,w5,w3],[w265,w0,w4,w1,w2,w5,w3],[w44,w13,w0,w4,w1,w2,w5,w3],[w44,w0,w4,w9,w1,w2,w5,w3],[w44,w0,w4,w1,w2,w5,w3],[w30,w0,w4,w1,w35,w2,w5,w3],[w30,w0,w4,w1,w18,w2,w5,w3],[w30,w0,w4,w1,w2,w7,w5,w3],[w30,w0,w1,w2,w10,w5,w3],[w30,w0,w1,w2,w5,w8,w3],[w169,w6,w0,w4,w1,w2,w5,w3],[w169,w0,w4,w1,w2,w5,w3],[w26,w6,w0,w4,w1,w2,w5,w3],[w26,w13,w0,w4,w1,w2,w5,w3],[w26,w0,w4,w1,w18,w2,w5,w3],[w26,w0,w4,w1,w2,w5,w3],[w6,w39,w0,w4,w1,w2,w5,w3],[w6,w13,w0,w4,w1,w2,w5,w3],[w6,w0,w4,w11,w1,w2,w5,w3],[w6,w0,w4,w11,w1,w5,w3],[w6,w0,w4,w31,w1,w2,w5,w3],[w6,w0,w4,w9,w1,w2,w5,w3],[w6,w0,w4,w1,w35,w2,w5,w3],[w6,w0,w4,w1,w18,w2,w5,w3],[w6,w0,w4,w1,w2,w7,w5,w3],[w6,w0,w4,w1,w2,w61,w3],[w6,w0,w40,w1,w2,w5,w3],[w6,w0,w1,w2,w10,w5,w3],[w6,w0,w1,w2,w5,w8,w3],[w6,w0,w1,w10,w5,w3],[w6,w4,w1,w2,w66,w5,w3],[w54,w0,w4,w1,w2,w5,w3],[w46,w0,w4,w1,w2,w5,w3],[w72,w0,w4,w1,w2,w5,w3],[w50,w0,w4,w1,w2,w5,w3],[w50,w0,w4,w1,w5,w3],[w28,w0,w4,w1,w2,w5,w3],[w28,w4,w1,w2,w5,w3],[w129,w13,w0,w4,w1,w2,w5,w3],[w129,w0,w4,w1,w2,w5,w3],[w39,w13,w0,w4,w1,w2,w5,w3],[w39,w0,w4,w11,w1,w2,w5,w3],[w39,w0,w4,w31,w1,w2,w3],[w39,w0,w4,w9,w1,w2,w5,w3],[w39,w0,w4,w1,w18,w2,w5,w3],[w285,w0,w4,w1,w2,w5,w3],[w13,w0,w4,w11,w1,w2,w5,w3],[w13,w0,w4,w31,w1,w2,w5,w3],[w13,w0,w4,w9,w1,w2,w5],[w13,w0,w4,w1,w35,w2,w5,w3],[w13,w0,w4,w1,w18,w2,w5],[w13,w0,w4,w1,w2,w94,w5,w3],[w13,w0,w4,w1,w2,w7,w5],[w13,w0,w1,w2,w10,w5,w3],[w13,w0,w1,w2,w5,w8,w3],[w0,w174,w4,w1,w2,w5,w3],[w0,w176,w4,w1,w2,w5,w3],[w0,w84,w4,w1,w2,w5,w3],[w0,w38,w4,w1,w2,w5,w3],[w0,w303,w4,w1,w2,w5,w3],[w0,w73,w4,w1,w2,w5,w3],[w0,w4,w133,w11,w1,w2,w5,w3],[w0,w4,w133,w1,w2,w5,w3],[w0,w4,w37,w11,w1,w2,w5,w3],[w0,w4,w37,w9,w1,w2,w5,w3],[w0,w4,w37,w1,w18,w2,w5,w3],[w0,w4,w37,w1,w2,w5,w3],[w0,w4,w11,w1,w35,w2,w5,w3],[w0,w4,w11,w1,w18,w2,w5,w3],[w0,w4,w11,w1,w2,w7,w5,w3],[w0,w4,w134,w1,w2,w5,w3],[w0,w4,w104,w1,w2,w5,w3],[w0,w4,w21,w1,w2,w5,w3],[w0,w4,w21,w2,w5,w3],[w0,w4,w136,w9,w1,w2,w5,w3],[w0,w4,w136,w1,w2,w5,w3],[w0,w4,w31,w1,w18,w2,w5,w3],[w0,w4,w31,w1,w2,w7,w3],[w0,w4,w9,w1,w35,w2,w5,w3],[w0,w4,w9,w1,w2,w109,w5,w3],[w0,w4,w9,w1,w2,w7,w5],[w0,w4,w1,w192,w18,w2,w5,w3],[w0,w4,w1,w192,w2,w5,w3],[w0,w4,w1,w35,w18,w2,w5,w3],[w0,w4,w1,w193,w2,w5,w3],[w0,w4,w1,w18,w2,w7,w5],[w0,w4,w1,w2,w140,w5,w3],[w0,w4,w1,w2,w351,w5,w3],[w0,w4,w1,w2,w195,w5,w3],[w0,w4,w1,w2,w196,w5,w3],[w0,w4,w1,w2,w354,w5,w3],[w0,w4,w1,w2,w197,w5,w3],[w0,w4,w1,w2,w141,w5,w3],[w0,w4,w1,w2,w198,w5,w3],[w0,w4,w1,w2,w357,w5,w3],[w0,w4,w1,w2,w359,w5,w3],[w0,w4,w1,w2,w107,w5],[w0,w4,w1,w2,w107,w5,w3],[w0,w4,w1,w2,w94,w5,w3],[w0,w4,w1,w2,w66,w7,w5,w3],[w0,w4,w1,w2,w199,w5,w3],[w0,w4,w1,w2,w109,w5,w3],[w0,w4,w1,w2,w5,w142,w3],[w0,w4,w1,w197,w5,w3],[w0,w11,w1,w75,w2,w5,w3],[w0,w11,w1,w2,w10,w5,w3],[w0,w11,w1,w2,w5,w8,w3],[w0,w9,w1,w2,w10,w5,w3],[w0,w9,w1,w2,w5,w8,w3],[w0,w1,w18,w2,w108,w5,w3],[w0,w1,w18,w2,w10,w5,w3],[w0,w1,w18,w2,w5,w8,w3],[w0,w1,w2,w66,w10,w5,w3],[w0,w1,w2,w66,w5,w8,w3],[w0,w1,w2,w7,w8,w3],[w64,w4,w1,w2,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 504) (nx := stop_x_7) (decHints stop_P 18863 [0xb03b80b89b00b0e4,0xba2dfcb10b1cbab0,0xb2df1b00b01bab0b,0x13a0b4410b13b449,0xb3b0b3bab0ba7c13,0xb0b1b0b3b0b3b0ba,0xb33ab0b440b3b441,0xfab1bab3bcb3bab3,0xb3bab3b41bab3b80,0xcb1bab3b333b3b4a,0xb4ab3b3bd2f41b9c,0x41b3b4cbab3352fa,0xb73434ab1b331b1b,0xc07d62df6c1716ca,0x707ab70e401c8781,0x441711c448b2df70,0xcab6caba1c1313a7,0x6c478c6c776c6c76,0xb76cab3301f1c4ab,0xab80fab77ab1c1ca,0xb33ab1c41eab47ab,0xab74471c441e71ca,0x61f47abab4ab1c33,0x511bab534341c337,0x88ab7b05c62df1b1,0xf71517ab5a0ab685,0x4ab4a50662e4aa2d,0x1b7b1baab3503a58,0xf1b1b81f571b8c76,0x1b331b1b41b945e0,0xb680f6ab5767b7ab,0x63364ab6ab945aba,0x374794571f77e2f5,0x53ab546456644ab3,0x17e0cc1003434ab6,0xe040e0a3e06a2df,0xe11e01e11e060e03,0xe65e05e18e099e05,0x1e0a2e082e0bb001,0x42e08a2df21e011,0x20b20b1e030e030e,0x49e01e30e49441e0,0x41e01e3421e48e0,0xc0b0bfc0b0b1e42e,0xb0e10b0b60b80bf,0xb3b31b0b172dfcb,0x600b0b572df5b0b3,0xb0bcb0b20b00b,0xb4b0b90bd3f1b0b,0xb0b5b0b0b4b0b65b,0x1b65b65b64b1b1b0,0xe0119e0fc0065b1b,0x40e0a3e07a2df21,0xb1e020b20b1e060,0x99e05b0b60b90b9,0xe05b665b7e07e2ae,0xe01ce016e013e011,0x95e09e18e090019,0xf1001e61e162e14e,0xe10e01ee0114e02c,0xe18e09be05e10101,0x3e01e61e062e0905,0x90100232df10011,0xe11e03c00b060609,0x1f90b0b990b0b102,0xe01e11e060b60ba,0x10b10b10b10b101,0x1001b001090021f0,0x50e03cee0cc14e01,0x65f3f95995010211,0x25e093e0b1f5e065,0x91e0121212121e0,0xb0a0b0b0401e62e,0x1a0b2b0b10b440b0,0xa0b411b62df10b2e,0x10b4b330b440b0ba,0x1e1000b0b3c2b0b0,0xb113b1b0b0e00b0b,0x3e10b110b13b0b60,0x1b1bdb1b2b0b110b,0xb0b00b01b91e199,0x80b10bfc0b0b0308,0x11072df10b2e160b,0xb0b3830b0b30b3b3,0x100b2b010b572df5,0xe3f1b0b0e00b0b1e,0xb110b0e103f0b90b,0xf1b2b10b110b2e10,0xb61e10e67b1b1b13,0x20e020121604f0e1,0x202021101e100e1,0xe2002fe10110202,0x2c2010100e20c3f,0x2e291e20e0202022,0x232df0096672f5e1,0xe090e093e0117e0,0xe010b10b1e060e06,0x10b10b10b10b012,0x1e025e093e014f5e,0xa121e62e091e05e2,0x42020acac2040a22,0x442112a2df122e14,0xe121e14b3324aa2a,0xc3f0e20203c2c202,0x28c0e022192290e2,0x91e1f2f668c1191f,0x288212923f290e21,0x72020fa2df4d2020,0x13a2df122e1f92df,0x15b83230e232ab31,0x1f0e2120202e123e,0x8c2002160e27b22c,0xe18c1622e162f99,0x8abb66a5f228c216,0x4a2df6620f1c66a8,0xabab6040665a2df,0x60e365b4aa0e4606,0xb10b63b66eb2df5b,0x2b066c3f0e604f10,0x1e67b962b0603c7b,0x5f923f18c18c672f,0xfea0df1b0601b6a,0x91e692e690e60e,0x93e06a2df17e0cc1,0x11e060e060e090e0,0xe012e05e1012e01e,0x11e015e093e0b5f1,0xc001e62e091e09e,0x7c2df21e08b21e0,0x260e080e090e0abe,0x2b0e0b1f021f01e,0x1b2b1b2b1b2b1b4e,0xe05e21e022e0202b,0xe060e060e090e091,0x9290bb991e62e093,0x8c2df2c928b08b8b,0xb9049a0a9402b2b0,0xb7b630369099a0a2,0x2b990e2b0992b226,0x2c22b62b7b2e2b9,0x627b22b292929290,0x2b00900993c90092,0x91e0606002b2bb4f,0x21f2b962b1e9667b,0x14f20b5f200cb1f,0x26b60609090a0e0a,0xbc3f2b00c3f2b2b2,0x22b62b13f2b92bd,0x9262c1f292c3f20,0x6c3f06060b4f9b4f,0x680b8600bfc60b96,0x2df6610b110e60b0,0xb01b30b1a2df0a,0xb46a0ba640b81b,0xb660b660b6610b16,0x1b0b1b60bcb0bcb0,0xb33f8c0b8cd4f0b6,0x61b1e61b3e60b660,0xcb8c1b661b4e67b6,0x61b61b61b1e6cb8c,0xb0e41e624f661b,0x910b1990b0980b89,0x1b00b01ba0bd92df,0x1e390b4410b1904a,0xb990b990bdb2df9,0x91b0b1b90b3b0b3b,0x3b3382f0b440b944,0xe941b1e91b1e947f,0x49941b991b933941,0x31b491b994cb338c,0xdf1e0111e0343493,0xa2e082e0762df662,0x30e030e042e0200,0xe01e31e41e01e21e,0xe45e01e31e48e049,0x2462df6c20e12232,0x32202f22f0f72288,0x76c6c7f0f5b2324b,0xe24b2e202065b72,0x4b79734f27000e27,0xe065b0e270e272e2,0x562df362df1e0111,0x60040e0a3e027e0,0xb665b1e91e01e21e,0x5b5e05e2ae099e05,0xcc10011001105b66,0xe060609090e012e0,0x997702e11e03c070,0x12e0116767d9f977,0xf01090cc0093f2e0,0x1070707071701092,0x2b00cc1101e100e,0x93b03b90192f102b,0xcc0705f3c2e06060,0xfd5f744f973e18b0,0xbe10110e5f76757,0x609cc0f5f9010010,0x6683f1e173f2e160,0xe015e0111e01109,0x102e13e06060909,0xc02e11e01e61e92e,0xc3e0161619192e0c,0x7e0110016010e09c,0xe060e090e093e02,0xe91e0cc021121e06,0x9e090e0ccae01e61,0x65e0212162121201,0x4490903b3b90401e,0xa2b2bab52df192e1,0x194b3394aa40e11b,0x71e100993c99c0,0x91e19163f669c117,0x99b60df1e9199c11,0x3d600b0106f2e11b,0x952df0b6060b72df,0x1b6886c52df162e1,0xb638365b363b30e1,0x70071e10660169c5,0x9c0e160e1f4f999c,0xe67bb0f1e6161611,0x1b1b1115f61e11b0,0x7e0ec2df10e0654f,0x1e092f01215ce011,0x20e011b11b11b11b,0x25015e090e08b9e0,0x121e65e022526525,0x828226611fc2df16,0xb620e16732886722,0xb12663283662662a,0xf162173f716c1718,0x2166115f61f1f106,0xe8b2628b27028b0,0x28b228b8b27b8b22,0x1f76e4f7262678b2,0x722727270e153f7f,0xd2df3b3e625f622,0xa88a062dfd52df66,0x60abab60406620f6,0x365b4aa6a4464460,0x9c683fcb2df5b60e,0xb6030f4e654f19c1,0x1c3e67b9660603c7,0x25f620f920f17176,0x71f980df7060766,0x2df2b1e091e693e6,0x162dfe52df1e01d,0xe080e090e0abe020,0x61e95e093f01e260,0x1e262e24e022e01e,0x1e62e099e08b0e0,0xf992b02d2df2b0e9,0x8b08b92262dff52d,0xa0a99049a0a9408b,0xb228b7b630369099,0x6b667b7e900f5f98,0x8b28b20e8b28b092,0xb28b27b8b8b28b29,0xf900900990090098,0x1e9667b91e060643,0x2df17e0cc1009966,0xe060e090e093e0ec,0x11e0101e1011e060,0xe090e0690dfae05e,0x1e65e01e162e1019,0x8602a52df6171667,0x7020237f0f670287,0x617120246a7a6478,0xc9c7227722726626,0x622621e69c66c9c6,0x626627b6226260e2,0x7267272760e26262,0xa2f6227227272762,0x2752df91719971e6,0x202a70e40287890,0x91e39744171204a7,0x22772272992bb2df,0x922926c339c49947,0x33249299429290e2,0x7f744724490e2929,0x337247224bcf2336,0x52df0e010e034342,0xe010e0a2e082e01,0xe01e21e030042e02,0xbe03c4ae01e31e41,0x1e47e01e323421e4,0x12020981df3b2010,0x8b0e22b0e23b1121,0x70e2061df220e122,0x223b0220224c23d2,0xb333b4aa7a447200,0xc3b2e23b3b0e23b4,0x3b7c3b1e24c3e22,0xe02b0e01b010bb3b,0x606050e020103b0,0x3b1e21e03c03b0e,0x3b2263364aa5a445,0x3c903b1e03b91e0,0x455f1e46690e0220,0xe4a3e4a9e470f8e,0x9f4e4a50df6e43ca,0x3b0d3beb3ea32e4f,0xeadc3ea3e33b998c,0x105e30d998c1e30,0x331130307d1df3b3,0x38833c91df3b30e1,0x605e3636c1133b63,0x34436006eb223b06,0xb0e33b6633b4a33b,0x33b0e37b30e60e33,0x201011200b00e363,0xe20b110bb02df0b,0xf271e21128b0e26b,0x3b022022412df2d1,0xb44eb0eaeb420022,0xe2ebeb3b0e24b334,0x42feb3b4e22c2c0,0xe00c0e00b0103b3b,0x60503b002010bb0,0xb1e21e03c03c0e06,0x3644411df0ea9403,0xc008c93b0e02263,0x90e02202003c90e0,0xc3e03b0e013b066,0x403b002020bb0e0,0xa4941e01e23e0303,0xe4940022001e31e4,0xe024003c40e0330,0x30f72df4b3030344,0xb30e133c42df0b30,0x3bc6338833e42df0,0x2df0e382e3639d11,0x64c224b06603347,0x6633b4433a34b460,0x6337b30e63b3e34c,0xe31b31b0e34bbc33,0xbb3b03b3e0330af0,0xe020103b0e02b0e0,0x49400221e0303040,0x4941e01e21e0330e,0x4003c40e01e31e4a,0x4f42df2e43440e02,0xa3e4114e411e4a4e,0x20e470f441ea32e4,0xea1e43c4a441e35e,0x424e4a441e30ea23,0x52df116e31e232e,0xf4b30308b2338833,0x33792df730302b2d,0x21e323992df230e1,0xc23be9f3b4b380e3,0x7b33e202034b38c4,0x37344320020e3233,0x21e3ed323322324a,0xde03326f33233233,0xe00e49441e28e014,0x1e4be03c44e01e31,0x32e40401e31e042,0x4a92df6e48a4e41e,0x1ea1e434e481e4a4,0x70f441e67c0d7ceb,0xea63ea1e30af30e4,0x61e3a31e43c4a440,0x1e326f3461f1e41e,0xc03441e3634462e4,0xa3c0ea020203c03,0x3c2c222c7b3033c,0x20027b337b1ea3c0,0x3060a0a2337b1ea,0x2df0e410e4aa33aa,0xe4a01e4884404d4,0x40400e4892df0e41,0xeb1e630e43401e48,0xe440f441e67c0d7c,0xb46447e61e377f30,0x40f1e41e61e31e47,0x32e41e3461e41e34,0xa0202087f0121df0,0x222af6080aa0aa0a,0x1df097f0e11df1af,0xf883af1eab11dfa1,0x243f00221df2c11d,0x600ea0a28836f1ea,0xcb20101ea46fa080,0xcb112112020c81df,0x3b0e2faf220e13e2,0x2210f088022727c2,0x10f5b335b3993200,0xe2b7f12f3e22c4e2,0xe01b010fc10f03d2,0xc0e0509090e02012,0x993010f1e21e0803,0xf5e010f225b335b3,0x4060e0220e096b0d,0x994430303d1df390,0xb2ba691df10f90e1,0x3394334336c119a2,0x339d323003388309,0x933993e335f930e0,0x393934b3933990e3,0xf0b201011200b00e,0x2112e20b110b802d,0xf08802272eb23b1e,0xb335b39932002210,0x1f5e22c2210f0e25,0xb01041ff22df0d,0xe0509090e02012e,0x93010f1e21e0803c,0xb335bd21df37af1e,0xc7f0010f0e0225,0xf060e09022020e09,0x2025e010f0e0110,0x1e23e01b1b09090e,0x2005b335b39931e0,0x20e09005b5b99002,0x30303b3904060e02,0x242df0b90e190b44,0x334339d119a2b2ba,0x23003388309331b4,0xdf0e382e390039d3,0x33933992e30e9b21,0x10f3e00e31b34b9,0x90e02012e0fc10f,0x5b5b9900221e0609,0x931e01e20803c1e0,0x220e09005b335b39,0xa22a342df11260e0,0x122443030ac32040,0x23440e3692df220e,0x933a7f10f3324a3,0x3323233223030838,0x323e36af230e0332,0x2df2e22e3232320e,0x2e212112e2882244,0xa2df2e20e8221211,0x7f2e278c8c72882d,0x8024bf1f8c4b1e2b,0x280e282882882802,0x725af3e21e8222c8,0xe02e2f1f7e24b74b,0x21e095e0187e01b2,0x1b91b1e051b1b51e,0x1e250e099e064e09,0xe065650801e21e05,0x20e0542df0e02b4,0xe280090e0abe020e,0xe01e81e95e0c7f01,0x1e08ae01e8281e25,0x92b02b9901e84e09,0x2c28b08b290642df,0x43aa00a93c400330,0xc222c890e8a0a880,0x28332e8399390092,0x88332c2e83923200,0x3098008008009003,0x330e80e3830e0383,0x80e300e313139388,0x303a0e313139303,0x7f69962e41e30433,0x3433496694c1c1ce,0x46969669696d7f2e,0x33496691e39341e3,0x933436341e3f7f34,0x12882173443441e3,0x3ab6c37227816c5e,0xdf5e166f7115c5e1,0x831df5b114b17431,0xc8c6c16c9b6b9b11,0x6c4d00fccfb31df8,0xd6c4d6c1b6c4d1b1,0xd16c0e16c16c0e14,0xb166f14d931df8c4,0x5f5e109b80b89b00,0x1b00b01b56f0b817,0x6ca0ba6c40b4b2df,0x1631dfae1ccf6e14,0x5e175f2e1731df2e,0x9b1bccf9b8af6b1b,0x9b9b6bccf9b9af6b,0xdf1b9e16b9b9b6b,0x75f1b4d1be9f1b4a,0xf75f4d4da31df75f,0x3b80b89b00b0e475,0x1b00b01bac0b5e10,0xac0b441e1443b2df,0x8e1ac16b2df7c1e3,0xbaf14411441e1aaf,0x1bac3b99f6b1b5e1,0x6b333b4ac3bac3b4,0x41b3b41e141141e1,0xb1213434a7f331b,0xf123e1010280b820,0x240b110100e16a2d,0xf230b3220b42a0ba,0x2de121caf9e15b2d,0x1df5e29e14e22c5e,0xd0df0a0df0a0df24,0x28b270e8728c1175,0xab73778870e17302,0x738321ca2df377ed,0x24d8c74d71b4d711,0x9fd41df0e77b727b,0x34f27208f50e722b,0x4de4f1e7224d74d7,0x5af5b22727a3f627,0x1b1511b56f54ddaf,0x88c41df7b05b12df,0x71506235a0b9f285,0xf45f0f08f588a3f,0xf841dfa5aab41df6,0x5022150b2df4941d,0x2721b7b211acf4d3,0x1b5225541df72acf,0xc1b1b61b1b8c1b8c,0x5b9f2e41df251e28,0x627bb9f2f41df7b2,0x2756acf262acf562,0x22a3f52525272727,0x66a41dfa3fa3f225,0x1b1511bac560fa3f,0x28588acac05a12df,0x22e4a71502a5a0ac,0x3533ac514ac4a502,0x22721bac21b2dfac,0xb94591f22051df57,0xf2ac51e28c331b41,0x4ac2ac945acac299,0x7245ac22ac5ac332,0xdf54245224423374,0x11334346af253151,0xb38b2338833712df,0xe373238830e133a4,0x4b4d7c4b180e3110,0xfb4d4b34b36c4c4d,0x4b33ed22f80f4d4b,0x734434d4b4d4b0e3,0xd373353f4d34bed3,0x551df334b34b1e3e,0x4812df0e410e433,0x1e411e4a01e48844,0xe4b92df40400e488,0xb7c80f7cfb10e433,0xc62f7c18f7c0d7ce,0xb1e328f30e4ed447,0xb22f80ffbacfb0df,0xf1e3fb33e480fedf,0x2e40d780df0d780d,0x2e41e31e41e344ed,0x80e300e31313ac33,0x303ac0e31313a303,0xcac5c2e41e344330,0x4c38fac1c1cac5ca,0x1c5c1e343344cf2f,0xcac5c99fac5cac5c,0xcac1cac1e341e34a,0xac341e3ac341e341,0x410e43443442e343,0x1e4884404c02df0e,0x400e420e41404a0,0xd449e230e433e414,0x2c42447e21e30e4f,0xe3421e41e21e31e4,0xe232e41e3421e41,0x2828202902df2121,0x2020210e21212020,0xe2f0f2242a2a2421,0xdf790df4b1e2eaf6,0x2c9e25b665b4b6d0,0xf27e15b665b11fe2,0x2fe10102e1016a2d,0x61df28b2ce1caf20,0xb278f28b220e8b23,0x28b8b20bf8b228b8,0x76f727270e18b28b,0x5f27272727eaf272,0x82e132ff90df32f4,0xe1ab2e163e1883e1,0xb7ce1431dfbe1833,0xb78b8b86f8b771e8,0xe776f76e8b88f8b8,0xe14c7e6f7541df0,0x2f712f3d74c7e6f7,0x12f3d3d58f4cb7f1,0x7744177073b0224c,0x74aa450054471719,0xb713b1721b274b33,0x3b0e78b722b72b23,0x72277eb0e717173b,0x8800e273b24c73d,0x2df5717167715177,0x7383773793500558,0x1b1cb1721b279c5b,0x78b722b72b29c71b,0x17176f77b2f96f0e,0x27c73b0e79c0e717,0x3b3b12f68f273d0e,0x82df663beb3ba88a,0x3b13b1ab7c3b4417,0xb3b0e33b5b4aa0e4,0xb13b1c0e3bf82df5,0xb7c2b23bdb1e3b13,0xb1bf3b3b2b8b3b22,0x3b7c1717eb45f1e3,0xb2727ebeb58f4ceb,0x7c2e3b7c4c68f7c3,0x2b22b78b2b70e23b,0xa82df2b702cc2df0,0x2b2b02022b7c82df,0xb2b7db2ba7a2b2b7,0xe22b7092df2b8782,0x222b72b222b722b0,0x2b28b0e278f26e2b,0x27286f727272b0e2,0xb272727272b8b28b,0xb22b22b23b2b2b22,0xe2b8b2e2b3bdb3bd,0x2b42bb82df0e2b90,0xba2ba0e2b42ba2ba,0x2b192df2b32b32e2,0xe8b0bf8bde2b8b3e,0x3b1e8b88f8b3e2b5,0x2c96f1af2e2b2c2e,0xb1bf3b2b8b2b2c4c,0xb68864e13e2b1e3,0x5e133b3b31b661b1,0x6f10b3dcb6bcb1cb,0xcb3dcb7cb3d71e1a,0xcb11cb0e1cb0e13d,0x9b9b4c4c9c9c19b1,0xc1b1b112bf5b111b,0xcb878cb075e13d1,0xdf7070748f71a6f1,0xfe14cba7acb47682,0xe61df6b71e1b0f0d,0xf4bf6b4c7b0f00f,0xf3d6b00f1c6bb0f0,0x12f6e1c61df16b00,0x73d74c72a0df71e1,0x1c12f3d3d3bf1c1c,0xe403b8783b075e1,0x144482df707073b7,0x82df3b1e33b7441e,0x1e13b2e14114be1e,0x41e3b473b3bdb3b7,0x1441e15bf13b333b,0x7473b41e16bf1441,0x71e100e134349d33,0x10101e15072b0cc1,0xb7212cb767cb7971,0x8bf15cc277181df6,0xf77081dfe1f773e1,0x7d80df7771df671d,0x171211cc1e1871df,0xf51cc9bf77abf76b,0xc3e1017e1f171198,0xbf102878cb02cc1c,0xa7acb47110101e18,0xdfcb373cb7bf74cb,0x1e1ccbe1cc8e1d82,0xdf6b22cc2281df22,0xf16b26b26bcc2381,0x727271e1bbf6e1a8,0x1fd80dfe1fcbf272,0x7525605588501b5e,0xf5b53595fc55fc55,0x1b1b651b1515082d,0x64b0e53b562b52b5,0x5b55b56560e51715,0xa055dc950e065b55,0x445151a554417525,0x24b5354455aa5455,0x901b051951b15152,0xb590e53b502b52b0,0x956500551715993,0x752560558851e059,0xe5fc55151855151,0x82df5b558355359,0x1b051651b151522,0x53b502b52b01b1b6,0x171567b4b0df560e,0xf0541f60e06560e5,0xbaa3b0e83ba0e6db,0x3b441bb3beb3b1c3,0xa3b0e43b13b1ab7c,0xb3b0e33b5b443b0e,0x63b63beb3b182df5,0x3b3bdb0e3b11b11b,0x3b2b3b3b02b7c2b0,0xc1717993b3bebf3b,0xdbf660505ebeb3b7,0x2b50e09660e9664c,0x2b0c0c2b56b72522,0xb2ba5a2b2b589f0e,0x282df2b8582b2b5d,0x1b02b0e02b571e27,0x2b1b2b1b2b1b2b00,0x2727200250052b1b,0x50505052b3b02727,0x2b02b03b2b2b02b0,0xe2b8b3e2b966db0,0xa2b2b42bbb2b2b6b,0x2bc72df42b2ba2ba,0xe72df0e2ba2baa1e,0xb382df2b32b30e2b,0x6b9e2b94e2b6b1e2,0x6b1e2b3b993b6b99,0xdf3e2b3c993b991e,0x97b97bb11df2ba11,0xb93b9ebf3b2b3b2b,0xb0b11301b1b3e2b3,0xc111bbc61b0e81b1,0x3111b31b3b30b0b9,0xd761b7b0e1b1831b,0x1b0b1bfbf50b71b3,0xb3d1b3d1b3d1bd3f,0x1b61b1b3d0b0b1b7,0x8c9b9b4c4c1b9b1e,0x1b353d4c5b1e1b3d,0x8291df7b0581b150,0x748f5a0280df6858,0x5fcfbf5d12df7151,0xd35061544ca5a4c4,0x571b3d761b7b1b13,0xd1b5e3f1b1b091df,0x67b73d1b61b3d1b3,0xdf6391df6280df57,0x91df7b65280df280,0x57751e67b280df64,0x565659c7679c79c7,0x66b8f4c41f65641f,0x5a1b1501ba54c41f,0xb5a03b985883b3b0,0x92e4c12df715173,0x2df3b35333b544a5,0x571b3b791b3b1bd7,0x1b41b9453b1b1b3b,0x9db93b5793b73b33,0x33943b93b9453b3b,0x49c337479457753b,0x933434953544594,0x6345473236033883,0x6035352df534346,0xdf0e382e3552df53,0xb8c14b14bcd8ca72,0xa0e31b31b33133f4,0x8c8c2ba4ba2b4b2b,0x3a34b43316c14b33,0x3b0e391e38c39443,0x33883380b30e133a,0xe31b3639d113bc6,0x4bdb3b0e3180e311,0x4b3d4b3d4b0d4b3b,0x3d33bbc30b34433d,0xad3b0e3bc30b33ad,0xb33b3b0df39b33bc,0xcf0e31b3bc34b3c,0x84404881e411e433,0x2df0e410e4a01e48,0xe4452df40400e491,0xbc3bbc3b3b10e433,0xb791df3b0d3beb3b,0x3e344bc2e43b03f3,0xbc2fdb3bdb3b0d3b,0x3b0df4bc2e4dbbc3,0x4f0d991df1e33b34,0xa91df30e4bc440df,0xb91df30e4bc441e3,0x703b3b00e32e41e3,0x443131933b441722,0x33b3b31b43345005,0xe31b33147f33b131,0xe33bdb33b368381,0x7f0e382e33b316c1,0x22b20e2b0e80e36d,0x2bdc2df01e2b6b2b,0x8b42df942df2b2b0,0xba2ba0e2b880800e,0x2b1e87e2b82b8db2,0x666b2e82b82bdb1e,0x2e86b3b3b6b1e86b,0xe83b5e863b6db83b,0x6b0e2b8b0e2b0e36,0x43a42df0e2b90e2b,0xe8a8a0e843a2ba2b,0x33b0e2b35e2b82b0,0xb31e6b380e32b4e8,0x30e3b38332e833b3,0xb88338c11df2e87b,0xa388330e80e38383,0x30380e302e313133,0x303033b0e313133b,0xe34be3b2e41e3443,0x3bdb3e3b3e33b341,0xcd91df1e341e340e,0x1e343b0e341c63f1,0x4344b21df2e34334,0xc2b0c00b110a9934,0x3b17117bb0bb2b0,0xdf66c8f5511bb03b,0xbbdb0cdb0c0e9b22,0xb671df0d0df8fbb9,0xbbb95bb9bb4453b3,0xb3b993becec4b334,0xbbb0c0cdb8c0bbb0,0xbb9bab1dfbbbb9bd,0xcb7d5f3b1dfbbc0f,0xfbb3b5bb3bbb5cb7,0xbb480dfbb7cf411d,0xf0c9b0b8cbb0ba1e,0xcbcb7c0f9b0c7b1d,0xb1df5411dfbbbb57,0xdf480df480df4cf1,0x9bbb5a1ff3f0b2b1,0xb0c57c1df0c8b1df,0xec709f5c0fbbc0f9,0x70f70f5771df7ec5,0xdf353480df0b1df5,0xb9b0b9b0be8fba1,0x9f70f1b7ec0beccb,0xb8c0b70f5f3f0b1,0x1df0c0c579bcb78c,0xb0c5c0f9bbb1df9b,0x57f776cf50c9b0c9,0xaf5480df5cb7cb75,0x884404bb0e414047,0x2df0e410e4a01e4,0x433e411440401e4d,0xb0d3beb93b3b930e,0x4bb4bb0e43b99bb3,0xb90c99db90d91e34,0xbb49c1df4bb0e49b,0xd998cf1e344c0f4,0xe41e344bb4bb0e4,0xe41e30e4bb4bb4bb,0xc429f4bb430e430,0xf4ec4c0fbb46c1df,0x39feb1df4bbbb45c,0x50dfbb0c0cbb3434,0xf70fc0f70fec70fa,0xb70f330c1df70fa1,0xbb69f0cbb0cbb0cb,0xec9cf0c33bb0cc0f,0x359fec3349fecd9f,0xb00b110366d21df3,0x9c8f1001711702b2,0xcd1df0e655e12df9,0xa9f6a9f7b5e1df7b,0xf871df1c1c8d1df,0x1df2dbd1df4b10f1,0xb5e8f4bba1df2d4e,0x380dffc6569d1df5,0xb0b10f6610f380df,0xa9ffd1dfdd1df5d0,0xdf9b9ba9fed1df5d,0xfc552d2d77e5fad1,0x5bfcfc15b1605b2d,0x1c7bf5b0685b85c0,0x615ba02df1c15b1,0xba5ba4b45b1fc05b,0x7b7b6fc9d1df5b44,0x6fc10f1c1c790df6,0xdf5b4b2d2d4b10f6,0x67b67b65bfc660e1,0xdf7b66a9f66e1df6,0xc662d5b4ba9f67e1,0x1c4b1c661e1df5bf,0xbfc662e1df5b4b2d,0x663e1df5b62d64b5,0xe12d5b6fc65b5bfc,0x5bb0550c2b502150,0xf3f1df55bb9551e1,0x55159f1df5654f1d,0x51e1cc255402df9b,0x5202df8d55118bf1,0xdf5d90df509ff8f5,0xf59b151e1cc118d1,0xd119bdf1df55ef1d,0xe120552c2501558,0xf55fd9550e1a8f15,0xf1df5656f1df5f1d,0x5251e120e1251e1a,0xcc520e5cc52502df,0x1252525250e1522c,0x8302df9b05121151,0x51e18bf1a0cc2858,0xf1dfa5aa102df8d4,0x79f57f1df42f1df1,0x1df8f1df353d90df,0xc2602df250afe1bf,0x26bcc2702df6b25c,0x252525259e16b26b,0x448dd90df8d002df,0x4144a01e48844041,0x433e4ce1df40400e,0xf6b75e11e49e130e,0x1e33e4742f3bc70d,0x41e31e41e11e41e1,0x80b0b75f10b0e11e,0xb1b0b10bbc60b0b8,0xf30b0bbc3b0b31b0,0xb9b0b10b0e1ee1d,0xb1b0ba6f10b1e19b,0x10b0e14b0b4b0b70,0xb4b1b1b10b110b0e,0x74b5b1b1b119b5b9,0xf170e18b270e8721,0xf377ed4b73722712,0xc72e166f74e1fe1d,0x5c5b4b4b0e7179b5,0x7170e14b74b2e717,0x166f14b5b77170e1,0xb80b88012df9b00b,0x79f0b1a6f1a0b0f9,0x4b40bbe1df700b07,0xe1df4ba0baaf02df,0xf6b70bfe10f1df4d,0xdf6b9b7b0f9b112d,0x5c9b5b4bb0f9b212,0x73a0df79e15b9b9b,0xe02df5b5b7d1f74b,0x73c0225bd1f4b4b,0x441970b171440b77,0x21b4b3374aa45005,0x726b72b210b10b72,0x2771717ebeb0e78b,0xe273b2e7f7d1f72,0xb17179f50b770880,0x3737935005151670,0x1b10b10b7221b5b3,0xf0e78b726b72b21b,0x3b0e71717b2f512d,0x312df27d1f0e2eb7,0xf3b3ba88a1c1cd1f,0x1ab1440beb66002d,0xbeb4aa0e41abab0b,0xc3b5b33eb3e02df5,0xfebeb10b10b3b1c1,0xb26beb2b230fc70d,0xb612dfeb30f2b8be,0x71eeb17173b3bebe,0xd1f312dfeb42f272,0x23bebd1f0e3bebeb,0x202602df72b2b70e,0x76b6b02026b76b70,0xf76b6ba7a6bc70df,0x2b26b6b8786b112d,0x1b76b226b72b70e2,0x2b1b2b1b2b1b2b22,0x2272727275e22b1b,0xb26b272727278b8b,0xdf26b26b242f6b6,0xe2b0e8bdb17fdbc7,0x6b96b96b702df6b0,0x6b6ba3baa6b3b40e,0xf0e6ba2ba2b0e6b4,0x2b6b6b36b36b212d,0x6b2b6b2b2b0e8b2b,0x2b6b2e2b3b2b3b2b,0x2e8b2b2b6e8b2b6b,0x2b6b2c2c3b2c3beb,0x2c512df2af6b2b6b,0x612dfeb0e8b2c17f,0xb2b6b6b42f3beb3b,0x2b5090b5a552b6b6,0x53b557115bb0550c,0xe1df55fc655d6fbb,0x50c9b550b58e1df9,0x55bb90e57575bb95,0xb0e50b0b74b53544,0x453b759bbb550c59,0xe4a01e488440494,0xe43b44581df0e41,0xe1df31e4831e455f,0x570b3b0b90b3b0ba,0x79cb71e31e450b1b,0x751e33e45bb90c95,0x435353e41e31e457,0x50c2b5060b53551e,0x5091df557115bb05,0xcc1dfbc1df55bb95,0x5722df9b550b5fc5,0x7d1e57575b80df65,0x650b1df4b55422df,0xb0b79d1df5b55fc,0x2df55122df59b0e5,0xfcf12df57d759b02,0x880b0b60b0b00b0b,0xb0bcb110bbc60b0b,0x1df30b0bbc3b0b31,0xb0e0b0e1df5b0bdc,0xf1b0b70bcb0b60b9,0x4b0bfbf50b0b522d,0xb4b0b9b5b0b4b0b,0x9b4b1b1b0b0b5b0b,0x4b5b1b1bcb5b9b5b,0x57525605588501b5,0x35540f95541f5515,0x51b3e1df5b5ec1df,0x2df5651b1b5650b6,0x564b0e5b80df5682,0x555b55b56561e577,0x622df9b05660b65b,0x79f5a0b80df68588,0x1ffbf5481df71517,0x4ba5aa322df4b454,0x1df5bfc1df4ac1df,0xbcb0b60b9b0bfc9d,0x4b0b8c0b50b1b570,0xdf6576cb75b0b60b,0x2df7b65b80df6922,0x5b665b4bb80df6a2,0x55b767cb7cb75775,0x6222df5b5b565656,0xb5a0b0b4455bfc6,0xbdc2b0b0b10b040a,0xb0baa0b43e1aa0b0,0xb0b010b4b330b440,0xb51e1bb00b0b0c2,0xb60b113b50b03b0,0x10b0e10b1e10b13b,0xb3b1b1bdb1b2b0b1,0xb0bfc0b51b3b1e13,0xb0b10b00b033580,0xb0b33e1bc60b0b88,0xb0b0c1df30b0bbc3,0x10b0e1df5b0b3830,0x2df00b51e100b2b0,0xb90b091df50b073,0x10b1e10b0e1791df,0x2df1b2b10b0e10b1,0xb3b9bd22df1b1be2,0xcc22df0e1b3b1e13,0x5ee120552c250e0f,0x8cf55fd95511a8f1,0x252e11e1df5659cf,0xc520120100e120e1,0x52c32df5255bb500,0x252525110022c5cc,0x252525192f010125,0x25a32df6b2512125,0xf11f598fee18b2cc,0xdf56cf3b1df5132d,0x3e126e1ad1df5e90,0xcb32df2b259e1cc,0x32df6b21e12b5cc2,0x92f16b26b26bcc2d,0x5e1252523b53b251,0x11fe90df11f032df,0x7445aa77dc6b7a12,0xa743e1447ac75ac7,0xaf72e14b3374470e,0x700c72b00e122e1a,0xbb2bb2770c76b7bb,0x1df570832df07517,0x2171e138f7671105,0x212bb332df27bb3b,0xf7779f758b270e87,0xe17bf7756f757b2d,0x77edab7311bbf172,0xe1df5b73837749f3,0x1cc0e1631df72e12,0x76b71702b00e121e,0x22cce32df77f32df,0x72e118f797500517,0x22737f170e17173f,0x55dc950e0fc432df,0x1a551514457525a0,0xb5354455aa545544,0x1b1950b1515224,0xc595bb500c52b05,0x3b557517159955,0x58851e05bb909565,0x55151fc557525605,0x9f35540f91e51513,0x223e1df5b5583555,0x1b5001b1650b1515,0xf565bb500c52b01b,0x575171567b55042d,0x2df056056006560e,0xfaabb0e80ca0e653,0x53b3bcbf1c1c002d,0xabab5abab632df44,0x447cf0eabb0e4c8f,0x3fc3222df5bf12df,0xb3b663bf6ff6f5b3,0xcdbfcc22df10b10,0xbb00c0c2b0dbbb0c,0xbbb142dfbb7b2bbb,0xf171783f032df997,0xf05fc432dfbb332d,0x6081f84f5932df84,0x66fc532df63bbb3b,0xc9ba5990b9660e9,0x2df5aabb9dc5dcdc,0xb5081df7ac5ac720,0xdf555fbbd6fbb3b3,0x1dfab5ab070df422,0xb90b3b0b4e1dfbd,0xb7c80df0bc80df3b,0xb0b90b3b590b93b1,0x9579cb73b0b3b0b3,0xbb99db5bb90c0cdb,0x132df5db9db99bb9,0xb7cb7cb797544f77,0xbbb959593b53b95c,0xb9b3c3c0b9bbbb9b,0x6b56b7402df5abbb,0xdb0c52b2b5181df7,0x8b1df0cdc5dcdc0c,0x87b722df57c1df0c,0x2b0b5e1dfcd1df85,0xb72c0b2c2b0b2b0b,0x2b0b2b53c0b3c2b1,0xb2b72b0b2b0b2b0b,0x5bb9b0c0c2b2b579,0x9b2bbb9bbb2b9b2b,0x5f77a32df52b9b2b,0xc5cb7cb7cb7cb750,0xc3c53c53cdb5db3,0x2602df50e0db7b7b,0xc2b2b5281df7252,0xc90c5970df0cb6f,0x69f0c9b1df0ca5aa,0xfdd1df8586922df5,0x1f002b071e276e1d,0x1b2b001b2b5b1f02,0xf52b1b2b1b2b1b2b,0x26b593f06b0c32d,0x5bbbb02727272720,0x42df50c0db5db00c,0x9bb09c7f05d55d00,0xdf1e9660c06060bb,0x8b6b8b6b702dfdf1,0x94bb0e2b381df9bf,0xdf4ab1dfbba9aabb,0xa2baabb2bbbbb9c1,0xdf5d1dfbb4d1dfbb,0xdf37b37ba22df022,0x6b2c2b6b7e1dfed1,0xb3b2b2b0e90e2b2c,0xb7b2bd22df2e2b92,0xb6bf5f99d32df2c2,0x2df6b2b2b6b6b99b,0xbb3b3c996b7b6be3,0xbbb2bbb2b93c93b9,0x997b97be11df92b2,0xbbb97b9142df0ebb,0x1f21f2bbb7b2bbb7,0xabf6b6bef1df65fb,0xcdb0cdb0c0cc6f0c,0xf5d5d122dfbb1df0,0x2bcc6bcc2b6bfd1d,0xbe22df2bdb2bdb2e,0xb0c6b2b2b6b2b5d2,0x6b5d6bf32df6bdb6,0x2b0c2bbbdbbb2bdb,0x3c00db0cdb0c2b0c,0xcf01cf00101e10e0,0xde0656519f959952,0x1e603fe06e1de09,0x2df0b0080b89b2e,0x10b571dfcb10b128,0xdfa0ba940b11b1e0,0xcfc10b16fc0b4aa1,0x20b220b000b9b00f,0x242df0b1b1e00bcb,0x6fc0b691df10f0b9,0x42df002020fcfc0b,0x642df9008b0df05,0x200260060098b0df,0x2442dffc292342df,0xb01b1b01b01b2fc6,0xb0504e1966fc01b1,0xc90df68588842df2,0xaa742df3b458e1a0,0xd8f48a1df7a1dfa5,0xafe1fcfc3506fc5,0x6b42df942df2b2b5,0xa42df2b62b5c90df,0xe12b62b62bc90df6,0xc656fc563b53b65b,0x80b89b2e03b66fcf,0xcb10b12b02df0b00,0x4411b1e010b371df,0xb55f429f410b1bb9,0x6d1df7c1e3c42df0,0xb20b220b000b3b00,0x40bbb9441b1e00b3,0xf3b33e42df0b470f,0xbb00c002020c91d,0x200260304bb0bb90,0x52df4bb92f42df4,0x301b03b1b3b04233,0x80c2b0504e134340,0xb92e45e1a0bb9858,0xf555f4eb1df4a50b,0x1df0d1df3533352d,0xb3b55e14114de12d,0xb5bbbb3b90c0c2b2,0x12b3394bb9bb2b42,0x3bbb9441e141145e,0x552df54f9f43b5bb,0xb1e1343435f93533,0xb41e1bb3b2b0c2b3,0x33252df39f43bbb3,0x45e141145e11d1df,0x42b333b4bb3bbb2b,0x89b2e034341e1411,0x40b111e07e10080b,0x6952df0b46ca0ba9,0xe1004a1df6c30b3,0xf0e11e0cc6e1003c,0xc52df0e190e1b52d,0x52df0010101160e1,0x9cc0f52df900cc0e,0x1b01b6e10016060,0xc0966d52df01b01b,0xf100cccc11cc03c3,0x66852df3cf99652d,0x162df0020103a1df,0x9cc0262df900cc0,0x61cc191cc1002606,0x66062df060609091,0x338833ab0b3a0b39,0xe31b31b3cb113bc6,0xb3b0b9b0b0e33b1,0xb1b0b1b0bcb0bcb,0xe30b9b30b4433bc3,0xbcb335b331b1b0b2,0x84404ab440e31b35,0x1df0e410e4a01e48,0xe4591df40400e427,0xb3bbc0bbc3b0b32,0xe41b0b1b0b3b0b3b,0xdb1bdb3bcb3b3e33,0x33b33e41bbc3bc2f,0x4bc1e41b9ccb1b1e,0x31b31e41e3a62df3,0xb3434a0b3432e41e,0x1bc6338833ab13a0,0xe380e3111b31b31e,0x1e1a0b2b0b3133b0,0x433a30b41b0b1b0b,0x1b130e13110b0e14,0xb0e31b1e133b331b,0x4201b1b2c3c1b011,0xe13b51b424221b45,0x61b1150055bf11b2,0x11b7e11b1d91df1b,0x1ba1badc1b2ba1b1,0x40e11b0efd1bac0e,0xe11b114b331b4aa,0x414e411e4a4e4144,0x2e41441e135e423e,0xeadcaa1e13e49e1,0x12e35e15e41441e3,0xb4b34348b2338833,0x6bf132e13b734343,0xe3a62df33117323,0x731df4b2e180f138,0xf12ba2ba31e132e1,0x1b1334b33ed22f80,0xe106f0e143341b99,0xb0e34b3130e1ed30,0x4547323603388301,0x350053b5343461b3,0x10b1bcd380e31b1e,0xe31b1d4f1b0b11b,0xa1badc1b2ba0e31b,0x38c319c11b330e1b,0xe4331b1e31b43343,0x1e488440411e4111,0x400e410e410e4a0,0x3b1e130e433e43b4,0x2e133e12e41446e1,0x33e42b3b3bdb2b3b,0x1e41e1411e41e11e,0x1b3c011b32e41e3,0x1b220b221b79f50b,0x5c61df11b2e148f5,0xe1991df1b91b500,0xb81b11b111b6e11b,0xb00f1b1b8bc1b681,0xf00fb0f672dfb0f1,0xe1b31b3b30e11b00,0xb0e11b115b831b30,0x6ba1302ff62df1b1,0xac30bac34b443a4b,0xcb344372271e1443,0x1baf32e1bc0e14a3,0xc3683831311bc31e,0x33b300f33bcc2f3b,0x272df33111b36313,0x4b3bc0e1311380e3,0x25b18133372df0e3,0x29c5b2bfee125c88,0x5b4ba62df5b8c25b,0x1831df6e1a91df4b,0x82e183b5c83b5bde,0x4b8b0f5c772df85c,0xb1818b0f5c872df8,0x2df5b1b8c5b8c1b5,0x5f1e128f4b5b4b27,0x80df4b1e80df2e11,0x22701b3c0334b8ce,0x5443930b931b4437,0x131b7b31b4334500,0x831b2e3182f30b13,0x33b331b1b3bc3683,0x1b1e31b334b19c13,0x80e31b0e31b380e3,0x1b11b14e1b881b0e,0x1bab2df00e1b11b0,0xb1e81bb91df4e1b0,0xdf3e1b11e1b14e1,0xb81b1b86860e1beb,0xe1b81b8bc1b3b1b1,0x2e1b9c1e1b868680,0xf2e1b0e84b8c1c4b,0xd221b01b603e1b77,0x1b000b522df1b0b3,0x661b3d1b91b41f0e,0x61b1b3d1310e0b1b,0xe67b8681b1b61e1b,0xe1b0b0b69c1611b0,0x31b3111b31b635b1,0xa3b88a5b0e364c18,0x3bf1c5b1ce02df5b,0xb8f4c5b4c222df5b,0xbc3b313a5b1a15b3,0x3b1e83b0cf3a5baa,0xf3bc22df3b1c3beb,0x13ab7cab13b33b04,0x83b83b3ab3bab3b3,0xf83b38bc3bc2f83b,0xdfbc8833bc3b3bc2,0x1cf62df83bc3b972,0xf1c1c272df31c54f,0x3bc3b3b372df3301,0xbbc3b331babab1b3,0x112df1b2e830af33,0xf1be61df9c21b26b,0x91df1b01b01b922d,0xdbc2f1b880800e83,0xb1b82b8c2fada1ba,0x1b1be22df1b2b1b2,0x1bbc2b1b1e81b13f,0x81b661b2b3e82bbc,0x72df86bdb6bc2f1e,0x1b861b61b8bc2e87,0xe31e8c2f5e8bc5e8,0x8b4b8b6b212df4b0,0xb97ba22df4b4bf4c,0x3ba3b43491df4c94,0xb82b0e8a8a0e843a,0x7b2bd22df2b6b2b6,0x33e83ab3bab2b32b,0x7b6b672df2b80e38,0x872df2e833b3b36b,0xe87b33b7b3b38833,0x8bc38bc883383af2,0x88330e83833972df,0xe146e1bc3e135e1,0x380e3031132e143,0x4330303352df35e1,0x2f2b3b1e12e41e34,0x33b341e342bbc3bc,0xbc343e141141e11e,0x43441e3a72df3343,0x1449e1041410e434,0x1e48844041e10e4,0x40400e410e410e4a,0x2b91e130e433e43b,0x72df42b442b3b9db,0x1411e41e11e31e4c,0x132e41e343b1e41e,0x2b82b05b04fe104e,0xd05b06fc5b5e1068,0x44ba5ba3b45b41f3,0xb0df6282df2b64e1,0xb0df6382df2b62b7,0xe12b3b62b3b5b2b7,0x66082df5b63b64bb,0x1f66182df5b5b41f,0x2b0508fe102e15b4,0xe1a0cc28588982df,0xaa882df3b454e100,0x1df4781df681dfa5,0x353ab0df582df588,0xb251e1b81dfa81df,0xb5cc2c82dfa82df2,0xb22bcc2b82df2b22,0x523b53b25be12b22,0xbab0df3b782df252,0x41449e1441410e43,0xa01e48844041e10e,0xb40400e410e410e4,0x2b3b1e130e433e43,0xe11e33e42b3b3bdb,0x41e31e41e1411e41,0x82b82b05b0cfe11e,0x3d582df5b5e103b,0xa3b45bc51df3d05b,0x2df2b3b4e144ba5b,0x2df2b3b2bb0f3b09,0xb2b3b5b2bb0f3b19,0x4b3b3b4bbe12b3b3,0xdf5b5b9c3d3d9c5b,0x1b155b12f4b3bf82,0x502c520257252251,0x20e5fd5264f52552,0xac55925a5522cfd5,0x20e525a51df56525,0x7c22e52253544552,0x744441df410e421b,0x4041e31e45225722,0x4f251e244a404848,0x449441e33e45fd26,0xe4522530e433e4ac,0xe435350e42441e31,0x1b2572522511b151,0xdf52552502c5201b,0xb2f520e5b2f522c2,0x95acf5562535522c,0x520e562525751df5,0x92df2e50e2552252,0xc71b6c716c1702f2,0x288b7287826c5b76,0x1e24b4b0e75c725c,0xe70e2374b3776770,0x4b708f572492df20,0xf0f5b274b77224b7,0x1b51b1b54b5b0e27,0x85801b1b51b1b57,0xb2f523c2df565565,0xa3f551557564b0e5,0x3e5657650e253595,0xc265b555b5225656,0x1df1b11b79f521b6,0x2576f72f0f271534,0xb61b1b4b1b6c1b52,0x81c2df85c055b1b1,0x2df251e285ab2f02,0x25c2df7b25b2f24c,0x8f56675b2624bb2f,0xe244ba5a4b45a3f0,0x5272727275626250,0x392df5b225225252,0xb157252255b02f66,0x5205a50dc5202511,0x29fd520e52502c,0x5455441a55151445,0x52151525354455aa,0x9565000e5090219,0x1b15725225250522,0x565085801b1b251,0xbb2f520e52502c52,0x1355151f0f550027,0x225583553520e515,0x61e5060216521515,0x592df05220250065,0xf3b241df3b002df6,0x11b72f032df45f20,0x64f8a02ff62df11b,0xfac64fac8a30fa8,0x30f02c64f3c030f3,0xb30f6c2dffd7b3c2,0x2ab24451c1c66997,0x6d0ea6d0e42abab5,0xf3392df5b292df44,0x17171c661c5b3302,0xf94f5294f051e20f,0x96602f592df660e2,0x2802df202209660e,0xd2002faf2e210e21,0x82006c661c6c999,0x20200200200820,0x20e02002002202c2,0xf242a2a242121e01,0xdf221e00e21212f0,0x20202e202f2e2692,0x2df202209661c020,0x61df2e210e212b0,0x6c339d49942002,0x200200200820082,0xe020304202c2002,0x244121244121e012,0x421e00e21e3792df,0x42233992df244224,0x343a92df40302020,0x6e100ee10110fd,0x21001100820082,0x20202202c200202,0x2a2a242111e0110e,0x21223232f92df24,0xe190e12a2df0e11e,0x2021160e13a2df0,0x3c109664a2df0202,0x232df121ff1df0,0x61072df191b62df1,0xdf07c2df0020201,0x5b0df08c2df9005b,0x92c92df100260609,0x6060909262e92df2,0xc716c139665a2df0,0x32838335b76c76c7,0x330e75c75c5c738b,0xe37323ab73a7335b,0x74433ed32e733ac1,0xc5c33733773e3773,0x41df410e47c80f7,0xe478c7c776c7c744,0x8484041e3272df31,0x80f775c1c744a404,0x3fb33e4730f5c22f,0x1df40400e4ab441e,0x41e33e41e732e425,0xb8c31e41e30e4ed4,0x38034b8c318c1731,0xe7a7adc76ba36308,0x4346734547332330,0x151df5306035ac53,0x3a3742e3217173e3,0xa2df3321e3232443,0xc1c7ceb1e41ea339,0x1e47c23f7c332df7,0xa441e3372df34d2f,0x2e40eadc3ea1e484,0x4644a441e3a34a4a,0xf1c20f1e434e414e,0xe320f32e41441c20,0x1e39a2df30e42441,0x8c1378c71b3b7344,0x838377b703c034b1,0x7441e32337738b32,0x4334500544393793,0xe377167f37131332,0x32f7f0e382e37323,0x2177274d4d73321e,0x27b8283e202068c1,0x72002492df27270e,0x21863e24d797a3f2,0x270e270e27213231,0xdf1123832137231e,0x2df5b5c885c6ea2,0xb5ba31df931dfebe,0x2df58feb1c20f1ce,0xba62df3eba5feb43,0xa5b3abab3352faba,0x85c885c885c8a5c8,0xc22f823830f5c22f,0x2dfed88338b30f25,0xdf5b0e38330f5c9c,0x1dfdaf5bea2df392,0x4b313a5b1a15b3a4,0xc20f551df3a5baed,0x11c31c25f20f20f1,0xb1c20f313ab1c1ab,0x3ab2ab33ab20faba,0x588326f3abedab32,0x8031b51b1b551b1b,0xf56b3f565565085,0xe57755725330e54,0x5630e593535ab55a,0xc1b335530e535445,0xf410e471b7c761b7,0x1b31e451b1b544c5,0x4848404767b71e3,0xe4540f6b3f6544a4,0x754416f410e41e33,0x32e4ab441e31e457,0x1b51e435350e4644,0x858031b51b1b551b,0x30e5a50dc5605650,0x5545475572557253,0x583550055a55454a,0xe04455a35455935,0x2eb0990330530053,0x49009449410e47c2,0x84840020201e31e,0x440e09090044a40,0xe43003004ec0df40,0xdf31e42002449410,0xe0a41e0441e3da2,0x9300400430e430e4,0x12df688632e40330,0x6222df5b68f1c1c3,0xdbf66532df5b24f6,0x86399331babab1b3,0x6840fa6b3f8a5b86,0xf6b3f83840f6b3f8,0xf6ac2df40f883340,0xa2f66392df5b8340,0x1c1c31c66592df5b,0xb2e340f999a2df33,0x5baa66303a5baa65,0x9663030eab06363a,0x22412df066088363,0xe313c42df360064c,0x1e3472df3433410,0x300330e060600202,0x2303034307b36308,0x410e313792df3200,0x330082e3440f0e3,0x1e34400300303040,0xb09903443440e044,0x49410e490097c22e,0xe09090020201e33e,0x4044044a40084840,0x49410e4200230304,0x400a400441e3493e,0x430e41e030300400,0x9c229c06601e430e,0xb6616952df5b6006,0xb0e69c5b4b994b15,0x860e06060020205,0xb06606607b6085b0,0x26612f0f5b200265,0xb2662f0f5b2924b1,0x5b060600360085,0xe046a5ba645b006,0x11e05b0e6cb2df5b,0xe06e12e01012e01e,0xe015e09be0cc2df7,0x2e1012e06a2df014,0xa0e043e094e01e16,0x9901e60030e060e0,0x410e490093b22eb0,0x90020201e3493e49,0x44a40084840e090,0xe42002303044044,0x41400441e33e4941,0x303000e4004004a,0x1e01e430e430e41e,0x412e01012e0101e1,0xf0e0c3f6e01e1411,0xe091e0a0e084e0b4,0x411412e01012e015,0x60e090e041e01e1,0x60e0a0e040e030e,0x28c066034340030e,0xb6616fc5b60068c2,0x6572df5b4b994b15,0xe06060020205b0e,0x606607b6085b0086,0x12f92df5b20025b0,0x5b2625b2924b1266,0x6005b06060036008,0xb0e046a5ba645b00,0xe11e05b0e6eb2df5,0x5e06e12e01012e01,0x2e015e09be0dc2df,0xe060094e06e12e01,0x30e060e0a0e042,0xe41002e101101e6,0x101e10e411e4141,0x40084840e0909001,0x1303044044044a,0x41e1413e41410e41,0x30300400400a4004,0xe01e430e430e41e0,0x412e0a2e03b01e21,0x8ee06331b3b41b99,0x12e029e091e0a0e0,0x6e041e0233241e24,0xe0fb2df61e0a0e04,0x2e10110343400831,0xbc2df0010106e100,0x2b01b02b00dc0df0,0xb01b01b6e10012b0,0x1011061b61b01b01,0x600101003fe1002e,0x2b081b0082b0e060,0x2b002b2b002b607b,0xb0081b03fe10012b,0x1b1b01b01b0031,0x46a1ba641b001b1b,0x95b1e60c2df5b0e0,0x82e0732df01e21e0,0x61b61b91b91b12e0,0xe212e02be0904fe0,0xe043e0ab2df66e07,0x1e60031e0111e0a0,0x3b11b11b63b0e63b,0x602b7c2b08a8a2e6,0x1c66eb1e67b962b0,0x1b0e6eb97c16c17c,0x1b060441b1e601b0,0xdf5b64aa4040ab7c,0x91e69665b33630c2,0xf2e0832df01e21e0,0x6336499412e0862d,0x25e091e0a0e08ee0,0x2332422412e0a2e0,0xa0e042e062e041e0,0x6343640030e060e0,0xe0962df2e01e21e0,0xe0902fe01e61e912,0x5e05e212e082e027,0xe010e0a0e042e06,0x2df01e21e01e6003,0xe62df049941e093,0x6e03c9ce0633612e,0x1e241e026e0a0e08,0x4022332212e0204,0x3434a2e043e066e,0x2e10110e031e0aa0,0x10101e14114100,0xf0b4f2b00b4f0c3f,0x411410012b0304b4,0x53434030609041e1,0xdf2e22b51e2502df,0x50e2b32df51e2361,0x6c1b6c1b6c1b6c1b,0xdc52264f5225a3e2,0x58e285822c2df522,0x2fd1e258b3e256e2,0xb7b64f252525252e,0x22b51e2602df5cd7,0x25200c32df578f2e,0xb1b61b6b1b91b200,0xa264f58b2e250e06,0x2285824c2df522a5,0x2206e2002250e020,0xfd2202050505058b,0x2df2c96664f02020,0xb28b2b6b2c22b270,0x22d32df2c0bf8b28,0x6b996b6b99fd6b2c,0x28b926b7b6b672df,0x422a9aa2242c8b8b,0xdf2c22a9aa220e2c,0x237b325c2df2c851,0xb28b8b2928b8b22c,0x2928b28b28b28b28,0xdf2c229222c92292,0x2dffd1e27b27b221,0xc7b92c7bfd97b96c,0xaf8c2b6b112df792,0xdf786f728b272b78,0xb22f1e87c1f22f32,0x74e8772df86b80f6,0x8e41df702024c2df,0x7a80f22f7880800e,0x628b2282822f22fa,0x4e8280f78b273e82,0x1e822e8272788b82,0x2df4b1e822f5e8ed,0x4b9afb31df2b6b21,0x6be32df88f2e8b2b,0x2df2e83ab6b36b7b,0x5c2df4b0e3883387,0xf41dfd41df94b97b,0xa8a0e843a4ba4b43,0xb38b7b1e8b88b0e8,0xb80e3833e83ab0e8,0x6f2e87b3ab7b7b38,0x8ed388b82c838383,0x88330e838339c2df,0x2b1b822df571b1c7,0xb1e851b1b52b561b,0xdf51e81b84b1b8c1,0xe857756b567673c2,0x860e851e84b71c71,0x586866dc566b3f5a,0x68850e8656568588,0x71e8b3f3e840f1e8,0x61b2b1b922df5722,0x85600042df52b5,0xf51e81b88c1b91b8,0x850052567224c2d,0xf860e851e8272780,0xe066a5a6b3f58c0d,0x8008580e0505861,0xe8b3f80808040f88,0xf4b96f2c2c512df1,0x7b2b4b7b62b6a22d,0x4b8332e839937b66,0xb8b4b7b68b65c2df,0x38332e839937b667,0xe87b463a9aa6641e,0x638984af868a8aa1,0x8980e38362e86396,0x3833ac2df840f386,0x3e02b01e288330e8,0xb1b2b1b2b1b4e02b,0x1e022e022e02b1b2,0x902fe065f0e05e2,0x81e0bc2df61e0a0e,0xb222b1e62e093e08,0x2200200fe2b090e2,0xb29298b22b02b06b,0x92b902626b22b22,0x2b002b002b2b0090,0xa2ba042b060697f,0xb2b2b0a2ba02b2b4,0x67b90e02b032b307,0xf30f612df3e2b996,0xbf7b7b142df1bf30,0x972df81ea4abab4e,0x30f7b7b6c2df8833,0x39c2df81ea4abab4,0x2ea3c4ab3c7b4883,0xdfa8833ac2df846f,0x1e10aa331ea3a590,0x1001007e1003e10,0x690df3b01d2df03b,0xb690df02d2df2b00,0x100ec2df12b02b02,0x609091e1fc2df4e,0x9660d2df06]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 236 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w16,w0,w4,w1,w2,w5,w3],[w17,w0,w4,w1,w2,w5,w3],[w33,w0,w4,w1,w2,w5,w3],[w27,w0,w4,w1,w2,w5,w3],[w14,w0,w4,w1,w2,w5,w3],[w42,w0,w4,w1,w2,w5,w3],[w79,w0,w4,w1,w2,w5,w3],[w59,w0,w4,w1,w2,w5,w3],[w30,w0,w4,w1,w2,w5,w3],[w6,w0,w4,w1,w2,w5,w3],[w39,w0,w4,w1,w2,w5,w3],[w13,w0,w4,w1,w2,w5,w3],[w0,w4,w11,w1,w2,w5,w3],[w0,w4,w31,w1,w2,w5,w3],[w0,w4,w9,w1,w2,w5,w3],[w0,w4,w1,w35,w2,w5,w3],[w0,w4,w1,w18,w2,w5,w3],[w0,w4,w1,w2,w66,w5,w3],[w0,w4,w1,w2,w7,w5,w3],[w0,w1,w2,w10,w5,w3],[w0,w1,w2,w5,w8,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 236) (nx := stop_x_8) (decHints stop_P 1903 [0x8080a089f62f91f,0xf2108b104f101f0a,0x110c91dfb91dff3,0x681f0f8f9a0a9e0f,0xf1e103c105cf6808,0x1f2fd3f0e1062f91,0x5f002010161e3f19,0x65f065f023f13f6,0x3f26060965f072f9,0x21f191a1f1e2f000,0x6060b4f9b4f09161,0x1d5f101f0966b1f0,0x1df82f47f106c1df,0x2a08080a0871df77,0xa0a9c1f01108b43f,0xf6808633f0aa1df9,0xfd4f1e108b10ba1d,0x4f191c5f1e2f0024,0x4f08b02001001613,0x8b063f8b000e8b0f,0xe1043f28b08b08b,0x8b1e4f8b18b18b8b,0x6653f060609098b1,0xbff5f10115fe0f09,0xea0a090fadc0a07,0xa0a91df21012c1f0,0xf38083e5f0aa2f4a,0x3f92f2205f0aa0d8,0x6f83f40ea473f009,0xa0dc00a0a044f330,0xa030a4a016f0ea00,0x325f40ea54f42002,0xf403061ea0a2f423,0x1c11df81f0a34367,0x80a0271dfa11df10,0x1df2101233f0a080,0xdf9a0a9e5f088099,0x77f08801d87f67a1,0x1df0af001aff9f22,0x801d881d26f99b1,0xf8009a0df03af008,0x80089a0df0121d,0x1df1d2922af20028,0x87f6090921d88e1,0x183e11d881d81d88,0x1dbf0e1e8f3e1a0e,0xe180e1ebf0e1a0e,0xb8b1e18b06fe1fbf,0x2b8b2b8b8b431df2,0xb8b2b8b2b8b8b66f,0x7f1e1d7f6e135f12,0x2f12ff7f92f3b3be,0xe13b12f3b56ff9f1,0x89f7e1aa1e190f84,0x80e1b81df0e1a0e1,0xe1d3fde1c81df0e1,0xdf3b3bbaf2b3b3b9,0x3b041df2b3b2b970,0x12b3b2b3b2b970df,0xf9af73f3b3b8af9e,0x41f3baaf0af41f41,0xe1490fa0e140e13b,0xf0e140e140e14aa0,0x571df0e14ab1df09,0xf1148114a14671df,0xa2e146e1a1e1a81d,0xa40eadcaa2e131e1,0xe141141e1a33a41e,0x33441df83f40ea41,0x1a0e183e1343426f,0x1371df0e10b1df8e,0x11d11081df0e1a0e,0x184e19c0dfae181e,0xa0df3b841df83b1e,0xa0df3b941df83b8a,0x4f3b3bdaf9e12e8a,0x1e11d881d1d881d4,0x1f0e118f3e180e1a,0xdf0e1a0e128f0e10,0x8b8b0bfe180e1751,0x4e8bc51df2e8b48f,0x5f42f42f851df9e1,0x1df77fd1fd1feaf0,0x2f91f42fd1fd1fa5,0x90f83bf0cabb65f6,0xf151dfaa89fbb80c,0x1a31df931df1e118,0xac61dfbb45f76f0e,0xdfc41dfb41dfabba,0xfc68ffafe41dfd41,0xbb051dff41df8fc8,0xbf0e1cc1cc0e10c1,0xb1361df1162f91f6,0xb0c11bb1fc178f1b,0xfbb5bfe61df0c0cb,0xfbb4bfbbbb0c0c89,0xf0bf0cbb0cbbbb89,0xbb188f124fd4f186,0xf1ebb1bf1fc196f1,0xb2bf1affcfca6f93,0xfadcaa40eabbfcb,0xf3b141128f42ea49,0x42b1df3b45f4831d,0x8f4114341df3be0f,0xea1aa41df384839,0xa0e1f2f1361df2e1,0xa11a10e319bf140e,0xa33a41ea40eadc0e,0x4aa1a8f41c5f1abf,0xf33cbf4aa4131bbf,0xe8abc0e83434b11d,0xe1751df551dfabc1,0x61df731df631df1,0x1f71f7cf681df68f,0xc98f8bf241dfcaf8,0xe108f541dfabcab,0xe3f178f2e10e81bc,0x10e80e10ebc19bf1,0xbc881df8bc811bc1,0xbc981df8bc8a30df,0xdf81d88bc88a30df,0xbc1281df134f1181,0x1df11d81381df1d1,0x581df1d06fbcbc48,0xd1d88781df0e1d88,0x1118f251df18b121,0xbf35f118b1e14af2,0xfd1abf103f2186f0,0xf82a2102f1181df1,0x1282a8ba290fbb1d,0x220e8b219f28b221,0x8b28b28b8b229f8b,0x8f091df0e18b43f2,0x91dfd21df2afda2b,0xc7f2802f82591df2,0x18b18b1143f28b11,0xf2fd2691df18b18b,0x2ffd0cf202f2791d,0xfac1128f41a1afd0,0xf41a1f188f2e1497,0xa4131281df4aa1a8,0xa11aa41ea90fdc0e,0xa33a43ea40eadc0e,0x1f47b1dfacb8f41e,0x4831cf41146afacc,0xea0e18b18b7af38,0xf54f40ea41318b14,0xba343b6f42af332c,0x6f11751df38f1818,0x6fd7f118b1e146f3,0xf1d1ed1bbf121f19,0x8b88a8b11d81381d,0x1df88b881818b88a,0xb8b39f88b88b8beb,0x91df1e88b888b888,0x5f8b1df3cf591df3,0xfd91df5afa7f33fb,0xb21dfb7faedaed1c,0x8b1e4f8b8b18b0e1,0x1888b80e1ed8b8b1,0x1d81d25fededc6f1,0x83a1df1de11df1d8,0xbcf851df1ea1d1d8,0x14f91945f4e7fbcf,0xdf4aa48af991bf14,0xc0ea41eadaf33481,0xeadc0ea41ea90fd,0x919b8f4a33a41ea4,0x4bcf99691df14d9f,0xf40eabcf33c6f4aa,0x21df384834cf4aa2,0x34933c8fa2f42ea2,0xff0ff0feaf688634,0xdfa5f61668f58ff7,0xfcbf9af66a6f1b31,0x81df1d441df40f40,0xf88a686861d1d885,0x8a490dfa690f0c1d,0xf868490df68cf868,0x491df2e8490df69c,0xf1f0f57f616591df,0xf40f2cff0f66791d,0xdf0e81d881df0f40,0xe9f6a40fa64cf4a1,0xd8640f6c8f1d87f6,0x88a1df1d87f60e81,0x6bf3e101101d1d8,0xb049f03b01010be1,0x801010a008a0df3,0x2b02b8a0df059f2b,0x8e10100e10012b0,0x1df106060909165f,0x1df6cf0e10a1101b,0x66d6f101d80e103b,0xf20f20fa51df1ea9,0xf4aafb1fd6f2bf56,0x4aa414d2fab1ab98,0x3ea1d1d33781df1d,0xea90fdc0ea40eadc,0xea4aa55f0ea4a41,0x20f53f20f0cfaa33,0xf41452fab1ab1cf4,0xd333a1df1d40eab6,0xab9b1dfab4cf41d1,0xd67f40ea4e5f461f,0x3a841d1d338a1df1,0x8b8b48fa384aa3aa,0x49f5bfe61df431df,0xf8890fbaf23f13f,0xdf88881dfdcaadc9,0x90f8bf4f8b19f841,0x8eb1df8baadc8b88,0x88cfdcaadc0ea8b8,0xadc2e81ea90f3af8,0xbf66f8b8bc51dfa8,0xf5ea041df72f59f4,0x8b29f941df88981d,0xa8b8839f5ea8b63f,0x9cf411df2ea16f2e,0x7ea55f1ea121df88]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 21 = stop_d_9.length := rfl
def stop_d_10:=[[w0,w4,w1,w2,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 21) (nx := stop_x_9) (decHints stop_P 64 [0xf8b8bd3fa90f90fa,0x2f71fd2fb1f91fe0,0xe2f1d1df2f81faa6,0xdfa13f90fa8ba8ba,0x10dfa72faa90f710,0x2f8be3f90fa1daa7,0xd8bf3f8baa03f8b5,0x1d21f61faaa1f8b1,0xa1da04f01f1d]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 11891180653401560525
def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [11]⟩, ⟨.or, [4, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [5, 9]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 0) (p1 := 1) (p2 := 3) (p3 := 11) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127374__k13

theorem PEqualNP.Outside.V_meta_127374__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11891180653401560525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11891180653401560525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127374__k13.upper, PEqualNP.Outside.V_meta_127374__k13.lower⟩
