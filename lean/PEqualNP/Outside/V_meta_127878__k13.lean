import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127878__k13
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

def A : Nat := 0xcccc
def B : Nat := 0xc0c0c0c
def C : Nat := 0x44cc0000
def D : Nat := 0x44cc40c0
def E : Nat := 0x44cc44cc
def F : Nat := 0x50f050f0
def G : Nat := 0x54fc54fc
def H : Nat := 0x55ff0000
def I : Nat := 0x55ff44cc
def J : Nat := 0x55ff50f0
def K : Nat := 0xcccc0000
def L : Nat := 0xccccc0c0
def M : Nat := 0xcccccccc
def N : Nat := 0xcfcf0000
def O : Nat := 0xf0f0f0f0
def P : Nat := 0xfcfcf0f0
def Q : Nat := 0xfcfcfcfc
def R : Nat := 0xff00ff00
def S : Nat := 0xffff0000
def T : Nat := 0xffffcccc
def U : Nat := 0xfffff0f0
def V : Nat := 0xc0c00000c0c
def X : Nat := 0xc0c44cc4ccc
def Y : Nat := 0x888844cccccc
def Z : Nat := 0xa0a050f0f0f0
def AA : Nat := 0xaaaa0000aaaa
def AB : Nat := 0xaaaa0000eeee
def AC : Nat := 0xaaaa0022aaaa
def AD : Nat := 0xaaaa00a0aaaa
def AE : Nat := 0xaaaa00aaaaaa
def AF : Nat := 0xaaaa44cceeee
def AG : Nat := 0xaaaa50f0fafa
def AH : Nat := 0xaaaa55ffaa00
def AI : Nat := 0xcccc00008800
def AJ : Nat := 0xcccc0000cccc
def AK : Nat := 0xcccc40c0cccc
def AL : Nat := 0xcccc44cccccc
def AM : Nat := 0xeeee0000eecc
def AN : Nat := 0xf0f00000f0f0
def AO : Nat := 0xf0f050f0f0f0
def AP : Nat := 0xf0f055fff0f0
def AQ : Nat := 0xfcfc0000fcfc
def AR : Nat := 0xfcfc54fcfcfc
def AS : Nat := 0xff000000ff00
def AT : Nat := 0xffff0000aa00
def AU : Nat := 0xffff0000cccc
def AV : Nat := 0xffff0000eecc
def AW : Nat := 0xffff0000f0f0
def AX : Nat := 0xffff44cceecc
def AY : Nat := 0xffff50f0faf0
def AZ : Nat := 0xffff55ffaa00
def BA : Nat := 0xa000a000a000a0
def BB : Nat := 0xaa00aa00aa00aa
def BC : Nat := 0xcc00cc00cc00cc
def BD : Nat := 0xf000f000f000f0
def BE : Nat := 0xa0a0a0a0a0a0a0a
def BF : Nat := 0xa0a0a0a0aaa0a0a
def BG : Nat := 0xa0a0a0a4ece4ece
def BH : Nat := 0xa0a0a0a5fff0a0a
def BI : Nat := 0xaaa0aaa0aaa0aaa
def BJ : Nat := 0xc000c000c000c00
def BK : Nat := 0xc0c00000c0c0000
def BL : Nat := 0xc0c00004ccc44cc
def BM : Nat := 0xc0c0c0c08000800
def BN : Nat := 0xc0c0c0c0c0c0c0c
def BO : Nat := 0xc0c0c0c4ccc4ccc
def BP : Nat := 0xc0ccccc0c0ccccc
def BQ : Nat := 0xcae0cae0cae0cae
def BR : Nat := 0xccc0ccc0ccc0ccc
def BS : Nat := 0xf000f000f000f00
def BT : Nat := 0xf0f00000f0f0000
def BU : Nat := 0xf0f00004fcf44cc
def BV : Nat := 0xf0f00005fff0000
def BW : Nat := 0xf0f0f0f0a000a00
def BX : Nat := 0xf0f0f0f0c0c0000
def BY : Nat := 0xf0f0f0f0e0c0e0c
def BZ : Nat := 0xf0f0f0f0f0f0000
def CA : Nat := 0xf0f0f0f5af05af0
def CB : Nat := 0xf0f0f0f5fff0a00
def CC : Nat := 0xf0fffff0a00aa00
def CD : Nat := 0x1010101010101010
def CE : Nat := 0x1100110011001100
def CF : Nat := 0x1111555500000000
def CG : Nat := 0x1111555544cc44cc
def CH : Nat := 0x15150000153f0000
def CI : Nat := 0x2020aaaa2020aaaa
def CJ : Nat := 0x2222222222222222
def CK : Nat := 0x2222aaaa2200aa00
def CL : Nat := 0x2222aaaa2222aaaa
def CM : Nat := 0x2222aaaa66cceecc
def CN : Nat := 0x22aa22aa22aa22aa
def CO : Nat := 0x2a2a2a2a2a002a00
def CP : Nat := 0x2a2a2a2a2a2a2a2a
def CQ : Nat := 0x2a2aaaaa2a22aa22
def CR : Nat := 0x3000300030003000
def CS : Nat := 0x3030303030303030
def CT : Nat := 0x3030303031333030
def CU : Nat := 0x3030303074fc74fc
def CV : Nat := 0x3030303075ff3030
def CW : Nat := 0x30303030fcfc3030
def CX : Nat := 0x3030baba3030baba
def CY : Nat := 0x3030f0f03030b030
def CZ : Nat := 0x3030f0f03030f0f0
def DA : Nat := 0x3030f0f070f0f0f0
def DB : Nat := 0x3030fafa3030faf0
def DC : Nat := 0x3030fafa3030fafa
def DD : Nat := 0x3030ffff2000aa00
def DE : Nat := 0x3030ffff3030ba30
def DF : Nat := 0x30f030f030f030f0
def DG : Nat := 0x3232fafa2200aa00
def DH : Nat := 0x3232fafa3230faf0
def DI : Nat := 0x3300330033003300
def DJ : Nat := 0x3333000033330000
def DK : Nat := 0x333300003f3f0000
def DL : Nat := 0x3333000077ff0000
def DM : Nat := 0x3333000077ff44cc
def DN : Nat := 0x3333111122000000
def DO : Nat := 0x3333303033333030
def DP : Nat := 0x3333303077ff70f0
def DQ : Nat := 0x3333333322002200
def DR : Nat := 0x3333333333330000
def DS : Nat := 0x3333333366cc66cc
def DT : Nat := 0x3333333377ff2200
def DU : Nat := 0x33333f3f22002a00
def DV : Nat := 0x3333cccc77ff8800
def DW : Nat := 0x3333ffff2200aa00
def DX : Nat := 0x3333ffff2200eecc
def DY : Nat := 0x3333ffff3030f0f0
def DZ : Nat := 0x3333ffff3230faf0
def EA : Nat := 0x3333ffff66cceecc
def EB : Nat := 0x37370000373f0000
def EC : Nat := 0x3b3b00003b3b0000
def ED : Nat := 0x3f003f003f003f00
def EE : Nat := 0x3f3f00003b330000
def EF : Nat := 0x3f3f00003f3f0000
def EG : Nat := 0x3f3f15152a000000
def EH : Nat := 0x3f3f2a2a3f3f2a00
def EI : Nat := 0x3f3f33332a002200
def EJ : Nat := 0x3f3f3f3f2a002a00
def EK : Nat := 0x3f3f3f3f3f3f0000
def EL : Nat := 0x3f3f3f3f3f3f2a00
def EM : Nat := 0x4444000044cc0000
def EN : Nat := 0x4444444444444444
def EO : Nat := 0x4444444444cc44cc
def EP : Nat := 0x4444cccc4444cccc
def EQ : Nat := 0x44cc44cc44cc44cc
def ER : Nat := 0x4545000045cf0000
def ES : Nat := 0x4f444f444f444f44
def ET : Nat := 0x5000500050005000
def EU : Nat := 0x5050505050505050
def EV : Nat := 0x5050505050f050f0
def EW : Nat := 0x50f050f050f050f0
def EX : Nat := 0x5500550055005500
def EY : Nat := 0x5555000055ff0000
def EZ : Nat := 0x5555555500000000
def FA : Nat := 0x5f5f00005f5f0000
def FB : Nat := 0x7070707070707070
def FC : Nat := 0x7777000077770000
def FD : Nat := 0x8080808080808080
def FE : Nat := 0x8080aaaa8080aaaa
def FF : Nat := 0x8888000088880000
def FG : Nat := 0x8888888888888888
def FH : Nat := 0x8888aaaa8800aa00
def FI : Nat := 0x8a8a00008a8a0000
def FJ : Nat := 0x8a8a8a8a8a008a00
def FK : Nat := 0xa000a000a000a000
def FL : Nat := 0xa0a0a0a0a0a0a0a0
def FM : Nat := 0xa0aaa0aaa0aaa0aa
def FN : Nat := 0xa0f0a0f0a0f0a0f0
def FO : Nat := 0xa2a2a2a2a2a2a2a2
def FP : Nat := 0xa8a8a0a0a8a8a0a0
def FQ : Nat := 0xaa00aa00aa00aa00
def FR : Nat := 0xaa0aaa0aaa0aaa0a
def FS : Nat := 0xaaa0aaa0aaa0aaa0
def FT : Nat := 0xaaaa0000aaaa0000
def FU : Nat := 0xaaaaaaaaaa00aa00
def FV : Nat := 0xaaaaaaaaaa00aaaa
def FW : Nat := 0xaaaaaaaaaa22aa22
def FX : Nat := 0xaaaaaaaaaaaaaaaa
def FY : Nat := 0xaaaaaaaaeeeeeeee
def FZ : Nat := 0xaf00af00af00af00
def GA : Nat := 0xafaaafaaafaaafaa
def GB : Nat := 0xb0a0b0a0b0a0b0a0
def GC : Nat := 0xb0b0b0b0b0b0b0b0
def GD : Nat := 0xb300b300b300b300
def GE : Nat := 0xb8b83030b8b83030
def GF : Nat := 0xbababababa30ba30
def GG : Nat := 0xbabababababababa
def GH : Nat := 0xbbaabbaabbaabbaa
def GI : Nat := 0xbbbb0000bb330000
def GJ : Nat := 0xbbbbaaaabb33aa00
def GK : Nat := 0xbfbfaaaabf3faa00
def GM : Nat := 0xc000c000c000c000
def GN : Nat := 0xc0c00000c0c040c0
def GO : Nat := 0xc0c00000c4cc0000
def GP : Nat := 0xc0c00000c4cc44cc
def GQ : Nat := 0xc0c0c0c0c0c0c0c0
def GR : Nat := 0xc0c0c0c0c0c0cccc
def GS : Nat := 0xc0c0c0c0c4ccc0c0
def GT : Nat := 0xc0c0c0c0c4ccc4cc
def GU : Nat := 0xc0c0c0c0ccccc0c0
def GV : Nat := 0xc0c0c0c0d5ffc0c0
def GW : Nat := 0xc0c0c8c8c0c0c8c8
def GX : Nat := 0xc0c0cccc80008800
def GY : Nat := 0xc0c0ccccc0c0cccc
def GZ : Nat := 0xc0c0eaea8000aa00
def HA : Nat := 0xc0c0eaeac0c0eaea
def HB : Nat := 0xc0c0ffff8000aa00
def HC : Nat := 0xc0c0ffffc0c0eac0
def HD : Nat := 0xc0ccc0ccc0ccc0cc
def HE : Nat := 0xc0f0c0f0c0f0c0f0
def HF : Nat := 0xc4c4c4c4c4c4c4c4
def HG : Nat := 0xc8c8c0c0c8c8c0c0
def HH : Nat := 0xc8c8c8c8c8c0c8c0
def HI : Nat := 0xcc00cc00cc00cc00
def HJ : Nat := 0xcccc000088000000
def HK : Nat := 0xcccc0000cccc0000
def HL : Nat := 0xcccc0000cccc0c0c
def HM : Nat := 0xcccc0000cccc44cc
def HN : Nat := 0xcccc0000ccccc0c0
def HO : Nat := 0xcccc0000dcfc50f0
def HP : Nat := 0xcccc0000ddff0000
def HQ : Nat := 0xcccc0808cccc0808
def HR : Nat := 0xcccc444488000000
def HS : Nat := 0xcccc4444cccc4444
def HT : Nat := 0xcccc8888cccc8800
def HU : Nat := 0xccccc0c088008000
def HV : Nat := 0xccccc0c0ccccc0c0
def HW : Nat := 0xcccccc00cccccc00
def HX : Nat := 0xcccccccc0000cccc
def HY : Nat := 0xcccccccc88008800
def HZ : Nat := 0xcccccccc88008c0c
def IA : Nat := 0xcccccccc8800cccc
def IB : Nat := 0xcccccccc8c0c8800
def IC : Nat := 0xcccccccc8c0c8c0c
def ID : Nat := 0xccccccccc0c0c0c0
def IE : Nat := 0xccccccccc8c0c8c0
def IF : Nat := 0xcccccccccccc0000
def IG : Nat := 0xcccccccccccc8800
def IH : Nat := 0xccccccccccccc0c0
def II : Nat := 0xcccccccccccccccc
def IJ : Nat := 0xccccccccddff8800
def IK : Nat := 0xccccccccddffcccc
def IL : Nat := 0xccccffff8800aa00
def IM : Nat := 0xccccffffccccaa00
def IN : Nat := 0xccccffffcccceecc
def IO : Nat := 0xcece0a0acece0a0a
def IP : Nat := 0xcf00cf00cf00cf00
def IQ : Nat := 0xcfcccfcccfcccfcc
def IR : Nat := 0xcfcf0000cfcf0000
def IS : Nat := 0xcfcf0f0fcecc0a00
def IT : Nat := 0xcfcf45458a000000
def IU : Nat := 0xcfcf8a8acfcf8a00
def IV : Nat := 0xcfcfc0c0cfcfc0c0
def IW : Nat := 0xcfcfcccc8f0f8800
def IX : Nat := 0xcfcfcfcf8a008a00
def IY : Nat := 0xcfcfcfcfcecccecc
def IZ : Nat := 0xcfcfcfcfcfcf0000
def JA : Nat := 0xcfcfcfcfcfcf8a00
def JB : Nat := 0xdcdcdcdcdcdcdcdc
def JC : Nat := 0xddccddccddccddcc
def JD : Nat := 0xdddd0000dddd0000
def JE : Nat := 0xdddd555588000000
def JF : Nat := 0xdfdf55558a000000
def JG : Nat := 0xe0e0e0e0e0e0e0e0
def JH : Nat := 0xeaea0000eac00000
def JI : Nat := 0xeaeaeaeaeac0eac0
def JJ : Nat := 0xeaeaeaeaeaeaeaea
def JK : Nat := 0xee00ee00ee00ee00
def JL : Nat := 0xeeaaeeaaeeaaeeaa
def JM : Nat := 0xeeee0000eecc0000
def JN : Nat := 0xeeeeaaaaeeccaa00
def JO : Nat := 0xeeeeaaaaeeeeaaaa
def JP : Nat := 0xeeeeeeeeeecceecc
def JQ : Nat := 0xeeeeeeeeeeeeeeee
def JR : Nat := 0xefccefccefccefcc
def JS : Nat := 0xefefaaaaefcfaa00
def JT : Nat := 0xf000f000f000f000
def JU : Nat := 0xf0f00000f0f00000
def JV : Nat := 0xf0f00000f5ff0000
def JW : Nat := 0xf0f000f0f0f000f0
def JX : Nat := 0xf0f05050a0000000
def JY : Nat := 0xf0f0d0d0e0c0c0c0
def JZ : Nat := 0xf0f0f0f0a000a000
def KA : Nat := 0xf0f0f0f0a000f0f0
def KB : Nat := 0xf0f0f0f0e0c0e0c0
def KC : Nat := 0xf0f0f0f0f0f0f0f0
def KD : Nat := 0xf0f0f0f0f4fcf4fc
def KE : Nat := 0xf0f0f0f0f5fff0f0
def KF : Nat := 0xf0f0f0f0fcfcf0f0
def KG : Nat := 0xf0f0f0f0fcfcfcfc
def KH : Nat := 0xf0f0f0f0fffff0f0
def KI : Nat := 0xf0f0fafaa000aa00
def KJ : Nat := 0xf0f0fafaa000aaaa
def KK : Nat := 0xf0f0fafab030ba32
def KL : Nat := 0xf0f0fafae0c0eac8
def KM : Nat := 0xf0f0fafaf0f0fafa
def KN : Nat := 0xf0f0fafaf0f2fafa
def KO : Nat := 0xf0f0fcfcf0f0fcfc
def KP : Nat := 0xf0f0ffffa000aa00
def KQ : Nat := 0xf2f2f2f2f2f2f2f2
def KR : Nat := 0xf300f300f300f300
def KS : Nat := 0xf5f50000f5f50000
def KT : Nat := 0xf5f5f5f5a000a000
def KU : Nat := 0xf7f7f5f5b333a000
def KV : Nat := 0xf8f8f0f0f8f8f0f0
def KW : Nat := 0xf8f8f8f8f8f8f8f8
def KX : Nat := 0xf8f8fafaf8f0faf0
def KY : Nat := 0xfaaafaaafaaafaaa
def KZ : Nat := 0xfafa0000faf00000
def LA : Nat := 0xfafaaaaafaf0aa00
def LB : Nat := 0xfafaf0f0fafaf0f0
def LC : Nat := 0xfafafafafaf0faf0
def LD : Nat := 0xfafafafafaf2faf2
def LE : Nat := 0xfafafafafafafafa
def LF : Nat := 0xfcccfcccfcccfccc
def LG : Nat := 0xfcf0fcf0fcf0fcf0
def LH : Nat := 0xfcfc0000fcfc0000
def LI : Nat := 0xfcfcf0f030303030
def LJ : Nat := 0xfcfcf0f03030f0f0
def LK : Nat := 0xfcfcf0f0ccccc0c0
def LL : Nat := 0xfcfcf0f0eccce0c0
def LM : Nat := 0xfcfcf0f0f8f0f0f0
def LN : Nat := 0xfcfcf0f0fcfcf0f0
def LO : Nat := 0xfcfcfcfca800a800
def LP : Nat := 0xfcfcfcfca800fcfc
def LQ : Nat := 0xfcfcfcfcf8f0f8f0
def LR : Nat := 0xfcfcfcfcfcfcfcfc
def LS : Nat := 0xfdfdf5f5eccca000
def LT : Nat := 0xff000000ff000000
def LU : Nat := 0xff00ff00ff00ff00
def LV : Nat := 0xffa0ffa0ffa0ffa0
def LW : Nat := 0xffccffccffccffcc
def LX : Nat := 0xfff0f0f0fff0f0f0
def LY : Nat := 0xfff0fff0fff0fff0
def LZ : Nat := 0xffff00000f0f0000
def MA : Nat := 0xffff000033330000
def MB : Nat := 0xffff0000aa000000
def MC : Nat := 0xffff0000af0f0000
def MD : Nat := 0xffff0000bb330000
def ME : Nat := 0xffff0000cccc0000
def MF : Nat := 0xffff0000eecc0000
def MG : Nat := 0xffff0000eecc44cc
def MH : Nat := 0xffff0000f0f00000
def MI : Nat := 0xffff0000faf00000
def MJ : Nat := 0xffff0000ffff0000
def MK : Nat := 0xffff0000ffff44cc
def ML : Nat := 0xffff0000ffff50f0
def MM : Nat := 0xffff0000ffffcccc
def MN : Nat := 0xffff0000fffff0f0
def MO : Nat := 0xffff00ccffff00cc
def MP : Nat := 0xffff0a0aaa000a00
def MQ : Nat := 0xffff0a0aaa0a0a0a
def MR : Nat := 0xffff0a0abb330a02
def MS : Nat := 0xffff0a0aeecc0a08
def MT : Nat := 0xffff0a0affff0a0a
def MU : Nat := 0xffff0f0faa000a00
def MV : Nat := 0xffff2222ffff2222
def MW : Nat := 0xffff3030ba303030
def MX : Nat := 0xffff3030ffff3030
def MY : Nat := 0xffff3333aa002200
def MZ : Nat := 0xffff5555aa000000
def NA : Nat := 0xffff5555ba301010
def NB : Nat := 0xffff5555eac04040
def NC : Nat := 0xffff5555eecc4444
def ND : Nat := 0xffff5555ffff0000
def NE : Nat := 0xffff7575ba303030
def NF : Nat := 0xffff8888ffff8888
def NG : Nat := 0xffffa0a0ffffa0a0
def NH : Nat := 0xffffaaaaffffaa00
def NI : Nat := 0xffffaaaaffffaa22
def NJ : Nat := 0xffffaaaaffffaaaa
def NK : Nat := 0xffffc0c0eac0c0c0
def NL : Nat := 0xffffc0c0ffffc0c0
def NM : Nat := 0xffffccccaa008800
def NN : Nat := 0xffffccccaa00cccc
def NO : Nat := 0xffffcccceecccccc
def NP : Nat := 0xffffccccffff8800
def NQ : Nat := 0xffffccccffffcccc
def NR : Nat := 0xffffd5d5eac0c0c0
def NS : Nat := 0xffffddddeecccccc
def NT : Nat := 0xfffff0f0aa00a000
def NU : Nat := 0xfffff0f0bb33b030
def NV : Nat := 0xfffff0f0faf0f0f0
def NW : Nat := 0xfffff0f0fffff0f0
def NX : Nat := 0xffffff00ffffff00
def NY : Nat := 0xffffffff00000000
def NZ : Nat := 0xffffffff0000cccc
def OA : Nat := 0xffffffff0000f0f0
def OB : Nat := 0xffffffff00aa00aa
def OC : Nat := 0xffffffff0c0c0000
def OD : Nat := 0xffffffff0f0f0000
def OE : Nat := 0xffffffff30303030
def OF : Nat := 0xffffffff33330000
def OG : Nat := 0xffffffff3f3f0000
def OH : Nat := 0xffffffffaa00aa00
def OI : Nat := 0xffffffffaa00eecc
def OJ : Nat := 0xffffffffaa00faf0
def OK : Nat := 0xffffffffaf0faa00
def OL : Nat := 0xffffffffba30ba30
def OM : Nat := 0xffffffffbb33aa00
def ON : Nat := 0xffffffffc0c0c0c0
def OO : Nat := 0xffffffffc0c0cccc
def OP : Nat := 0xffffffffcccc0000
def OQ : Nat := 0xffffffffccccc0c0
def OR : Nat := 0xffffffffcccccccc
def OS : Nat := 0xffffffffcfcf0000
def OT : Nat := 0xffffffffeac0eac0
def OU : Nat := 0xffffffffeeccaa00
def OV : Nat := 0xffffffffeecceac0
def OW : Nat := 0xffffffffeecceecc
def OX : Nat := 0xffffffffefcfaa00
def OY : Nat := 0xfffffffff0f00000
def OZ : Nat := 0xfffffffff0f0f0f0
def PA : Nat := 0xfffffffffaf0aa00
def PB : Nat := 0xfffffffffaf0faf0
def PC : Nat := 0xffffffffff00ff00
def PD : Nat := 0xffffffffffff0000
def PE : Nat := 0xffffffffffffaa00
def PF : Nat := 0xfffffffffffff0f0
def n0_T : Nat := 0x6e6e6e6e6e6e6e6e
def n0_R : List Nat := [0,1,2]
def n0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t :=
  mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [2,4,8,32,64]
def n0_QM : List Nat := [1,16,0x80]
def n0_C16 := toC16 n0_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 7 5 3 8 0x1249 0x7fff n0_PM n0_QM n0_C16 [] := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_h : List Nat := []
def n0_d1 := [[FO,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l1 : LevelN true n0_T 1 n0_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n0_cfg (LevelN_nil true n0_T 0) rfl rfl (by decide +kernel)
def n0_x1 := toC16 n0_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len1 : 1 = n0_d1.length := by decide +kernel
def n0_d2 := [[FL,FX,II],[BE,FX,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l2 : LevelN true n0_T 2 n0_d2 :=
  levelStep_fast (nl := 1) (nx := n0_x1) (hintWords 2 512 [1]) n0_cfg n0_l1 n0_len1 rfl (by decide +kernel)
def n0_x2 := toC16 n0_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len2 : 2 = n0_d2.length := by decide +kernel
def n0_d3 := [[FX,II,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3 : LevelN true n0_T 3 n0_d3 :=
  levelStep_fast (nl := 2) (nx := n0_x2) (hintWords 4 256 [0xe4]) n0_cfg n0_l2 n0_len2 rfl (by decide +kernel)
def n0_x3 := toC16 n0_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_len3 : 1 = n0_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 :=
  lowSearch n0_B n0_l3 (by decide +kernel)
def n1_T : Nat := 0x2e2e2e2e2e2e2e2e
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t :=
  mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [2,4,8,32]
def n1_QM : List Nat := [1,16,64,0x80]
def n1_C16 := toC16 n1_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 15 4 4 16 0x1111 0xffff n1_PM n1_QM n1_C16 [] := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_h : List Nat := []
def n1_d2 := [[FX,II,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2 : LevelN true n1_T 2 n1_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n1_cfg (LevelN_nil true n1_T 1) rfl rfl (by decide +kernel)
def n1_x2 := toC16 n1_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_len2 : 1 = n1_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 3 :=
  lowSearch n1_B n1_l2 (by decide +kernel)
def n2_T : Nat := 0x2c2c2c2c2c2c2c2c
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t :=
  mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [4,8,32]
def n2_QM : List Nat := [1,2,16,64,0x80]
def n2_C16 := toC16 n2_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 31 3 5 32 0x421 0x7fff n2_PM n2_QM n2_C16 [] := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_h : List Nat := []
def n2_d1 := [[II,JG],[JB,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l1 : LevelN true n2_T 1 n2_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n2_cfg (LevelN_nil true n2_T 0) rfl rfl (by decide +kernel)
def n2_x1 := toC16 n2_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len1 : 2 = n2_d1.length := by decide +kernel
def n2_d2 := [[II,JQ,KC],[CJ,II,KC],[FL,II,KC],[EU,II,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2 : LevelN true n2_T 2 n2_d2 :=
  levelStep_fast (nl := 2) (nx := n2_x1) (hintWords 2 512 [2]) n2_cfg n2_l1 n2_len1 rfl (by decide +kernel)
def n2_x2 := toC16 n2_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len2 : 4 = n2_d2.length := by decide +kernel
def n2_d3 := [[FX,II,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l3 : LevelN true n2_T 3 n2_d3 :=
  levelStep_fast (nl := 4) (nx := n2_x2) (hintWords 4 256 [0xe4]) n2_cfg n2_l2 n2_len2 rfl (by decide +kernel)
def n2_x3 := toC16 n2_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_len3 : 1 = n2_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 4 :=
  lowSearch n2_B n2_l3 (by decide +kernel)
def n3_T : Nat := 0x2ac82ac82ac82ac8
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s0 : SliceProp true n3_R n3_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n3_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s1 : SliceProp true n3_R n3_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n3_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_s2 : SliceProp true n3_R n3_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n3_B n2_B n2_L (by decide +kernel)
def n3_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n3_s0
  · exact n3_s1
  · exact n3_s2
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[]),(0,[(0,0,2)])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t :=
  mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000]
def n3_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n3_C16 := toC16 n3_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n3_PM n3_QM n3_C16 [] := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_h : List Nat := [1,0,2,3]
def n3_d3 := [[CP,GQ,II,LU],[BC,FX,GQ,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3 : LevelN true n3_T 3 n3_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_x3 := toC16 n3_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len3 : 2 = n3_d3.length := by decide +kernel
def n3_d4 := [[FX,GQ,II,LU],[FX,HI,II,KC,LU],[BC,FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4 : LevelN true n3_T 4 n3_d4 :=
  levelStep_fast (nl := 2) (nx := n3_x3) (hintWords 8 170 [0x5a020e3]) n3_cfg n3_l3 n3_len3 rfl (by decide +kernel)
def n3_x4 := toC16 n3_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len4 : 3 = n3_d4.length := by decide +kernel
def n3_d5 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l5 : LevelN true n3_T 5 n3_d5 :=
  levelStep_fast (nl := 3) (nx := n3_x4) (hintWords 8 170 [0x12486142422249249201]) n3_cfg n3_l4 n3_len4 rfl (by decide +kernel)
def n3_x5 := toC16 n3_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_len5 : 1 = n3_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 6 :=
  lowSearch n3_B n3_l5 (by decide +kernel)
def n4_T : Nat := 0x1e1e1e1e1e1e1e1e
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [2,4,8,16]
def n4_QM : List Nat := [1,32,64,0x80]
def n4_C16 := toC16 n4_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 [] := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_h : List Nat := []
def n4_d1 := [[JQ,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l1 : LevelN true n4_T 1 n4_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n4_cfg (LevelN_nil true n4_T 0) rfl rfl (by decide +kernel)
def n4_x1 := toC16 n4_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len1 : 1 = n4_d1.length := by decide +kernel
def n4_d2 := [[FX,JQ,KC],[JQ,KC],[CJ,II,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2 : LevelN true n4_T 2 n4_d2 :=
  levelStep_fast (nl := 1) (nx := n4_x1) (hintWords 2 512 [0]) n4_cfg n4_l1 n4_len1 rfl (by decide +kernel)
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 3 = n4_d2.length := by decide +kernel
def n4_d3 := [[FX,II,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3 : LevelN true n4_T 3 n4_d3 :=
  levelStep_fast (nl := 3) (nx := n4_x2) (hintWords 8 170 [0x5458]) n4_cfg n4_l2 n4_len2 rfl (by decide +kernel)
def n4_x3 := toC16 n4_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len3 : 1 = n4_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 :=
  lowSearch n4_B n4_l3 (by decide +kernel)
def n5_T : Nat := 0x2fc02fc02fc02fc
def n5_R : List Nat := [0,1,2,3]
def n5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_s0 : SliceProp true n5_R n5_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n5_B n4_B n4_L (by decide +kernel)
def n5_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by
  simp only [n5_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n5_s0
def n5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[],[2,3,4,5,6,7,9],[0,1,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t :=
  mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [4,8,16,32,64,0x80,0x200]
def n5_QM : List Nat := [1,2,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n5_C16 := toC16 n5_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n5_PM n5_QM n5_C16 [] := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_h : List Nat := [1,0,2,3]
def n5_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l4 : LevelN true n5_T 4 n5_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x380555]) n5_cfg (LevelN_nil true n5_T 3) rfl rfl (by decide +kernel)
def n5_x4 := toC16 n5_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_len4 : 1 = n5_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 5 :=
  lowSearch n5_B n5_l4 (by decide +kernel)
def n6_T : Nat := 0x1efe1efe1efe1efe
def n6_R : List Nat := [0,1,2,3]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_s0 : SliceProp true n6_R n6_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n6_B n0_B n0_L (by decide +kernel)
def n6_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n6_s0
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t :=
  mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def n6_QM : List Nat := [1,0x100,0x2000,0x4000,0x8000]
def n6_C16 := toC16 n6_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n6_PM n6_QM n6_C16 [] := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_h : List Nat := [0,1,2]
def n6_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l4 : LevelN true n6_T 4 n6_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x2400]) n6_cfg (LevelN_nil true n6_T 3) rfl rfl (by decide +kernel)
def n6_x4 := toC16 n6_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_len4 : 1 = n6_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 5 :=
  lowSearch n6_B n6_l4 (by decide +kernel)
def n7_T : Nat := 0x3e3e3e3e3e3e3e3e
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,4,8,16,32]
def n7_QM : List Nat := [1,64,0x80]
def n7_C16 := toC16 n7_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 7 5 3 8 0x1249 0x7fff n7_PM n7_QM n7_C16 [] := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_h : List Nat := []
def n7_d1 := [[II,KQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l1 : LevelN true n7_T 1 n7_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n7_cfg (LevelN_nil true n7_T 0) rfl rfl (by decide +kernel)
def n7_x1 := toC16 n7_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len1 : 1 = n7_d1.length := by decide +kernel
def n7_d2 := [[II,JQ,KC],[BE,II,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2 : LevelN true n7_T 2 n7_d2 :=
  levelStep_fast (nl := 1) (nx := n7_x1) (hintWords 2 512 [1]) n7_cfg n7_l1 n7_len1 rfl (by decide +kernel)
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 2 = n7_d2.length := by decide +kernel
def n7_d3 := [[FX,II,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3 : LevelN true n7_T 3 n7_d3 :=
  levelStep_fast (nl := 2) (nx := n7_x2) (hintWords 4 256 [0x6c]) n7_cfg n7_l2 n7_len2 rfl (by decide +kernel)
def n7_x3 := toC16 n7_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len3 : 1 = n7_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 :=
  lowSearch n7_B n7_l3 (by decide +kernel)
def n8_T : Nat := 0x2cf82cf82cf82cf8
def n8_R : List Nat := [0,1,2,3]
def n8_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s0 : SliceProp true n8_R n8_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n8_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s1 : SliceProp true n8_R n8_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n8_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s2 : SliceProp true n8_R n8_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n8_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_s3 : SliceProp true n8_R n8_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n8_B n2_B n2_L (by decide +kernel)
def n8_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xff00,4,[0,1,2],false)]
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n8_s0
  · exact n8_s1
  · exact n8_s2
  · exact n8_s3
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(0,[]),(2,[(2,0,1)]),(0,[(2,0,1)]),(2,[(2,0,2)]),(0,[(0,0,2)]),(1,[(0,0,2)]),(1,[(0,1,2)])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[3,4,5,6,7,10,11,13],[0,1,2,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t :=
  mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [8,16,32,64,0x80,0x400,0x800,0x2000]
def n8_QM : List Nat := [1,2,4,0x100,0x200,0x1000,0x4000,0x8000]
def n8_C16 := toC16 n8_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 10 10 255 8 8 256 0x101010101010101 0xffffffffffffffff n8_PM n8_QM n8_C16 [] := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_h : List Nat := [1,0,2,3,9,5,8,4,6,7]
def n8_d3 := [[BN,DF,FX,LU],[FX,II,JT,LG]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3 : LevelN true n8_T 3 n8_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_x3 := toC16 n8_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len3 : 2 = n8_d3.length := by decide +kernel
def n8_d4 := [[GQ,II,JJ,KC,LU],[CP,GQ,II,KC,LU],[BN,FX,GQ,KC,LU],[FX,GM,II,KC,LU],[ED,FX,II,KC,LU],[BJ,FX,II,KC,LU],[FX,II,KC,KR,LU],[BN,FX,HI,KC,LU],[HI,II,JL,KC,LU],[CN,HI,II,KC,LU],[FX,II,KC,LG,LU],[DF,FX,II,KC,LU],[FX,HI,II,JT,KC],[BR,FX,II,KC,LU],[BS,FX,II,JT,KC],[BS,GA,II,KC,LU],[BS,FM,II,KC,LU],[FX,HD,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l4 : LevelN true n8_T 4 n8_d4 :=
  levelStep_fast (nl := 2) (nx := n8_x3) (hintWords 16 128 [0x9309b19a21b06a52303050504]) n8_cfg n8_l3 n8_len3 rfl (by decide +kernel)
def n8_x4 := toC16 n8_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len4 : 18 = n8_d4.length := by decide +kernel
def n8_d5 := [[FX,GQ,II,KC,LU],[BN,FX,II,KC,LU],[FX,HI,II,KC,LU],[FX,II,JT,KC,LU],[BS,FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l5 : LevelN true n8_T 5 n8_d5 :=
  levelStep_fast (nl := 18) (nx := n8_x4) (hintWords 32 102 [0x42d842f18f4000323c084216042158370b52900c031582208621086afa34224202700e63048030c4210b0258084f0842c180030b0217084d0842c00d6302803,0x4216058]) n8_cfg n8_l4 n8_len4 rfl (by decide +kernel)
def n8_x5 := toC16 n8_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len5 : 5 = n8_d5.length := by decide +kernel
def n8_d6 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l6 : LevelN true n8_T 6 n8_d6 :=
  levelStep_fast (nl := 5) (nx := n8_x5) (hintWords 16 128 [0xe22d121c1b1a030303030103]) n8_cfg n8_l5 n8_len5 rfl (by decide +kernel)
def n8_x6 := toC16 n8_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_len6 : 1 = n8_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 7 :=
  lowSearch n8_B n8_l6 (by decide +kernel)
def n9_T : Nat := 0x3fe03fe03fe03fe
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_s0 : SliceProp true n9_R n9_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n9_B n7_B n7_L (by decide +kernel)
def n9_Z : List SliceD := [(0x3333,4,[0,2,3],false)]
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n9_s0
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t :=
  mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [2,4,8,16,32,64,0x80,0x100,0x200]
def n9_QM : List Nat := [1,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n9_PM n9_QM n9_C16 [] := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_h : List Nat := [0,1,2,3,4]
def n9_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4 : LevelN true n9_T 4 n9_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23440]) n9_cfg (LevelN_nil true n9_T 3) rfl rfl (by decide +kernel)
def n9_x4 := toC16 n9_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_len4 : 1 = n9_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 5 :=
  lowSearch n9_B n9_l4 (by decide +kernel)
def n10_T : Nat := 0x3a803a803a803a8
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n10_B n4_B n4_L (by decide +kernel)
def n10_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n10_s0
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [8,32,0x80,0x100,0x200]
def n10_QM : List Nat := [1,2,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n10_C16 := toC16 n10_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 4 4 2047 5 11 2048 0x100200400801 0x7fffffffffffff n10_PM n10_QM n10_C16 [] := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_h : List Nat := [0,1,2,3]
def n10_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4 : LevelN true n10_T 4 n10_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x3805]) n10_cfg (LevelN_nil true n10_T 3) rfl rfl (by decide +kernel)
def n10_x4 := toC16 n10_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len4 : 1 = n10_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 :=
  lowSearch n10_B n10_l4 (by decide +kernel)
def n11_T : Nat := 0xa8eca8eca8eca8ec
def n11_R : List Nat := [0,1,2,3]
def n11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := []
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by simp [n11_Z]
def n11_C : List (Nat × List (Nat × Nat × Nat)) := []
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t :=
  mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [4,8,32,64,0x80,0x800,0x2000,0x8000]
def n11_QM : List Nat := [1,2,16,0x100,0x200,0x400,0x1000,0x4000]
def n11_C16 := toC16 n11_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n11_PM n11_QM n11_C16 [] := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_h : List Nat := []
def n11_d3 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3 : LevelN true n11_T 3 n11_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_x3 := toC16 n11_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_len3 : 1 = n11_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 :=
  lowSearch n11_B n11_l3 (by decide +kernel)
def n12_T : Nat := 0xeac8eac8eac8eac8
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n12_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000]
def n12_C16 := toC16 n12_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n12_PM n12_QM n12_C16 [] := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_h : List Nat := []
def n12_d3 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3 : LevelN true n12_T 3 n12_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_x3 := toC16 n12_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_len3 : 1 = n12_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 4 :=
  lowSearch n12_B n12_l3 (by decide +kernel)
def n13_T : Nat := 0x1a1a1a1a1a1a1a1a
def n13_R : List Nat := [0,1,2]
def n13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := []
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by simp [n13_Z]
def n13_C : List (Nat × List (Nat × Nat × Nat)) := []
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t :=
  mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [2,8,16]
def n13_QM : List Nat := [1,4,32,64,0x80]
def n13_C16 := toC16 n13_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 0 0 31 3 5 32 0x421 0x7fff n13_PM n13_QM n13_C16 [] := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_h : List Nat := []
def n13_d1 := [[FX,GC],[JJ,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l1 : LevelN true n13_T 1 n13_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n13_cfg (LevelN_nil true n13_T 0) rfl rfl (by decide +kernel)
def n13_x1 := toC16 n13_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len1 : 2 = n13_d1.length := by decide +kernel
def n13_d2 := [[FX,JQ,KC],[EN,FX,KC],[FX,GQ,KC],[CS,FX,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l2 : LevelN true n13_T 2 n13_d2 :=
  levelStep_fast (nl := 2) (nx := n13_x1) (hintWords 2 512 [2]) n13_cfg n13_l1 n13_len1 rfl (by decide +kernel)
def n13_x2 := toC16 n13_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len2 : 4 = n13_d2.length := by decide +kernel
def n13_d3 := [[FX,II,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3 : LevelN true n13_T 3 n13_d3 :=
  levelStep_fast (nl := 4) (nx := n13_x2) (hintWords 4 256 [0xe4]) n13_cfg n13_l2 n13_len2 rfl (by decide +kernel)
def n13_x3 := toC16 n13_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_len3 : 1 = n13_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 4 :=
  lowSearch n13_B n13_l3 (by decide +kernel)
def n14_T : Nat := 0x6a6a6a6a6a6a6a6a
def n14_R : List Nat := [0,1,2]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := []
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by simp [n14_Z]
def n14_C : List (Nat × List (Nat × Nat × Nat)) := []
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t :=
  mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,32,64]
def n14_QM : List Nat := [1,4,16,0x80]
def n14_C16 := toC16 n14_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 0 0 15 4 4 16 0x1111 0xffff n14_PM n14_QM n14_C16 [] := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_h : List Nat := []
def n14_d1 := [[FX,GQ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l1 : LevelN true n14_T 1 n14_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n14_cfg (LevelN_nil true n14_T 0) rfl rfl (by decide +kernel)
def n14_x1 := toC16 n14_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len1 : 1 = n14_d1.length := by decide +kernel
def n14_d2 := [[FX,GQ,II],[FX,GQ],[BN,FX,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l2 : LevelN true n14_T 2 n14_d2 :=
  levelStep_fast (nl := 1) (nx := n14_x1) (hintWords 2 512 [0]) n14_cfg n14_l1 n14_len1 rfl (by decide +kernel)
def n14_x2 := toC16 n14_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len2 : 3 = n14_d2.length := by decide +kernel
def n14_d3 := [[FX,II,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l3 : LevelN true n14_T 3 n14_d3 :=
  levelStep_fast (nl := 3) (nx := n14_x2) (hintWords 8 170 [0x5458]) n14_cfg n14_l2 n14_len2 rfl (by decide +kernel)
def n14_x3 := toC16 n14_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_len3 : 1 = n14_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 4 :=
  lowSearch n14_B n14_l3 (by decide +kernel)
def n15_T : Nat := 0x7a807a807a807a8
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s0 : SliceProp true n15_R n15_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n15_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s1 : SliceProp true n15_R n15_T (0x3333,4,[0,3,2],false) :=
  mkSlice (w := 0) n15_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s2 : SliceProp true n15_R n15_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n15_B n13_B n13_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_s3 : SliceProp true n15_R n15_T (0xf0f,4,[3,0,1],false) :=
  mkSlice (w := 0) n15_B n14_B n14_L (by decide +kernel)
def n15_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false)]
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n15_s0
  · exact n15_s1
  · exact n15_s2
  · exact n15_s3
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t :=
  mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [8,32,0x80,0x100,0x200,0x400]
def n15_QM : List Nat := [1,2,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n15_PM n15_QM n15_C16 [] := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_h : List Nat := [0,1,3,2]
def n15_d5 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l5 : LevelN true n15_T 5 n15_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xff002005555004]) n15_cfg (LevelN_nil true n15_T 4) rfl rfl (by decide +kernel)
def n15_x5 := toC16 n15_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_len5 : 1 = n15_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 6 :=
  lowSearch n15_B n15_l5 (by decide +kernel)
def n16_T : Nat := 0xefa0efa0efa0efa
def n16_R : List Nat := [0,1,2,3]
def n16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s0 : SliceProp true n16_R n16_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n16_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_s1 : SliceProp true n16_R n16_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n16_B n7_B n7_L (by decide +kernel)
def n16_Z : List SliceD := [(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n16_s0
  · exact n16_s1
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(1,[(1,0,1)]),(1,[(2,0,1)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t :=
  mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [2,8,16,32,64,0x80,0x200,0x400,0x800]
def n16_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n16_C16 := toC16 n16_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 4 4 127 9 7 128 0x102040810204081 0x7fffffffffffffff n16_PM n16_QM n16_C16 [] := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_h : List Nat := [0,1,2,3]
def n16_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4 : LevelN true n16_T 4 n16_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x14e4]) n16_cfg (LevelN_nil true n16_T 3) rfl rfl (by decide +kernel)
def n16_x4 := toC16 n16_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_len4 : 1 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 5 :=
  lowSearch n16_B n16_l4 (by decide +kernel)
def n17_T : Nat := 0x3ee03ee03ee03ee
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s0 : SliceProp true n17_R n17_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n17_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_s1 : SliceProp true n17_R n17_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n17_B n7_B n7_L (by decide +kernel)
def n17_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by
  simp only [n17_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n17_s0
  · exact n17_s1
def n17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(1,[])]
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,32,64,0x80,0x100,0x200]
def n17_QM : List Nat := [1,16,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n17_C16 := toC16 n17_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 4 4 255 8 8 256 0x101010101010101 0xffffffffffffffff n17_PM n17_QM n17_C16 [] := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_h : List Nat := [0,3,1,2]
def n17_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l4 : LevelN true n17_T 4 n17_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xf090]) n17_cfg (LevelN_nil true n17_T 3) rfl rfl (by decide +kernel)
def n17_x4 := toC16 n17_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len4 : 1 = n17_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 5 :=
  lowSearch n17_B n17_l4 (by decide +kernel)
def n18_T : Nat := 0x3eee3eee3eee3eee
def n18_R : List Nat := [0,1,2,3]
def n18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_s0 : SliceProp true n18_R n18_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n18_B n7_B n7_L (by decide +kernel)
def n18_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n18_s0
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t :=
  mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def n18_QM : List Nat := [1,16,0x100,0x4000,0x8000]
def n18_C16 := toC16 n18_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n18_PM n18_QM n18_C16 [] := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_h : List Nat := [0,1,2]
def n18_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4 : LevelN true n18_T 4 n18_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_x4 := toC16 n18_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_len4 : 1 = n18_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 5 :=
  lowSearch n18_B n18_l4 (by decide +kernel)
def n19_T : Nat := 0x3feeea003feeea
def n19_R : List Nat := [0,1,2,3,4]
def n19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s0 : SliceProp true n19_R n19_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n19_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s1 : SliceProp true n19_R n19_T (0x3030303,3,[0,4,3],false) :=
  mkSlice (w := 0) n19_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s2 : SliceProp true n19_R n19_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n19_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s3 : SliceProp true n19_R n19_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n19_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_s4 : SliceProp true n19_R n19_T (0xff00ff,5,[0,4,1,2],false) :=
  mkSlice (w := 0) n19_B n18_B n18_L (by decide +kernel)
def n19_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0x3030303,3,[0,4,3],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[0,4,1,2],false)]
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n19_s0
  · exact n19_s1
  · exact n19_s2
  · exact n19_s3
  · exact n19_s4
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(3,[]),(4,[]),(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[],[1,3,5,6,7,9,10,11,13,14,15,16,17,18,19,20,21],[0,2,4,8,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t :=
  mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n19_QM : List Nat := [1,4,16,0x100,0x1000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n19_C16 := toC16 n19_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 5 5 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n19_PM n19_QM n19_C16 [] := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_h : List Nat := [0,3,1,2,4]
def n19_d6 := [[FX,II,KC,LU,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l6 : LevelN true n19_T 6 n19_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x1b6d04130902082080402249246db090048]) n19_cfg (LevelN_nil true n19_T 5) rfl rfl (by decide +kernel)
def n19_x6 := toC16 n19_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_len6 : 1 = n19_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 7 :=
  lowSearch n19_B n19_l6 (by decide +kernel)
def n20_T : Nat := 0xac00ac00ac00ac0
def n20_R : List Nat := [0,1,2,3]
def n20_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_s0 : SliceProp true n20_R n20_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n20_B n2_B n2_L (by decide +kernel)
def n20_Z : List SliceD := [(0xaaaa,4,[1,3,2],false)]
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n20_s0
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t :=
  mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [64,0x80,0x200,0x800]
def n20_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n20_C16 := toC16 n20_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 5 5 4095 4 12 4096 0x1001001001 0xffffffffffff n20_PM n20_QM n20_C16 [] := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_h : List Nat := [0,1,2,3,4]
def n20_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l4 : LevelN true n20_T 4 n20_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x8d1000]) n20_cfg (LevelN_nil true n20_T 3) rfl rfl (by decide +kernel)
def n20_x4 := toC16 n20_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_len4 : 1 = n20_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 5 :=
  lowSearch n20_B n20_l4 (by decide +kernel)
def n21_T : Nat := 0x2cc02cc02cc02cc
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_s0 : SliceProp true n21_R n21_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n21_B n13_B n13_L (by decide +kernel)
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
def n21_d4 := [[FX,II,KC,LU]]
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
def n22_T : Nat := 0x2ac02ac02ac02ac0
def n22_R : List Nat := [0,1,2,3]
def n22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_s0 : SliceProp true n22_R n22_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n22_B n2_B n2_L (by decide +kernel)
def n22_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n22_s0
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [64,0x80,0x200,0x800,0x2000]
def n22_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def n22_C16 := toC16 n22_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 3 3 2047 5 11 2048 0x100200400801 0x7fffffffffffff n22_PM n22_QM n22_C16 [] := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_h : List Nat := [0,1,2]
def n22_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4 : LevelN true n22_T 4 n22_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [9]) n22_cfg (LevelN_nil true n22_T 3) rfl rfl (by decide +kernel)
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)
def n23_T : Nat := 0x6aea6aea6aea6aea
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n23_B n0_B n0_L (by decide +kernel)
def n23_Z : List SliceD := [(0xcccc,4,[0,2,3],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n23_s0
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000,0x4000]
def n23_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x8000]
def n23_C16 := toC16 n23_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n23_PM n23_QM n23_C16 [] := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_h : List Nat := [0,1,2,3,4]
def n23_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4 : LevelN true n23_T 4 n23_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 5 :=
  lowSearch n23_B n23_l4 (by decide +kernel)
def n24_T : Nat := 0x7f807f807f807f8
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_s0 : SliceProp true n24_R n24_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n24_B n4_B n4_L (by decide +kernel)
def n24_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n24_s0
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t :=
  mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400]
def n24_QM : List Nat := [1,2,4,0x800,0x1000,0x2000,0x4000,0x8000]
def n24_C16 := toC16 n24_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n24_PM n24_QM n24_C16 [] := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_h : List Nat := [0,1,2]
def n24_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4 : LevelN true n24_T 4 n24_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x24000]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_x4 := toC16 n24_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_len4 : 1 = n24_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 :=
  lowSearch n24_B n24_l4 (by decide +kernel)
def n25_T : Nat := 0x7f8fff807f8fff8
def n25_R : List Nat := [0,1,2,3,4]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,11,27)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_s0 : SliceProp true n25_R n25_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n25_B n6_B n6_L (by decide +kernel)
def n25_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false)]
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n25_s0
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,2,3)]),(0,[(2,2,3)])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[],[3,4,5,6,7,8,9,10,11,12,13,14,15,19,20,21,22,23,24,25,26],[0,1,2,16,17,18,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t :=
  mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def n25_QM : List Nat := [1,2,4,0x10000,0x20000,0x40000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n25_C16 := toC16 n25_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 5 5 2047 21 11 2048 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n25_PM n25_QM n25_C16 [] := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_h : List Nat := [0,1,2,3,4]
def n25_d5 := [[FX,II,KC,LU,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l5 : LevelN true n25_T 5 n25_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x11a200000]) n25_cfg (LevelN_nil true n25_T 4) rfl rfl (by decide +kernel)
def n25_x5 := toC16 n25_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_len5 : 1 = n25_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 6 :=
  lowSearch n25_B n25_l5 (by decide +kernel)
def n26_T : Nat := 0xaee0aee0aee0aee
def n26_R : List Nat := [0,1,2,3]
def n26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := []
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by simp [n26_Z]
def n26_C : List (Nat × List (Nat × Nat × Nat)) := []
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t :=
  mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800]
def n26_QM : List Nat := [1,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n26_C16 := toC16 n26_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n26_PM n26_QM n26_C16 [] := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_h : List Nat := []
def n26_d3 := [[FX,II,KC,LU]]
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
def n27_T : Nat := 0x2ccc2ccc2ccc2ccc
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_s0 : SliceProp true n27_R n27_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n27_B n2_B n2_L (by decide +kernel)
def n27_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by
  simp only [n27_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n27_s0
def n27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(0,0,2)]),(0,[(3,0,2)])]
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[],[2,3,6,7,10,11,13],[0,1,4,5,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t :=
  mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [4,8,64,0x80,0x400,0x800,0x2000]
def n27_QM : List Nat := [1,2,16,32,0x100,0x200,0x1000,0x4000,0x8000]
def n27_C16 := toC16 n27_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n27_PM n27_QM n27_C16 [] := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_h : List Nat := [0,1,2,3,4]
def n27_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l4 : LevelN true n27_T 4 n27_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23011]) n27_cfg (LevelN_nil true n27_T 3) rfl rfl (by decide +kernel)
def n27_x4 := toC16 n27_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_len4 : 1 = n27_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 5 :=
  lowSearch n27_B n27_l4 (by decide +kernel)
def n28_T : Nat := 0x3faa80003faa80
def n28_R : List Nat := [0,1,2,3,4]
def n28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n28_B n10_B n10_L (by decide +kernel)
def n28_Z : List SliceD := [(0xcccccccc,5,[0,2,3,4],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(1,1,2)]),(0,[(2,1,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[7,9,11,13,15,16,17,18,19,20,21],[0,1,2,3,4,5,6,8,10,12,14,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [0x80,0x200,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n28_QM : List Nat := [1,2,4,8,16,32,64,0x100,0x400,0x1000,0x4000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n28_C16 := toC16 n28_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 5 5 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n28_PM n28_QM n28_C16 [] := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_h : List Nat := [0,1,2,3,4]
def n28_d5 := [[FX,II,KC,LU,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5 : LevelN true n28_T 5 n28_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x118000011]) n28_cfg (LevelN_nil true n28_T 4) rfl rfl (by decide +kernel)
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 1 = n28_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 :=
  lowSearch n28_B n28_l5 (by decide +kernel)
def n29_T : Nat := 0x2828282828282828
def n29_R : List Nat := [0,1,2]
def n29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := []
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by simp [n29_Z]
def n29_C : List (Nat × List (Nat × Nat × Nat)) := []
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t :=
  mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [8,32]
def n29_QM : List Nat := [1,2,4,16,64,0x80]
def n29_C16 := toC16 n29_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 0 0 63 2 6 64 65 0xfff n29_PM n29_QM n29_C16 [] := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_h : List Nat := []
def n29_d1 := [[FG,FL],[BE,CJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l1 : LevelN true n29_T 1 n29_d1 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n29_cfg (LevelN_nil true n29_T 0) rfl rfl (by decide +kernel)
def n29_x1 := toC16 n29_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len1 : 2 = n29_d1.length := by decide +kernel
def n29_d2 := [[FG,FX,KC],[BE,FX,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l2 : LevelN true n29_T 2 n29_d2 :=
  levelStep_fast (nl := 2) (nx := n29_x1) (hintWords 2 512 [2]) n29_cfg n29_l1 n29_len1 rfl (by decide +kernel)
def n29_x2 := toC16 n29_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len2 : 2 = n29_d2.length := by decide +kernel
def n29_d3 := [[FX,II,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3 : LevelN true n29_T 3 n29_d3 :=
  levelStep_fast (nl := 2) (nx := n29_x2) (hintWords 4 256 [0x6c]) n29_cfg n29_l2 n29_len2 rfl (by decide +kernel)
def n29_x3 := toC16 n29_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_len3 : 1 = n29_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 :=
  lowSearch n29_B n29_l3 (by decide +kernel)
def n30_T : Nat := 0x8f808f808f808f8
def n30_R : List Nat := [0,1,2,3]
def n30_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_s0 : SliceProp true n30_R n30_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n30_B n1_B n1_L (by decide +kernel)
def n30_Z : List SliceD := [(0xaaaa,3,[1,2,3],false)]
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n30_s0
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t :=
  mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [8,16,32,64,0x80,0x800]
def n30_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n30_C16 := toC16 n30_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n30_PM n30_QM n30_C16 [] := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_h : List Nat := [0]
def n30_d3 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l3 : LevelN true n30_T 3 n30_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n30_cfg (LevelN_nil true n30_T 2) rfl rfl (by decide +kernel)
def n30_x3 := toC16 n30_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_len3 : 1 = n30_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 4 :=
  lowSearch n30_B n30_l3 (by decide +kernel)
def n31_T : Nat := 0x1aaa1aaa1aaa1aaa
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_s0 : SliceProp true n31_R n31_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n31_B n13_B n13_L (by decide +kernel)
def n31_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n31_s0
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[],[1,3,5,7,9,11,12],[0,2,4,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t :=
  mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,8,32,0x80,0x200,0x800,0x1000]
def n31_QM : List Nat := [1,4,16,64,0x100,0x400,0x2000,0x4000,0x8000]
def n31_C16 := toC16 n31_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n31_PM n31_QM n31_C16 [] := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_h : List Nat := [0,1,2,3,4]
def n31_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4 : LevelN true n31_T 4 n31_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x23011]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_x4 := toC16 n31_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_len4 : 1 = n31_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 :=
  lowSearch n31_B n31_l4 (by decide +kernel)
def n32_T : Nat := 0x6ac86ac86ac86ac8
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s0 : SliceProp true n32_R n32_T (0xaaaa,4,[1,3,2],false) :=
  mkSlice (w := 1) n32_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s1 : SliceProp true n32_R n32_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n32_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s2 : SliceProp true n32_R n32_T (0xf0f0,4,[1,0,3],false) :=
  mkSlice (w := 4) n32_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_s3 : SliceProp true n32_R n32_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n32_B n14_B n14_L (by decide +kernel)
def n32_Z : List SliceD := [(0xaaaa,4,[1,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[1,0,3],false),(0xff00,4,[0,1,2],false)]
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by
  simp only [n32_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n32_s0
  · exact n32_s1
  · exact n32_s2
  · exact n32_s3
def n32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(1,[]),(2,[]),(3,[]),(2,[(0,1,2)]),(1,[(0,0,2)]),(3,[(0,1,2)]),(2,[(2,1,2)]),(0,[(0,1,2)]),(1,[(2,0,2)]),(3,[(2,1,2)]),(1,[(0,1,2)])]
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[],[0,2]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t :=
  mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [8,64,0x80,0x200,0x800,0x2000,0x4000]
def n32_QM : List Nat := [1,2,4,16,32,0x100,0x400,0x1000,0x8000]
def n32_C16 := toC16 n32_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 14 14 511 7 9 512 0x40201008040201 0x7fffffffffffffff n32_PM n32_QM n32_C16 [] := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_h : List Nat := [0,5,4,3,6,7,1,9,8,10,11,2,12,13]
def n32_d3 := [[FG,FQ,GQ,KC],[CP,FG,GQ,LU],[FG,FQ,GQ],[FX,GD,II,KC],[CN,FQ,II,KC],[CP,FQ,II,KC],[BI,FQ,II,KC],[CP,FQ,GQ,II],[BQ,FX,II]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3 : LevelN true n32_T 3 n32_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x66618760]) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_x3 := toC16 n32_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len3 : 9 = n32_d3.length := by decide +kernel
def n32_d4 := [[FD,FX,II,KC,LU],[FB,FX,II,KC,LU],[FG,FQ,II,KC,LU],[FG,FQ,II,KC],[CN,FX,II,KC,LU],[FK,FX,II,KC,LU],[DF,FX,II,KC,LU],[FL,FX,GQ,II,LU],[CP,FX,II,KC,LU],[ED,FX,II,KC,LU],[FQ,FX,GQ,II,KC],[BB,FX,GQ,II,KC],[FQ,FX,II,JT,KC],[FD,FX,GQ,II,LU],[CP,FX,GQ,II,LU],[FK,FQ,FX,II,KC],[ED,FX,GQ,II,LU],[FQ,FX,GQ,II],[BB,FX,GQ,II],[BB,BN,FX,II],[BI,FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l4 : LevelN true n32_T 4 n32_d4 :=
  levelStep_fast (nl := 9) (nx := n32_x3) (hintWords 32 102 [0xa0141489894d92c124215a1080a046086070d43e3850820d54abc240ed5400126305d300c93083609034439e0e3e0e6300053dca3]) n32_cfg n32_l3 n32_len3 rfl (by decide +kernel)
def n32_x4 := toC16 n32_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len4 : 21 = n32_d4.length := by decide +kernel
def n32_d5 := [[FG,FX,II,KC,LU],[FL,FX,II,KC,LU],[FQ,FX,II,KC,LU],[FQ,FX,II,KC],[BB,FX,II,KC],[FX,II,JT,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l5 : LevelN true n32_T 5 n32_d5 :=
  levelStep_fast (nl := 21) (nx := n32_x4) (hintWords 64 85 [0x311c7c0014018519a1c51eabad005140000180010000b04113ac30e3005115000004000a451530009c30ce0040c39a50c00114000030009051633c410e000003,0x414410410414d344bc3dc3a0568a2808804cb8492e06400000000000051491491452cb1401401f51877d8006000000000000440cc619d]) n32_cfg n32_l4 n32_len4 rfl (by decide +kernel)
def n32_x5 := toC16 n32_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len5 : 6 = n32_d5.length := by decide +kernel
def n32_d6 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l6 : LevelN true n32_T 6 n32_d6 :=
  levelStep_fast (nl := 6) (nx := n32_x5) (hintWords 32 102 [0x21493194751e083bd812282300100f00c0e]) n32_cfg n32_l5 n32_len5 rfl (by decide +kernel)
def n32_x6 := toC16 n32_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_len6 : 1 = n32_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 7 :=
  lowSearch n32_B n32_l6 (by decide +kernel)
def n33_T : Nat := 0x7aa07aa07aa07aa
def n33_R : List Nat := [0,1,2,3]
def n33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s0 : SliceProp true n33_R n33_T (0x3333,3,[0,3,2],false) :=
  mkSlice (w := 0) n33_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_s1 : SliceProp true n33_R n33_T (0xf0f,4,[0,3,1],false) :=
  mkSlice (w := 0) n33_B n0_B n0_L (by decide +kernel)
def n33_Z : List SliceD := [(0x3333,3,[0,3,2],false),(0xf0f,4,[0,3,1],false)]
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n33_s0
  · exact n33_s1
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(2,0,2)]),(1,[]),(1,[(2,1,2)])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t :=
  mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [2,8,32,0x80,0x100,0x200,0x400]
def n33_QM : List Nat := [1,4,16,64,0x800,0x1000,0x2000,0x4000,0x8000]
def n33_C16 := toC16 n33_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n33_PM n33_QM n33_C16 [] := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_h : List Nat := [0,2,1,3]
def n33_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l4 : LevelN true n33_T 4 n33_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xac24]) n33_cfg (LevelN_nil true n33_T 3) rfl rfl (by decide +kernel)
def n33_x4 := toC16 n33_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_len4 : 1 = n33_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 5 :=
  lowSearch n33_B n33_l4 (by decide +kernel)
def n34_T : Nat := 0x7a8aaa807a8aaa8
def n34_R : List Nat := [0,1,2,3,4]
def n34_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s0 : SliceProp true n34_R n34_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n34_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s1 : SliceProp true n34_R n34_T (0x33333333,6,[0,3,4,2],false) :=
  mkSlice (w := 0) n34_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s2 : SliceProp true n34_R n34_T (0xcccccccc,5,[0,2,3,4],false) :=
  mkSlice (w := 2) n34_B n31_B n31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s3 : SliceProp true n34_R n34_T (0xf0f0f0f,7,[0,3,4,1],false) :=
  mkSlice (w := 0) n34_B n32_B n32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s4 : SliceProp true n34_R n34_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n34_B n33_B n33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_s5 : SliceProp true n34_R n34_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n34_B n15_B n15_L (by decide +kernel)
def n34_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,6,[0,3,4,2],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,7,[0,3,4,1],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact n34_s0
  · exact n34_s1
  · exact n34_s2
  · exact n34_s3
  · exact n34_s4
  · exact n34_s5
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(4,[]),(5,[]),(1,[]),(3,[(2,0,3)]),(3,[]),(3,[(0,0,1)]),(3,[(0,1,2)])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[],[3,5,7,9,11,13,15,19,21,23,24,25,26],[0,1,2,4,6,8,10,12,14,16,17,18,20,22,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t :=
  mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [8,32,0x80,0x200,0x800,0x2000,0x8000,0x80000,0x200000,0x800000,0x1000000,0x2000000,0x4000000]
def n34_QM : List Nat := [1,2,4,16,64,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n34_C16 := toC16 n34_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 9 9 524287 13 19 524288 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n34_PM n34_QM n34_C16 [] := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_h : List Nat := [3,0,1,4,2,6,5,7,8]
def n34_d7 := [[FX,II,KC,LU,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l7 : LevelN true n34_T 7 n34_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0x2332833333622613131214144614030302070606051044]) n34_cfg (LevelN_nil true n34_T 6) rfl rfl (by decide +kernel)
def n34_x7 := toC16 n34_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_len7 : 1 = n34_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 8 :=
  lowSearch n34_B n34_l7 (by decide +kernel)
def n35_T : Nat := 0x2fe02fe02fe02fe
def n35_R : List Nat := [0,1,2,3]
def n35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_s0 : SliceProp true n35_R n35_T (0x3333,3,[0,2,3],false) :=
  mkSlice (w := 0) n35_B n1_B n1_L (by decide +kernel)
def n35_Z : List SliceD := [(0x3333,3,[0,2,3],false)]
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n35_s0
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t :=
  mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [2,4,8,16,32,64,0x80,0x200]
def n35_QM : List Nat := [1,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n35_C16 := toC16 n35_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n35_PM n35_QM n35_C16 [] := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_h : List Nat := [0]
def n35_d3 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3 : LevelN true n35_T 3 n35_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_x3 := toC16 n35_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 4 :=
  lowSearch n35_B n35_l3 (by decide +kernel)
def n36_T : Nat := 0x2ee02ee02ee02ee
def n36_R : List Nat := [0,1,2,3]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := []
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by simp [n36_Z]
def n36_C : List (Nat × List (Nat × Nat × Nat)) := []
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t :=
  mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,4,8,32,64,0x80,0x200]
def n36_QM : List Nat := [1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n36_C16 := toC16 n36_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n36_PM n36_QM n36_C16 [] := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_h : List Nat := []
def n36_d3 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l3 : LevelN true n36_T 3 n36_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n36_cfg (LevelN_nil true n36_T 2) rfl rfl (by decide +kernel)
def n36_x3 := toC16 n36_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_len3 : 1 = n36_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 4 :=
  lowSearch n36_B n36_l3 (by decide +kernel)
def n37_T : Nat := 0x2aea2aea2aea2aea
def n37_R : List Nat := [0,1,2,3]
def n37_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_s0 : SliceProp true n37_R n37_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n37_B n1_B n1_L (by decide +kernel)
def n37_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n37_s0
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t :=
  mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x2000]
def n37_QM : List Nat := [1,4,16,0x100,0x400,0x1000,0x4000,0x8000]
def n37_C16 := toC16 n37_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 1 1 255 8 8 256 0x101010101010101 0xffffffffffffffff n37_PM n37_QM n37_C16 [] := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_h : List Nat := [0]
def n37_d3 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l3 : LevelN true n37_T 3 n37_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n37_cfg (LevelN_nil true n37_T 2) rfl rfl (by decide +kernel)
def n37_x3 := toC16 n37_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_len3 : 1 = n37_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 4 :=
  lowSearch n37_B n37_l3 (by decide +kernel)
def n38_T : Nat := 0x2aeeea002aeeea
def n38_R : List Nat := [0,1,2,3,4]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,6,22)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n38_B n35_B n35_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s1 : SliceProp true n38_R n38_T (0xf0f0f0f0,4,[0,1,3,4],false) :=
  mkSlice (w := 4) n38_B n36_B n36_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s2 : SliceProp true n38_R n38_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n38_B n37_B n37_L (by decide +kernel)
def n38_Z : List SliceD := [(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n38_s0
  · exact n38_s1
  · exact n38_s2
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[1,3,5,6,7,9,10,11,13,14,15,17,19,21],[0,2,4,8,12,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000]
def n38_QM : List Nat := [1,4,16,0x100,0x1000,0x10000,0x40000,0x100000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n38_C16 := toC16 n38_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 3 3 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n38_PM n38_QM n38_C16 [] := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_h : List Nat := [0,1,2]
def n38_d5 := [[FX,II,KC,LU,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5 : LevelN true n38_T 5 n38_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x90]) n38_cfg (LevelN_nil true n38_T 4) rfl rfl (by decide +kernel)
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 1 = n38_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 :=
  lowSearch n38_B n38_l5 (by decide +kernel)
def n39_T : Nat := 0x8fa08fa08fa08fa
def n39_R : List Nat := [0,1,2,3]
def n39_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := []
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by simp [n39_Z]
def n39_C : List (Nat × List (Nat × Nat × Nat)) := []
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t :=
  mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [2,8,16,32,64,0x80,0x800]
def n39_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n39_C16 := toC16 n39_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 0 0 511 7 9 512 0x40201008040201 0x7fffffffffffffff n39_PM n39_QM n39_C16 [] := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_h : List Nat := []
def n39_d3 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3 : LevelN true n39_T 3 n39_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_x3 := toC16 n39_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 4 :=
  lowSearch n39_B n39_l3 (by decide +kernel)
def n40_T : Nat := 0x3feec0003feec0
def n40_R : List Nat := [0,1,2,3,4]
def n40_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_B : baseOK n40_T n40_R n40_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s0 : SliceProp true n40_R n40_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n40_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s1 : SliceProp true n40_R n40_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n40_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_s2 : SliceProp true n40_R n40_T (0xffff,4,[1,3,0,2],false) :=
  mkSlice (w := 0) n40_B n12_B n12_L (by decide +kernel)
def n40_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xffff,4,[1,3,0,2],false)]
theorem n40_Z_ok : ∀ s ∈ n40_Z, SliceProp true n40_R n40_T s := by
  simp only [n40_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n40_s0
  · exact n40_s1
  · exact n40_s2
def n40_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(1,2,3)]),(0,[(2,2,3)])]
def n40_t : Tabs := (n40_C.map (mkCut true n40_Z),[],[],[6,7,9,10,11,13,14,15,16,17,18,19,20,21],[0,1,2,3,4,5,8,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_tp : TabsP true n40_R n40_T n40_t :=
  mkTabsP (cutsGood n40_Z_ok (by decide +kernel)) (by decide +kernel)
def n40_PM : List Nat := [64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000]
def n40_QM : List Nat := [1,2,4,8,16,32,0x100,0x1000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n40_C16 := toC16 n40_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_cfg : DagCfg true n40_R n40_T n40_E n40_t 21 21 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n40_PM n40_QM n40_C16 [] := mkDagCfg n40_B n40_tp (by decide +kernel)
def n40_h : List Nat := [0,1,2,3,5,14,15,4,6,7,8,9,10,11,12,13,16,17,18,19,20]
def n40_d6 := [[FX,II,KC,LU,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_l6 : LevelN true n40_T 6 n40_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 32 102 [0x34984328860f7b9cd0b16152507314a418c220000100000100000000200000]) n40_cfg (LevelN_nil true n40_T 5) rfl rfl (by decide +kernel)
def n40_x6 := toC16 n40_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_len6 : 1 = n40_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40_L : LowN true n40_R n40_T 7 :=
  lowSearch n40_B n40_l6 (by decide +kernel)
def n41_T : Nat := 0x8ea08ea08ea08ea
def n41_R : List Nat := [0,1,2,3]
def n41_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_B : baseOK n41_T n41_R n41_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_s0 : SliceProp true n41_R n41_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n41_B n1_B n1_L (by decide +kernel)
def n41_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n41_Z_ok : ∀ s ∈ n41_Z, SliceProp true n41_R n41_T s := by
  simp only [n41_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n41_s0
def n41_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n41_t : Tabs := (n41_C.map (mkCut true n41_Z),[],[],[1,3,5,6,7,11],[0,2,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_tp : TabsP true n41_R n41_T n41_t :=
  mkTabsP (cutsGood n41_Z_ok (by decide +kernel)) (by decide +kernel)
def n41_PM : List Nat := [2,8,32,64,0x80,0x800]
def n41_QM : List Nat := [1,4,16,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n41_C16 := toC16 n41_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_cfg : DagCfg true n41_R n41_T n41_E n41_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n41_PM n41_QM n41_C16 [] := mkDagCfg n41_B n41_tp (by decide +kernel)
def n41_h : List Nat := [0]
def n41_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_l4 : LevelN true n41_T 4 n41_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n41_cfg (LevelN_nil true n41_T 3) rfl rfl (by decide +kernel)
def n41_x4 := toC16 n41_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_len4 : 1 = n41_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41_L : LowN true n41_R n41_T 5 :=
  lowSearch n41_B n41_l4 (by decide +kernel)
def n42_T : Nat := 0x80eea00080eea0
def n42_R : List Nat := [0,1,2,3,4]
def n42_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,1,9),(4,5,21)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xaaaaaaaa,4,[2,1,3,4],false) :=
  mkSlice (w := 1) n42_B n39_B n39_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s1 : SliceProp true n42_R n42_T (0xcccccccc,4,[0,2,3,4],false) :=
  mkSlice (w := 2) n42_B n30_B n30_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s2 : SliceProp true n42_R n42_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n42_B n41_B n41_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s3 : SliceProp true n42_R n42_T (0xffff,4,[0,3,1,2],false) :=
  mkSlice (w := 0) n42_B n12_B n12_L (by decide +kernel)
def n42_Z : List SliceD := [(0xaaaaaaaa,4,[2,1,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff,4,[0,3,1,2],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n42_s0
  · exact n42_s1
  · exact n42_s2
  · exact n42_s3
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(1,[(0,0,1)]),(3,[]),(2,[(0,1,2)]),(2,[(2,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[[]],[5,7,9,10,11,13,14,15,23],[0,1,2,3,4,6,8,12,16,17,18,19,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [32,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x800000]
def n42_QM : List Nat := [1,2,4,8,16,64,0x100,0x1000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n42_C16 := toC16 n42_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 7 7 8388607 9 23 8388608 0x10000020000040000080000100000200000400000800001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffff n42_PM n42_QM n42_C16 [] := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_h : List Nat := [1,2,0,4,3,5,6]
def n42_d4 := [[FX,II,LU,LV,MJ],[BA,FX,II,LU,MJ],[FL,FQ,II,LU,MJ],[AA,FL,II,LU,MJ],[EQ,FX,KC,LU,MJ],[EW,FX,II,LU,MJ],[FX,HS,KC,LU,MJ],[CN,II,KC,LU,MJ],[DF,FX,II,LU,MJ],[FX,II,KC,LU,MO],[FR,FX,II,LU,MJ],[BD,FX,II,MJ,NX],[AS,BD,FX,II,MJ],[FX,HW,KC,LU,MJ],[FX,II,JW,LU,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l4 : LevelN true n42_T 4 n42_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xf5]) n42_cfg (LevelN_nil true n42_T 3) rfl rfl (by decide +kernel)
def n42_x4 := toC16 n42_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len4 : 15 = n42_d4.length := by decide +kernel
def n42_d5 := [[FG,FX,II,KC,LU,MJ],[FL,FX,II,LU,MJ],[FQ,FX,II,KC,LU,MJ],[BB,FX,II,KC,LU,MJ],[AA,FX,II,KC,LU,MJ],[FX,HI,II,KC,LU,MJ],[BC,FX,II,KC,LU,MJ],[AJ,FX,II,KC,LU,MJ],[BD,FX,II,LU,MJ],[FX,II,KC,LU,MJ,NX],[AS,FX,II,KC,LU,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5 : LevelN true n42_T 5 n42_d5 :=
  levelStep_fast (nl := 15) (nx := n42_x4) (hintWords 32 102 [0x9d432152720862831205785c05344142581589400246341c01]) n42_cfg n42_l4 n42_len4 rfl (by decide +kernel)
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 11 = n42_d5.length := by decide +kernel
def n42_d6 := [[FX,II,KC,LU,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l6 : LevelN true n42_T 6 n42_d6 :=
  levelStep_fast (nl := 11) (nx := n42_x5) (hintWords 32 102 [0x24604204240bc210844e1104d130411048b0100a024010810100847]) n42_cfg n42_l5 n42_len5 rfl (by decide +kernel)
def n42_x6 := toC16 n42_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len6 : 1 = n42_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 7 :=
  lowSearch n42_B n42_l6 (by decide +kernel)
def n43_T : Nat := 0x1aee1aee1aee1aee
def n43_R : List Nat := [0,1,2,3]
def n43_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_B : baseOK n43_T n43_R n43_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s0 : SliceProp true n43_R n43_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n43_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s1 : SliceProp true n43_R n43_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n43_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s2 : SliceProp true n43_R n43_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n43_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_s3 : SliceProp true n43_R n43_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n43_B n13_B n13_L (by decide +kernel)
def n43_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n43_Z_ok : ∀ s ∈ n43_Z, SliceProp true n43_R n43_T s := by
  simp only [n43_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n43_s0
  · exact n43_s1
  · exact n43_s2
  · exact n43_s3
def n43_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[(1,0,1)]),(3,[(3,0,1)]),(3,[]),(0,[]),(2,[]),(1,[]),(2,[(1,0,1)]),(1,[(0,1,2)]),(1,[(3,1,2)]),(0,[(0,0,2)]),(2,[(3,0,1)]),(0,[(2,0,1)]),(3,[(3,1,2)]),(0,[(3,0,2)])]
def n43_t : Tabs := (n43_C.map (mkCut true n43_Z),[],[[]],[1,2,3,5,6,7,9,11,12],[0,4,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_tp : TabsP true n43_R n43_T n43_t :=
  mkTabsP (cutsGood n43_Z_ok (by decide +kernel)) (by decide +kernel)
def n43_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x800,0x1000]
def n43_QM : List Nat := [1,16,0x100,0x400,0x2000,0x4000,0x8000]
def n43_C16 := toC16 n43_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_cfg : DagCfg true n43_R n43_T n43_E n43_t 14 14 127 9 7 128 0x102040810204081 0x7fffffffffffffff n43_PM n43_QM n43_C16 [] := mkDagCfg n43_B n43_tp (by decide +kernel)
def n43_h : List Nat := [2,4,3,6,5,0,7,1,9,10,8,12,11,13]
def n43_d3 := [[EX,II,JQ,JT],[GG,JQ,KC,LU],[GH,JQ,KC,LU],[FX,II,JK,JT],[EX,JK,JQ,KC],[EX,JQ,JT,KC],[EX,JQ,JT],[FX,JK,JQ,JT],[JQ,KC,KY,LU],[JQ,JT,KY,LU],[ES,FX,LU],[FX,JR,KC,LU],[FX,FZ,II,JT],[EX,II,JT,KY],[FX,II,IP,JT],[FX,GB,II,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l3 : LevelN true n43_T 3 n43_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0xfbec3ed97]) n43_cfg (LevelN_nil true n43_T 2) rfl rfl (by decide +kernel)
def n43_x3 := toC16 n43_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len3 : 16 = n43_d3.length := by decide +kernel
def n43_d4 := [[EX,II,JQ,KC,LU],[CS,FX,JQ,KC,LU],[DI,FX,JQ,KC,LU],[FX,II,JG,KC,LU],[CD,FX,II,KC,LU],[FX,II,JK,KC,LU],[CE,FX,II,KC,LU],[FX,II,JQ,JT,LU],[BS,FX,II,JQ,LU],[EX,JQ,KC,LU],[FX,JG,JQ,KC,LU],[CD,FX,JQ,KC,LU],[FX,JK,JQ,KC,LU],[CE,FX,JQ,KC,LU],[FX,JQ,JT,KC,LU],[FX,JQ,JT,LU],[BS,FX,JQ,LU],[EN,FX,JT,KC,LU],[EN,FX,JT,LU],[BS,EN,FX,LU],[FX,II,JB,KC,LU],[ET,FX,II,KC,LU],[FX,FZ,II,KC,LU],[EU,FX,II,JT,LU],[FX,II,JC,KC,LU],[FN,FX,II,KC,LU],[EX,FX,II,JT,KC],[EX,FX,II,JT],[FX,GG,II,KC,LU],[CR,FX,II,KC,LU],[FX,II,IP,KC,LU],[CS,FX,II,JT,LU],[FX,GH,II,KC,LU],[FX,HE,II,KC,LU],[FX,II,KC,KY,LU],[FX,II,KC,LF,LU],[FX,II,JT,KY,LU],[ET,FX,II,JT,LU],[FX,II,JT,LF,LU],[CR,FX,II,JT,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l4 : LevelN true n43_T 4 n43_d4 :=
  levelStep_fast (nl := 16) (nx := n43_x3) (hintWords 32 102 [0x83d0b422e4080a94ac21415242139ce03a80040406318c601815a0120026e709a6630ec085645019e631800a026090066300a81440771e2031842818837b845,0x670443a74416ee410ac4e860ce085c131617a7694d1c9210e710a64]) n43_cfg n43_l3 n43_len3 rfl (by decide +kernel)
def n43_x4 := toC16 n43_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len4 : 40 = n43_d4.length := by decide +kernel
def n43_d5 := [[FX,II,JQ,KC,LU],[FX,JQ,KC,LU],[EN,FX,KC,LU],[EU,FX,II,KC,LU],[EX,FX,II,KC,LU],[CS,FX,II,KC,LU],[DI,FX,II,KC,LU],[FX,II,JT,KC,LU],[FX,II,JT,LU],[BS,FX,II,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l5 : LevelN true n43_T 5 n43_d5 :=
  levelStep_fast (nl := 40) (nx := n43_x4) (hintZip n43_h 266 (hintWords 16 128 [0x222ee202e11e4ee4001e111222e00e124ee411e977ee277229924774449494242e355eee55ee33ee25522233332422eee00ee11ee554e33422e23342442222,0xdeed0101111111111010000060e6e6e00000e8e8e68ee8101000010006e116e4e4e0e118e2e2ee0000044e04e11e002ee21ebb11141c4ee00e14112ee200e0e0,0xea]) (hintWords 64 85 [0x85e5b5d29cf281d56daf1a258f07dc42fad4bad3ecad2aa9a173a78d49a59234a28607de75c6da6585d65544d24503ce])) n43_cfg n43_l4 n43_len4 rfl (by decide +kernel)
def n43_x5 := toC16 n43_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len5 : 10 = n43_d5.length := by decide +kernel
def n43_d6 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_l6 : LevelN true n43_T 6 n43_d6 :=
  levelStep_fast (nl := 10) (nx := n43_x5) (hintWords 32 102 [0xb9042b5682116642164210e2420e051bdc3]) n43_cfg n43_l5 n43_len5 rfl (by decide +kernel)
def n43_x6 := toC16 n43_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_len6 : 1 = n43_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43_L : LowN true n43_R n43_T 7 :=
  lowSearch n43_B n43_l6 (by decide +kernel)
def n44_T : Nat := 0x1eee1eee1eee1eee
def n44_R : List Nat := [0,1,2,3]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_s0 : SliceProp true n44_R n44_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n44_B n4_B n4_L (by decide +kernel)
def n44_Z : List SliceD := [(0xf0f0,4,[0,1,3],false)]
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by
  simp only [n44_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n44_s0
def n44_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(0,[(2,0,1)]),(0,[(3,0,1)])]
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000]
def n44_QM : List Nat := [1,16,0x100,0x2000,0x4000,0x8000]
def n44_C16 := toC16 n44_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 4 4 63 10 6 64 0x41041041041041 0xfffffffffffffff n44_PM n44_QM n44_C16 [] := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_h : List Nat := [1,0,2,3]
def n44_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l4 : LevelN true n44_T 4 n44_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0x55780]) n44_cfg (LevelN_nil true n44_T 3) rfl rfl (by decide +kernel)
def n44_x4 := toC16 n44_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_len4 : 1 = n44_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_L : LowN true n44_R n44_T 5 :=
  lowSearch n44_B n44_l4 (by decide +kernel)
def n45_T : Nat := 0x2ce02ce02ce02ce0
def n45_R : List Nat := [0,1,2,3]
def n45_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_B : baseOK n45_T n45_R n45_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s0 : SliceProp true n45_R n45_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n45_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s1 : SliceProp true n45_R n45_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n45_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s2 : SliceProp true n45_R n45_T (0xf0f0,3,[0,1,3],false) :=
  mkSlice (w := 4) n45_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_s3 : SliceProp true n45_R n45_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n45_B n2_B n2_L (by decide +kernel)
def n45_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,1,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n45_Z_ok : ∀ s ∈ n45_Z, SliceProp true n45_R n45_T s := by
  simp only [n45_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n45_s0
  · exact n45_s1
  · exact n45_s2
  · exact n45_s3
def n45_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[]),(0,[(0,0,1)]),(1,[(0,1,2)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2)])]
def n45_t : Tabs := (n45_C.map (mkCut true n45_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_tp : TabsP true n45_R n45_T n45_t :=
  mkTabsP (cutsGood n45_Z_ok (by decide +kernel)) (by decide +kernel)
def n45_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000]
def n45_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000,0x4000,0x8000]
def n45_C16 := toC16 n45_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_cfg : DagCfg true n45_R n45_T n45_E n45_t 8 8 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n45_PM n45_QM n45_C16 [] := mkDagCfg n45_B n45_tp (by decide +kernel)
def n45_h : List Nat := [1,2,5,0,3,7,6,4]
def n45_d3 := [[FX,GQ,HI,KC],[FX,II,IP,KC],[CS,FX,HI,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l3 : LevelN true n45_T 3 n45_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x175]) n45_cfg (LevelN_nil true n45_T 2) rfl rfl (by decide +kernel)
def n45_x3 := toC16 n45_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len3 : 3 = n45_d3.length := by decide +kernel
def n45_d4 := [[FX,GQ,II,KC,LU],[CS,FX,II,KC,LU],[FX,HI,II,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l4 : LevelN true n45_T 4 n45_d4 :=
  levelStep_fast (nl := 3) (nx := n45_x3) (hintWords 16 128 [0xa811575755575a91238432]) n45_cfg n45_l3 n45_len3 rfl (by decide +kernel)
def n45_x4 := toC16 n45_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len4 : 3 = n45_d4.length := by decide +kernel
def n45_d5 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_l5 : LevelN true n45_T 5 n45_d5 :=
  levelStep_fast (nl := 3) (nx := n45_x4) (hintWords 16 128 [0x1011111a190081111220032232222]) n45_cfg n45_l4 n45_len4 rfl (by decide +kernel)
def n45_x5 := toC16 n45_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_len5 : 1 = n45_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45_L : LowN true n45_R n45_T 6 :=
  lowSearch n45_B n45_l5 (by decide +kernel)
def n46_T : Nat := 0x1aea1aea1aea1aea
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x5555,4,[2,1,3],false) :=
  mkSlice (w := 0) n46_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n46_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n46_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s3 : SliceProp true n46_R n46_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n46_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s4 : SliceProp true n46_R n46_T (0xff00,4,[0,1,2],false) :=
  mkSlice (w := 8) n46_B n13_B n13_L (by decide +kernel)
def n46_Z : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
  · exact n46_s3
  · exact n46_s4
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(4,[]),(1,[]),(0,[]),(3,[])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,8,32,64,0x80,0x200,0x800,0x1000]
def n46_QM : List Nat := [1,4,16,0x100,0x400,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 5 5 255 8 8 256 0x101010101010101 0xffffffffffffffff n46_PM n46_QM n46_C16 [] := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_h : List Nat := [1,4,0,2,3]
def n46_d5 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5 : LevelN true n46_T 5 n46_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x92610418209092649120c2]) n46_cfg (LevelN_nil true n46_T 4) rfl rfl (by decide +kernel)
def n46_x5 := toC16 n46_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len5 : 1 = n46_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 6 :=
  lowSearch n46_B n46_l5 (by decide +kernel)
def n47_T : Nat := 0x6ac06ac06ac06ac0
def n47_R : List Nat := [0,1,2,3]
def n47_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_B : baseOK n47_T n47_R n47_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_s0 : SliceProp true n47_R n47_T (0xaaaa,4,[3,1,2],false) :=
  mkSlice (w := 1) n47_B n14_B n14_L (by decide +kernel)
def n47_Z : List SliceD := [(0xaaaa,4,[3,1,2],false)]
theorem n47_Z_ok : ∀ s ∈ n47_Z, SliceProp true n47_R n47_T s := by
  simp only [n47_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n47_s0
def n47_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n47_t : Tabs := (n47_C.map (mkCut true n47_Z),[],[],[6,7,9,11,13,14],[0,1,2,3,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_tp : TabsP true n47_R n47_T n47_t :=
  mkTabsP (cutsGood n47_Z_ok (by decide +kernel)) (by decide +kernel)
def n47_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000]
def n47_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x8000]
def n47_C16 := toC16 n47_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_cfg : DagCfg true n47_R n47_T n47_E n47_t 4 4 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n47_PM n47_QM n47_C16 [] := mkDagCfg n47_B n47_tp (by decide +kernel)
def n47_h : List Nat := [0,1,2,3]
def n47_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_l4 : LevelN true n47_T 4 n47_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 256 [0xe5400]) n47_cfg (LevelN_nil true n47_T 3) rfl rfl (by decide +kernel)
def n47_x4 := toC16 n47_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_len4 : 1 = n47_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47_L : LowN true n47_R n47_T 5 :=
  lowSearch n47_B n47_l4 (by decide +kernel)
def n48_T : Nat := 0x7a8f8a807a8f8a8
def n48_R : List Nat := [0,1,2,3,4]
def n48_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,8,24)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_B : baseOK n48_T n48_R n48_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s0 : SliceProp true n48_R n48_T (0x11111111,4,[3,2,4],false) :=
  mkSlice (w := 0) n48_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s1 : SliceProp true n48_R n48_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n48_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s2 : SliceProp true n48_R n48_T (0x33333333,6,[0,3,2,4],false) :=
  mkSlice (w := 0) n48_B n45_B n45_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s3 : SliceProp true n48_R n48_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n48_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s4 : SliceProp true n48_R n48_T (0xf0f0f0f,5,[0,3,4,1],false) :=
  mkSlice (w := 0) n48_B n47_B n47_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s5 : SliceProp true n48_R n48_T (0x30303030,3,[0,3,4],false) :=
  mkSlice (w := 4) n48_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s6 : SliceProp true n48_R n48_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n48_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s7 : SliceProp true n48_R n48_T (0xffff,4,[0,2,3,1],false) :=
  mkSlice (w := 0) n48_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_s8 : SliceProp true n48_R n48_T (0xffff0000,6,[0,1,2,3],false) :=
  mkSlice (w := 16) n48_B n15_B n15_L (by decide +kernel)
def n48_Z : List SliceD := [(0x11111111,4,[3,2,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,6,[0,3,2,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,5,[0,3,4,1],false),(0x30303030,3,[0,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,4,[0,2,3,1],false),(0xffff0000,6,[0,1,2,3],false)]
theorem n48_Z_ok : ∀ s ∈ n48_Z, SliceProp true n48_R n48_T s := by
  simp only [n48_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n48_s0
  · exact n48_s1
  · exact n48_s2
  · exact n48_s3
  · exact n48_s4
  · exact n48_s5
  · exact n48_s6
  · exact n48_s7
  · exact n48_s8
def n48_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(1,[]),(7,[]),(4,[]),(6,[]),(8,[]),(0,[]),(2,[]),(3,[]),(3,[(3,1,2)]),(0,[(0,0,2)]),(2,[(0,1,3)]),(1,[(0,2,3)]),(3,[(0,2,3)]),(4,[(0,1,2)])]
def n48_t : Tabs := (n48_C.map (mkCut true n48_Z),[],[[]],[3,5,7,11,12,13,14,15,19,21,23,24,25,26],[0,1,2,4,6,8,9,10,16,17,18,20,22,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_tp : TabsP true n48_R n48_T n48_t :=
  mkTabsP (cutsGood n48_Z_ok (by decide +kernel)) (by decide +kernel)
def n48_PM : List Nat := [8,32,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x1000000,0x2000000,0x4000000]
def n48_QM : List Nat := [1,2,4,16,64,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x100000,0x400000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n48_C16 := toC16 n48_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_cfg : DagCfg true n48_R n48_T n48_E n48_t 15 15 262143 14 18 262144 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n48_PM n48_QM n48_C16 [] := mkDagCfg n48_B n48_tp (by decide +kernel)
def n48_h : List Nat := [0,4,5,14,3,1,12,2,6,10,11,7,9,13,8]
def n48_d5 := [[FX,II,KC,LT,LU,LX]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l5 : LevelN true n48_T 5 n48_d5 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xeee]) n48_cfg (LevelN_nil true n48_T 4) rfl rfl (by decide +kernel)
def n48_x5 := toC16 n48_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len5 : 1 = n48_d5.length := by decide +kernel
def n48_d6 := [[BS,FX,II,KC,LU,MJ],[FX,II,KC,LT,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l6 : LevelN true n48_T 6 n48_d6 :=
  levelStep_fast (nl := 1) (nx := n48_x5) (hintWords 16 128 [0x4544ee4ee2ef244442ab2ebadbecc4cc42ac2cacecdacba4430000090003902052300000006010]) n48_cfg n48_l5 n48_len5 rfl (by decide +kernel)
def n48_x6 := toC16 n48_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len6 : 2 = n48_d6.length := by decide +kernel
def n48_d7 := [[FX,II,KC,LU,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_l7 : LevelN true n48_T 7 n48_d7 :=
  levelStep_fast (nl := 2) (nx := n48_x6) (hintWords 32 102 [0x852920528ca378c83294a53908619cc838c25094240982608c28304e6]) n48_cfg n48_l6 n48_len6 rfl (by decide +kernel)
def n48_x7 := toC16 n48_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_len7 : 1 = n48_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48_L : LowN true n48_R n48_T 8 :=
  lowSearch n48_B n48_l7 (by decide +kernel)
def n49_T : Nat := 0x7f007f007f007f0
def n49_R : List Nat := [0,1,2,3]
def n49_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_B : baseOK n49_T n49_R n49_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_s0 : SliceProp true n49_R n49_T (0xaaaa,4,[2,1,3],false) :=
  mkSlice (w := 1) n49_B n13_B n13_L (by decide +kernel)
def n49_Z : List SliceD := [(0xaaaa,4,[2,1,3],false)]
theorem n49_Z_ok : ∀ s ∈ n49_Z, SliceProp true n49_R n49_T s := by
  simp only [n49_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n49_s0
def n49_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,1,2)]),(0,[(3,1,2)])]
def n49_t : Tabs := (n49_C.map (mkCut true n49_Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_tp : TabsP true n49_R n49_T n49_t :=
  mkTabsP (cutsGood n49_Z_ok (by decide +kernel)) (by decide +kernel)
def n49_PM : List Nat := [16,32,64,0x80,0x100,0x200,0x400]
def n49_QM : List Nat := [1,2,4,8,0x800,0x1000,0x2000,0x4000,0x8000]
def n49_C16 := toC16 n49_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_cfg : DagCfg true n49_R n49_T n49_E n49_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n49_PM n49_QM n49_C16 [] := mkDagCfg n49_B n49_tp (by decide +kernel)
def n49_h : List Nat := [0,1,2,3,4]
def n49_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_l4 : LevelN true n49_T 4 n49_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n49_cfg (LevelN_nil true n49_T 3) rfl rfl (by decide +kernel)
def n49_x4 := toC16 n49_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_len4 : 1 = n49_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49_L : LowN true n49_R n49_T 5 :=
  lowSearch n49_B n49_l4 (by decide +kernel)
def n50_T : Nat := 0x7f0f8f807f0f8f8
def n50_R : List Nat := [0,1,2,3,4]
def n50_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,3,19)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s0 : SliceProp true n50_R n50_T (0x11111111,4,[2,3,4],false) :=
  mkSlice (w := 0) n50_B n14_B n14_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s1 : SliceProp true n50_R n50_T (0xaaaaaaaa,7,[2,1,3,4],false) :=
  mkSlice (w := 1) n50_B n43_B n43_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s2 : SliceProp true n50_R n50_T (0xf0f0f0f,5,[3,0,1,4],false) :=
  mkSlice (w := 0) n50_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s3 : SliceProp true n50_R n50_T (0xff00ff00,5,[0,1,2,4],false) :=
  mkSlice (w := 8) n50_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_s4 : SliceProp true n50_R n50_T (0xffff0000,5,[0,1,2,3],false) :=
  mkSlice (w := 16) n50_B n49_B n49_L (by decide +kernel)
def n50_Z : List SliceD := [(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,7,[2,1,3,4],false),(0xf0f0f0f,5,[3,0,1,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by
  simp only [n50_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n50_s0
  · exact n50_s1
  · exact n50_s2
  · exact n50_s3
  · exact n50_s4
def n50_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(4,[]),(1,[(1,0,1)]),(1,[(3,0,1)]),(1,[(3,1,2)]),(1,[(3,1,3)]),(1,[(3,0,2)]),(1,[(3,0,3)]),(1,[(0,2,3)]),(1,[(3,2,3)])]
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[],[3,4,5,6,7,11,12,13,14,15,20,21,22,23,24,25,26],[0,1,2,8,9,10,16,17,18,19,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [8,16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000]
def n50_QM : List Nat := [1,2,4,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x80000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n50_C16 := toC16 n50_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 13 13 32767 17 15 32768 0x1000200040008001000200040008001000200040008001000200040008001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n50_PM n50_QM n50_C16 [] := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_h : List Nat := [1,2,0,4,3,5,11,6,7,8,9,10,12]
def n50_d7 := [[FX,II,KC,LU,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l7 : LevelN true n50_T 7 n50_d7 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 128 [0xc344bba04090308441733106155024412331021220212112221]) n50_cfg (LevelN_nil true n50_T 6) rfl rfl (by decide +kernel)
def n50_x7 := toC16 n50_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len7 : 1 = n50_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 8 :=
  lowSearch n50_B n50_l7 (by decide +kernel)
def n51_T : Nat := 0xacacacacacacacac
def n51_R : List Nat := [0,1,2]
def n51_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_B : baseOK n51_T n51_R n51_E = true := by decide +kernel
def n51_Z : List SliceD := []
theorem n51_Z_ok : ∀ s ∈ n51_Z, SliceProp true n51_R n51_T s := by simp [n51_Z]
def n51_C : List (Nat × List (Nat × Nat × Nat)) := []
def n51_t : Tabs := (n51_C.map (mkCut true n51_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_tp : TabsP true n51_R n51_T n51_t :=
  mkTabsP (cutsGood n51_Z_ok (by decide +kernel)) (by decide +kernel)
def n51_PM : List Nat := [4,8,32,0x80]
def n51_QM : List Nat := [1,2,16,64]
def n51_C16 := toC16 n51_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_cfg : DagCfg true n51_R n51_T n51_E n51_t 0 0 15 4 4 16 0x1111 0xffff n51_PM n51_QM n51_C16 [] := mkDagCfg n51_B n51_tp (by decide +kernel)
def n51_h : List Nat := []
def n51_d2 := [[FX,II,KC]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_l2 : LevelN true n51_T 2 n51_d2 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n51_cfg (LevelN_nil true n51_T 1) rfl rfl (by decide +kernel)
def n51_x2 := toC16 n51_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_len2 : 1 = n51_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51_L : LowN true n51_R n51_T 3 :=
  lowSearch n51_B n51_l2 (by decide +kernel)
def n52_T : Nat := 0xaec0aec0aec0aec
def n52_R : List Nat := [0,1,2,3]
def n52_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s0 : SliceProp true n52_R n52_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n52_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s1 : SliceProp true n52_R n52_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n52_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_s2 : SliceProp true n52_R n52_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n52_B n51_B n51_L (by decide +kernel)
def n52_Z : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by
  simp only [n52_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n52_s0
  · exact n52_s1
  · exact n52_s2
def n52_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(0,[(1,0,2)]),(0,[(2,0,2)]),(1,[])]
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [4,8,32,64,0x80,0x200,0x800]
def n52_QM : List Nat := [1,2,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def n52_C16 := toC16 n52_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 5 5 511 7 9 512 0x40201008040201 0x7fffffffffffffff n52_PM n52_QM n52_C16 [] := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_h : List Nat := [1,4,0,2,3]
def n52_d3 := [[FS,II,KC,LU],[FX,IQ,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3 : LevelN true n52_T 3 n52_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 []) n52_cfg (LevelN_nil true n52_T 2) rfl rfl (by decide +kernel)
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 2 = n52_d3.length := by decide +kernel
def n52_d4 := [[FX,KC,LU,LW],[FX,II,KC,LU,LY],[BS,FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l4 : LevelN true n52_T 4 n52_d4 :=
  levelStep_fast (nl := 2) (nx := n52_x3) (hintWords 8 170 [0x98d8d2]) n52_cfg n52_l3 n52_len3 rfl (by decide +kernel)
def n52_x4 := toC16 n52_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len4 : 3 = n52_d4.length := by decide +kernel
def n52_d5 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l5 : LevelN true n52_T 5 n52_d5 :=
  levelStep_fast (nl := 3) (nx := n52_x4) (hintWords 8 170 [0xe30925904809241248249]) n52_cfg n52_l4 n52_len4 rfl (by decide +kernel)
def n52_x5 := toC16 n52_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len5 : 1 = n52_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 6 :=
  lowSearch n52_B n52_l5 (by decide +kernel)
def n53_T : Nat := 0xff80ff80ff80ff8
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0xaaaa,4,[1,2,3],false) :=
  mkSlice (w := 1) n53_B n7_B n7_L (by decide +kernel)
def n53_Z : List SliceD := [(0xaaaa,4,[1,2,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n53_s0
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(2,0,2)])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [8,16,32,64,0x80,0x100,0x200,0x400,0x800]
def n53_QM : List Nat := [1,2,4,0x1000,0x2000,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 5 5 127 9 7 128 0x102040810204081 0x7fffffffffffffff n53_PM n53_QM n53_C16 [] := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_h : List Nat := [0,1,2,3,4]
def n53_d4 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l4 : LevelN true n53_T 4 n53_d4 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x4688000000]) n53_cfg (LevelN_nil true n53_T 3) rfl rfl (by decide +kernel)
def n53_x4 := toC16 n53_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len4 : 1 = n53_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 5 :=
  lowSearch n53_B n53_l4 (by decide +kernel)
def n54_T : Nat := 0xaac0aac0aac0aac0
def n54_R : List Nat := [0,1,2,3]
def n54_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xcccc,3,[0,2,3],false) :=
  mkSlice (w := 2) n54_B n51_B n51_L (by decide +kernel)
def n54_Z : List SliceD := [(0xcccc,3,[0,2,3],false)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n54_s0
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x8000]
def n54_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x4000]
def n54_C16 := toC16 n54_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 1 1 1023 6 10 1024 0x4010040100401 0xfffffffffffffff n54_PM n54_QM n54_C16 [] := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_h : List Nat := [0]
def n54_d3 := [[FX,II,KC,LU]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3 : LevelN true n54_T 3 n54_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 512 [0]) n54_cfg (LevelN_nil true n54_T 2) rfl rfl (by decide +kernel)
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 1 = n54_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 4 :=
  lowSearch n54_B n54_l3 (by decide +kernel)
def n55_T : Nat := 0xaaeac000aaeac0
def n55_R : List Nat := [0,1,2,3,4]
def n55_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_B : baseOK n55_T n55_R n55_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s0 : SliceProp true n55_R n55_T (0xaaaaaaaa,5,[1,2,3,4],false) :=
  mkSlice (w := 1) n55_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s1 : SliceProp true n55_R n55_T (0x3030303,4,[0,3,4],false) :=
  mkSlice (w := 0) n55_B n29_B n29_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s2 : SliceProp true n55_R n55_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n55_B n52_B n52_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_s3 : SliceProp true n55_R n55_T (0xff00ff,4,[0,1,2,4],false) :=
  mkSlice (w := 0) n55_B n54_B n54_L (by decide +kernel)
def n55_Z : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0x3030303,4,[0,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xff00ff,4,[0,1,2,4],false)]
theorem n55_Z_ok : ∀ s ∈ n55_Z, SliceProp true n55_R n55_T s := by
  simp only [n55_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n55_s0
  · exact n55_s1
  · exact n55_s2
  · exact n55_s3
def n55_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(1,[]),(2,[]),(2,[(1,1,3)]),(2,[(1,2,3)]),(2,[(3,2,3)])]
def n55_t : Tabs := (n55_C.map (mkCut true n55_Z),[],[],[6,7,9,11,13,14,15,17,19,21,23],[0,1,2,3,4,5,8,10,12,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_tp : TabsP true n55_R n55_T n55_t :=
  mkTabsP (cutsGood n55_Z_ok (by decide +kernel)) (by decide +kernel)
def n55_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000]
def n55_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n55_C16 := toC16 n55_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_cfg : DagCfg true n55_R n55_T n55_E n55_t 7 7 2097151 11 21 2097152 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n55_PM n55_QM n55_C16 [] := mkDagCfg n55_B n55_tp (by decide +kernel)
def n55_h : List Nat := [2,1,0,3,4,5,6]
def n55_d6 := [[FX,II,KC,LU,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_l6 : LevelN true n55_T 6 n55_d6 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 170 [0x18509289048249a41209249a489241248249249]) n55_cfg (LevelN_nil true n55_T 5) rfl rfl (by decide +kernel)
def n55_x6 := toC16 n55_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_len6 : 1 = n55_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55_L : LowN true n55_R n55_T 7 :=
  lowSearch n55_B n55_l6 (by decide +kernel)
def n56_T : Nat := 0x3030fafa64cceac0
def n56_R : List Nat := [0,1,2,3,4,5]
def n56_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,2,18),(5,1,33)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_B : baseOK n56_T n56_R n56_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s0 : SliceProp true n56_R n56_T (0x55005500550055,6,[2,1,4,5],false) :=
  mkSlice (w := 0) n56_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s1 : SliceProp true n56_R n56_T (0xcccccccccccccccc,7,[2,0,3,5,4],false) :=
  mkSlice (w := 2) n56_B n19_B n19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s2 : SliceProp true n56_R n56_T (0xf0f0f0f0f0f0f0f0,6,[0,3,5,1,4],false) :=
  mkSlice (w := 4) n56_B n25_B n25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s3 : SliceProp true n56_R n56_T (0xffff0000ffff0000,6,[2,0,3,5,1],false) :=
  mkSlice (w := 16) n56_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s4 : SliceProp true n56_R n56_T (0xff00ff00000000,4,[2,0,1,4],false) :=
  mkSlice (w := 32) n56_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s5 : SliceProp true n56_R n56_T (0x44004400440044,3,[2,4,5],false) :=
  mkSlice (w := 2) n56_B n1_B n1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s6 : SliceProp true n56_R n56_T (0x8888888888888888,5,[2,3,5,4],false) :=
  mkSlice (w := 3) n56_B n9_B n9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s7 : SliceProp true n56_R n56_T (0xa5a5a5a5a5a5a5a5,8,[0,3,5,1,4],false) :=
  mkEqSlice (src := 0) (dst := 2) n56_B n34_B n34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s8 : SliceProp true n56_R n56_T (0xa0a0a0a0a0a0a0a,5,[1,3,5,4],false) :=
  mkSlice (w := 1) n56_B n5_B n5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s9 : SliceProp true n56_R n56_T (0x50005000500050,4,[1,5,4],false) :=
  mkSlice (w := 4) n56_B n0_B n0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s10 : SliceProp true n56_R n56_T (0xa0a0a0a0a0a0a0a0,5,[3,5,1,4],false) :=
  mkSlice (w := 5) n56_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s11 : SliceProp true n56_R n56_T (0xaa00aa00aa00aa,7,[2,1,5,4],false) :=
  mkSlice (w := 1) n56_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s12 : SliceProp true n56_R n56_T (0x5500550055005500,6,[2,1,4,5],false) :=
  mkSlice (w := 8) n56_B n3_B n3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s13 : SliceProp true n56_R n56_T (0x55000000550000,4,[2,1,5],false) :=
  mkSlice (w := 16) n56_B n2_B n2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s14 : SliceProp true n56_R n56_T (0xaaaa0000aaaa0000,5,[2,3,5,1],false) :=
  mkSlice (w := 17) n56_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s15 : SliceProp true n56_R n56_T (0xaaaaaaaa,7,[2,1,3,4],false) :=
  mkSlice (w := 1) n56_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s16 : SliceProp true n56_R n56_T (0xc3c3c3c3c3c3c3c3,6,[1,0,3,5,4],false) :=
  mkEqSlice (src := 1) (dst := 2) n56_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s17 : SliceProp true n56_R n56_T (0xc0c0c0c0c0c0c0c,6,[0,3,5,4],false) :=
  mkSlice (w := 2) n56_B n15_B n15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s18 : SliceProp true n56_R n56_T (0xcc00cc00cc00cc,5,[2,0,4,5],false) :=
  mkSlice (w := 2) n56_B n16_B n16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s19 : SliceProp true n56_R n56_T (0x3300330033003300,4,[2,0,5,4],false) :=
  mkSlice (w := 8) n56_B n11_B n11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s20 : SliceProp true n56_R n56_T (0xcc00cc00cc00cc00,5,[2,0,5,4],false) :=
  mkSlice (w := 10) n56_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s21 : SliceProp true n56_R n56_T (0xcccc3333cccc3333,7,[2,0,3,5,1],false) :=
  mkEqSlice (src := 1) (dst := 4) n56_B n40_B n40_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s22 : SliceProp true n56_R n56_T (0x333300003333,4,[0,5,2,3],false) :=
  mkSlice (w := 0) n56_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s23 : SliceProp true n56_R n56_T (0xcccccccc33333333,7,[0,2,3,1,4],false) :=
  mkEqSlice (src := 1) (dst := 5) n56_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s24 : SliceProp true n56_R n56_T (0xcccccccc,5,[2,4,0,3],false) :=
  mkSlice (w := 2) n56_B n18_B n18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s25 : SliceProp true n56_R n56_T (0xf000f000f000f,5,[0,1,4,5],false) :=
  mkSlice (w := 0) n56_B n20_B n20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s26 : SliceProp true n56_R n56_T (0xf000f000f000f00,5,[1,0,5,4],false) :=
  mkSlice (w := 8) n56_B n21_B n21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s27 : SliceProp true n56_R n56_T (0xf000f000f000f000,5,[0,5,1,4],false) :=
  mkSlice (w := 12) n56_B n6_B n6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s28 : SliceProp true n56_R n56_T (0xf0f00f0ff0f00f0f,8,[0,3,5,2,1],false) :=
  mkEqSlice (src := 2) (dst := 4) n56_B n48_B n48_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s29 : SliceProp true n56_R n56_T (0xf0f00000f0f00000,5,[0,3,5,1],false) :=
  mkSlice (w := 20) n56_B n24_B n24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s30 : SliceProp true n56_R n56_T (0xf0f0f0f00f0f0f0f,8,[0,3,2,1,4],false) :=
  mkEqSlice (src := 2) (dst := 5) n56_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s31 : SliceProp true n56_R n56_T (0xf0f0f0f,5,[1,0,3,4],false) :=
  mkSlice (w := 0) n56_B n22_B n22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s32 : SliceProp true n56_R n56_T (0xf0f0f0f0,5,[1,0,3,4],false) :=
  mkSlice (w := 4) n56_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s33 : SliceProp true n56_R n56_T (0xff000000ff,4,[2,5,0,1],false) :=
  mkSlice (w := 0) n56_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s34 : SliceProp true n56_R n56_T (0xff000000ff000000,5,[2,0,5,1],false) :=
  mkSlice (w := 24) n56_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s35 : SliceProp true n56_R n56_T (0xff00ff00,7,[2,1,0,4],false) :=
  mkSlice (w := 8) n56_B n8_B n8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s36 : SliceProp true n56_R n56_T (0xff00ff0000000000,4,[2,0,1,4],false) :=
  mkSlice (w := 40) n56_B n26_B n26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s37 : SliceProp true n56_R n56_T (0xffff00000000ffff,7,[2,0,3,1,4],false) :=
  mkEqSlice (src := 4) (dst := 5) n56_B n55_B n55_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_s38 : SliceProp true n56_R n56_T (0xffff0000,5,[2,1,0,3],false) :=
  mkSlice (w := 16) n56_B n27_B n27_L (by decide +kernel)
def n56_Z : List SliceD := [(0x55005500550055,6,[2,1,4,5],false),(0xcccccccccccccccc,7,[2,0,3,5,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,3,5,1,4],false),(0xffff0000ffff0000,6,[2,0,3,5,1],false),(0xff00ff00000000,4,[2,0,1,4],false),(0x44004400440044,3,[2,4,5],false),(0x8888888888888888,5,[2,3,5,4],false),(0xa5a5a5a5a5a5a5a5,8,[0,3,5,1,4],false),(0xa0a0a0a0a0a0a0a,5,[1,3,5,4],false),(0x50005000500050,4,[1,5,4],false),(0xa0a0a0a0a0a0a0a0,5,[3,5,1,4],false),(0xaa00aa00aa00aa,7,[2,1,5,4],false),(0x5500550055005500,6,[2,1,4,5],false),(0x55000000550000,4,[2,1,5],false),(0xaaaa0000aaaa0000,5,[2,3,5,1],false),(0xaaaaaaaa,7,[2,1,3,4],false),(0xc3c3c3c3c3c3c3c3,6,[1,0,3,5,4],false),(0xc0c0c0c0c0c0c0c,6,[0,3,5,4],false),(0xcc00cc00cc00cc,5,[2,0,4,5],false),(0x3300330033003300,4,[2,0,5,4],false),(0xcc00cc00cc00cc00,5,[2,0,5,4],false),(0xcccc3333cccc3333,7,[2,0,3,5,1],false),(0x333300003333,4,[0,5,2,3],false),(0xcccccccc33333333,7,[0,2,3,1,4],false),(0xcccccccc,5,[2,4,0,3],false),(0xf000f000f000f,5,[0,1,4,5],false),(0xf000f000f000f00,5,[1,0,5,4],false),(0xf000f000f000f000,5,[0,5,1,4],false),(0xf0f00f0ff0f00f0f,8,[0,3,5,2,1],false),(0xf0f00000f0f00000,5,[0,3,5,1],false),(0xf0f0f0f00f0f0f0f,8,[0,3,2,1,4],false),(0xf0f0f0f,5,[1,0,3,4],false),(0xf0f0f0f0,5,[1,0,3,4],false),(0xff000000ff,4,[2,5,0,1],false),(0xff000000ff000000,5,[2,0,5,1],false),(0xff00ff00,7,[2,1,0,4],false),(0xff00ff0000000000,4,[2,0,1,4],false),(0xffff00000000ffff,7,[2,0,3,1,4],false),(0xffff0000,5,[2,1,0,3],false)]
theorem n56_Z_ok : ∀ s ∈ n56_Z, SliceProp true n56_R n56_T s := by
  simp only [n56_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n56_s0
  · exact n56_s1
  · exact n56_s2
  · exact n56_s3
  · exact n56_s4
  · exact n56_s5
  · exact n56_s6
  · exact n56_s7
  · exact n56_s8
  · exact n56_s9
  · exact n56_s10
  · exact n56_s11
  · exact n56_s12
  · exact n56_s13
  · exact n56_s14
  · exact n56_s15
  · exact n56_s16
  · exact n56_s17
  · exact n56_s18
  · exact n56_s19
  · exact n56_s20
  · exact n56_s21
  · exact n56_s22
  · exact n56_s23
  · exact n56_s24
  · exact n56_s25
  · exact n56_s26
  · exact n56_s27
  · exact n56_s28
  · exact n56_s29
  · exact n56_s30
  · exact n56_s31
  · exact n56_s32
  · exact n56_s33
  · exact n56_s34
  · exact n56_s35
  · exact n56_s36
  · exact n56_s37
  · exact n56_s38
def n56_C : List (Nat × List (Nat × Nat × Nat)) := [(4,[]),(19,[]),(5,[]),(2,[]),(6,[]),(22,[]),(3,[]),(20,[]),(24,[]),(8,[]),(25,[]),(0,[]),(14,[]),(9,[]),(1,[]),(34,[]),(12,[]),(38,[]),(11,[]),(17,[]),(7,[]),(13,[]),(29,[]),(33,[]),(11,[(0,1,3)]),(0,[(0,1,2)]),(6,[(1,0,3)]),(9,[(0,0,2)]),(15,[(0,1,3),(1,0,4)]),(24,[(1,0,1)]),(1,[(1,0,4)]),(2,[(0,3,4)]),(28,[]),(15,[(0,1,3)]),(37,[]),(15,[]),(10,[]),(27,[]),(8,[(0,0,3)]),(32,[]),(31,[(0,0,3)]),(31,[]),(30,[]),(17,[(3,0,3)]),(18,[]),(26,[]),(12,[(3,1,2)]),(15,[(0,0,1)]),(15,[(0,1,3),(0,0,1)]),(15,[(0,0,1),(0,1,3)]),(25,[(1,0,2)]),(17,[(1,0,3),(0,0,1)]),(2,[(0,0,1)]),(3,[(0,1,2)]),(32,[(0,1,2)]),(38,[(0,2,3)]),(8,[(1,1,2)]),(2,[(0,0,1),(1,2,5)]),(3,[(0,1,2),(1,3,5)]),(24,[(0,2,3)]),(7,[(0,0,1)]),(17,[(0,0,1)]),(29,[(0,0,1)]),(7,[(0,0,1),(1,2,5)]),(29,[(0,0,1),(1,2,4)]),(0,[(2,1,3)]),(8,[(0,0,3),(1,1,2)]),(6,[(1,1,2)]),(14,[(1,1,2)]),(17,[(0,0,1),(1,2,4)]),(8,[(1,1,2),(2,0,4)]),(0,[(2,1,3),(0,1,2)]),(10,[(0,2,3),(1,0,1)]),(10,[(1,0,1),(0,3,4)]),(0,[(0,1,3)]),(34,[(1,1,2)]),(26,[(1,1,2)]),(7,[(0,0,1),(0,3,4)]),(31,[(0,1,2)]),(2,[(0,0,1),(0,3,4)]),(7,[(0,3,4)]),(12,[(0,1,2)]),(10,[(1,0,1),(0,2,3)]),(14,[(1,1,2),(0,0,4)]),(6,[(2,0,3),(1,1,2)]),(37,[(0,1,2),(1,4,5)]),(0,[(0,1,2),(2,1,3)]),(10,[(2,2,3),(1,0,1)]),(11,[(0,1,2),(0,3,4)]),(11,[(0,2,3)]),(10,[(1,0,1)]),(8,[(1,1,2),(0,0,3)]),(14,[(2,0,3),(1,1,2)]),(6,[(1,0,3),(1,1,2)]),(6,[(1,1,2),(1,0,3)]),(14,[(1,0,3),(1,1,2)]),(0,[(0,1,2),(2,0,4)]),(9,[(2,0,2)]),(11,[(2,1,2),(0,1,3)]),(27,[(1,0,1)]),(9,[(0,1,2)]),(11,[(3,2,3)]),(30,[(0,0,1),(1,2,5)]),(13,[(2,0,1)]),(11,[(0,1,3),(2,1,2)]),(11,[(2,1,2)]),(8,[(1,1,2),(1,0,4)]),(14,[(1,1,2),(3,0,4)]),(21,[(0,1,2),(1,3,5)]),(9,[(2,1,2),(2,0,3)]),(10,[(1,0,1),(3,3,4)]),(6,[(1,1,2),(2,0,3)]),(11,[(0,1,3),(2,0,4)]),(11,[(0,1,3),(1,0,4)]),(9,[(2,1,2)]),(11,[(0,2,3),(2,1,4)]),(11,[(0,1,3),(2,2,4)]),(11,[(0,1,3),(1,2,4)]),(11,[(3,2,3),(2,1,4)]),(11,[(2,1,2),(0,3,4)]),(10,[(1,0,1),(2,2,3)]),(11,[(0,1,3),(0,2,3)]),(9,[(2,0,2),(2,1,3)]),(8,[(3,0,3),(1,1,2)]),(11,[(0,1,2)]),(11,[(2,1,2),(0,1,2)]),(11,[(0,1,2),(1,0,4)]),(11,[(0,1,2),(2,3,4)]),(11,[(2,1,2),(2,3,4)]),(11,[(3,2,3),(0,2,3)]),(11,[(3,2,3),(2,0,4)]),(13,[(0,0,2)]),(25,[(2,0,2)]),(17,[(0,0,1),(2,0,3)]),(25,[(0,1,2),(2,0,2)]),(32,[(0,0,3),(0,1,2)]),(32,[(0,1,2),(0,0,3)]),(2,[(0,3,4),(0,0,1)]),(2,[(0,0,1),(2,3,4)]),(15,[(0,0,1),(2,3,4)]),(17,[(2,0,3),(0,0,1)]),(25,[(2,0,2),(0,1,2)]),(15,[(2,0,1),(2,3,4)]),(3,[(2,0,4),(0,1,2)]),(15,[(2,0,1)]),(15,[(0,1,3),(2,0,1)]),(15,[(2,0,1),(0,1,3)]),(3,[(0,1,2),(2,0,4)]),(24,[(2,0,1),(0,2,3)]),(38,[(2,0,1),(0,2,3)]),(3,[(0,1,2),(1,0,4)]),(32,[(2,1,3),(0,1,2)]),(6,[(2,0,3)]),(15,[(0,1,3),(2,0,4)]),(25,[(0,1,2)]),(31,[(0,1,2),(0,0,3)]),(15,[(1,0,1)]),(15,[(1,0,1),(0,3,4)]),(15,[(3,0,1)]),(15,[(2,0,1),(1,3,4)]),(20,[(1,0,3)]),(24,[(0,2,3),(1,0,1)]),(10,[(0,2,3)]),(14,[(1,0,3)]),(14,[(2,0,3)]),(15,[(2,0,1),(1,0,3)]),(18,[(1,0,2)]),(27,[(0,2,3)]),(15,[(0,1,3),(1,0,3)]),(15,[(3,0,3),(0,1,3)]),(10,[(2,2,3)]),(15,[(1,1,3)]),(15,[(2,1,3)]),(27,[(2,2,3)]),(15,[(2,1,3),(3,0,3)]),(2,[(2,3,4),(0,0,1)]),(32,[(2,0,3),(0,1,2)]),(15,[(3,1,3)]),(15,[(0,0,3)]),(15,[(1,0,3)]),(15,[(1,0,3),(0,1,4)]),(8,[(3,0,3)]),(15,[(1,0,3),(3,1,4)]),(15,[(2,0,3)]),(15,[(3,0,3),(2,1,4)]),(15,[(3,0,3)]),(11,[(0,0,1)]),(31,[(2,1,2)]),(11,[(0,0,1),(2,3,4)]),(2,[(2,0,1)]),(24,[(2,2,3)]),(36,[]),(17,[(2,0,1)]),(11,[(0,0,1),(0,1,3)]),(3,[(2,1,2)]),(11,[(1,0,1)]),(11,[(1,0,1),(0,3,4)]),(29,[(2,0,1)]),(11,[(3,0,1)]),(32,[(2,1,2)]),(11,[(2,0,1)]),(11,[(2,0,1),(1,3,4)]),(11,[(2,0,1),(2,3,4)]),(11,[(2,0,1),(0,1,3)]),(11,[(2,0,1),(1,0,3)]),(34,[(2,0,3)]),(11,[(0,1,3),(1,0,3)]),(11,[(3,0,3),(0,1,3)]),(11,[(1,1,3)]),(11,[(2,1,3)]),(11,[(2,1,3),(3,0,3)]),(38,[(2,2,3)]),(11,[(3,1,3)]),(11,[(0,0,3)]),(11,[(1,0,3)]),(11,[(1,0,3),(0,1,4)]),(11,[(1,0,3),(3,1,4)]),(11,[(2,0,3)]),(11,[(3,0,3)]),(11,[(3,0,3),(2,1,4)]),(17,[(0,0,3)]),(28,[(0,3,4)]),(3,[(2,0,4)]),(2,[(2,3,4)]),(1,[(2,0,4)]),(32,[(0,0,3)]),(12,[(0,0,1),(0,1,2)]),(12,[(0,0,1)]),(12,[(2,0,1),(2,2,4)]),(12,[(2,0,1),(0,1,2)]),(12,[(2,0,1)]),(12,[(0,1,2),(2,0,4)]),(32,[(0,1,3)]),(12,[(0,1,2),(1,0,4)]),(17,[(2,0,3)]),(12,[(2,1,2)]),(12,[(0,0,2)]),(23,[]),(23,[(2,1,3)]),(3,[(1,0,4)]),(38,[(2,0,1)]),(24,[(2,0,1)]),(32,[(2,1,3)]),(1,[(3,0,4)]),(8,[(2,0,2)]),(3,[(1,2,3)]),(2,[(1,1,2)]),(2,[(1,1,2),(0,0,5)]),(17,[(1,1,2),(0,0,4)]),(6,[(2,1,2)]),(2,[(2,1,2)]),(8,[(2,1,2)]),(17,[(2,1,2)]),(3,[(1,2,3),(0,1,5)]),(3,[(2,2,3)]),(15,[(0,0,1),(3,1,3)]),(25,[(2,1,3)]),(31,[(0,1,2),(2,0,4)]),(17,[(1,1,2)]),(34,[(1,0,3)]),(38,[(1,0,1)]),(10,[(2,0,1)]),(29,[(2,1,2)]),(17,[(3,2,3)]),(24,[(0,2,3),(1,0,4)]),(37,[(2,0,3)]),(29,[(1,1,2)]),(29,[(1,1,2),(0,0,4)]),(31,[(0,0,3),(0,1,2)]),(16,[]),(35,[]),(17,[(3,2,3),(1,1,2)]),(17,[(1,2,3)]),(20,[(2,0,3)]),(24,[(1,0,1),(0,2,3)]),(24,[(0,2,3),(2,0,1)]),(35,[(0,1,3)]),(17,[(0,2,3)]),(21,[]),(32,[(2,0,3)]),(15,[(0,1,3),(1,2,4)]),(31,[(0,1,2),(1,0,4)]),(15,[(0,1,3),(2,1,2)]),(20,[(3,2,3)]),(32,[(0,1,2),(2,0,3)]),(14,[(2,1,2)]),(31,[(3,0,3),(0,1,2)]),(35,[(3,1,3)]),(31,[(3,0,3)]),(15,[(2,1,2)]),(15,[(3,2,3)])]
def n56_t : Tabs := (n56_C.map (mkCut true n56_Z),[],[[]],[6,7,9,11,13,14,15,18,19,22,23,26,29,30,33,35,36,37,38,39,41,43,44,45,46,47,52,53,60,61],[0,1,2,3,4,5,8,10,12,16,17,20,21,24,25,27,28,31,32,34,40,42,48,49,50,51,54,55,56,57,58,59,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_tp : TabsP true n56_R n56_T n56_t :=
  mkTabsP (cutsGood n56_Z_ok (by decide +kernel)) (by decide +kernel)
def n56_PM : List Nat := [64,0x80,0x200,0x800,0x2000,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x4000000,0x20000000,0x40000000,0x200000000,0x800000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x20000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x10000000000000,0x20000000000000,0x1000000000000000,0x2000000000000000]
def n56_QM : List Nat := [1,2,4,8,16,32,0x100,0x400,0x1000,0x10000,0x20000,0x100000,0x200000,0x1000000,0x2000000,0x8000000,0x10000000,0x80000000,0x100000000,0x400000000,0x10000000000,0x40000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def n56_C16 := toC16 n56_t.cuts
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_cfg : DagCfg true n56_R n56_T n56_E n56_t 291 291 17179869183 30 34 17179869184 0x4000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001000000004000000010000000040000000100000000400000001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n56_PM n56_QM n56_C16 [] := mkDagCfg n56_B n56_tp (by decide +kernel)
def n56_h : List Nat := [2,1,5,23,0,4,3,9,6,8,67,56,7,13,37,36,41,12,58,57,19,68,39,17,15,90,22,14,21,11,10]
def n56_d3 := [[HK,KM,OH,OT],[GQ,HK,KI,OH],[GQ,KM,MF,OH],[E,GQ,KI,MJ],[HK,KC,KL,OH],[HK,KC,KK,OH],[E,HK,KC,KI],[HO,II,KM,OH],[HK,KC,NR,OH],[HK,KC,MZ,OT],[HK,KC,NE,OH],[DW,II,LN,MZ],[CZ,II,MZ,OU],[HK,JY,MZ,OH],[HK,KB,MZ,OH],[E,AA,DW,LN],[AA,HK,LL,OH],[E,AA,CZ,OU],[E,IR,LC,OH],[DB,II,IR,OH],[FU,HK,KB,MB],[E,DD,FX,NW],[E,IR,LD,OH],[CM,DW,KC,MJ],[E,DW,KC,ND],[E,AB,DW,KC],[CG,DW,KC,MJ],[E,DG,KC,MJ],[GQ,KN,MF,OH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l3 : LevelN true n56_T 3 n56_d3 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 85 [0x3a082]) n56_cfg (LevelN_nil true n56_T 2) rfl rfl (by decide +kernel)
def n56_x3 := toC16 n56_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len3 : 29 = n56_d3.length := by decide +kernel
def n56_d4_0 := [[II,KC,MF,MT,OH],[II,KC,MJ,MP,OW],[II,KC,MJ,MS,OH],[II,KC,MJ,MR,OH],[DQ,II,KC,MJ,MP],[II,KC,LS,MJ,OH],[II,KC,KU,MJ,OH],[II,KC,KT,MJ,OM],[II,IL,KC,KT,MJ],[II,KC,KT,MF,OH],[E,BE,DW,KC,MJ],[II,KM,MJ,OH,OT],[GQ,HK,II,KM,OH],[GQ,HK,KM,OH],[GQ,KM,MJ,OH,OW],[E,GQ,KM,MJ,OH],[GQ,II,KI,MJ,OH],[CZ,HK,II,KM,OH],[HK,KC,KM,OH,OW],[E,HK,KC,KM,OH],[F,HK,II,KM,OH],[HK,II,KC,KI,OH],[HY,II,KC,KI,MJ],[II,KC,KL,MJ,OH],[II,KC,KM,MF,OH],[II,KC,KK,MJ,OH],[E,II,KC,KI,MJ],[HP,II,KC,KM,OH],[IC,II,KM,MJ,OH],[F,II,KI,MJ,OH],[II,KC,MJ,NR,OH],[EG,II,KC,MJ,OH],[II,KC,MJ,MZ,OT],[EJ,II,KC,MJ,MZ],[GQ,HK,KC,MZ,OH],[II,IR,KC,MZ,OH],[II,KC,MJ,NE,OH],[II,IT,KC,MJ,OH],[CS,HK,KC,MZ,OH],[CZ,II,MJ,MZ,OH],[DW,II,KC,MJ,MZ],[HK,II,LN,MZ,OH],[CZ,HK,II,MZ,OH],[HK,II,KC,MZ,OU],[DW,HK,II,KC,MZ],[HK,KC,MZ,NS,OH],[Y,HK,KC,MZ,OH],[HK,KC,MZ,OH,OW],[E,HK,KC,MZ,OH],[II,IL,KC,MJ,MZ],[II,JY,MJ,MZ,OH],[HP,II,KC,MZ,OH],[II,KB,MJ,MZ,OH],[GZ,II,KC,MJ,OH],[HA,HK,II,KC,OH],[HA,KC,MJ,OH,OW],[E,HA,KC,MJ,OH],[II,KC,MJ,NB,OH],[AA,HK,KC,OH,OT],[GQ,KC,MJ,NC,OH],[AA,GQ,KC,MF,OH],[AF,GQ,KC,MJ,OH],[E,CX,KC,MJ,OH],[E,AA,IR,KC,OH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_0 : LevelN true n56_T 4 n56_d4_0 :=
  levelStep_fast (nl := 29) (nx := n56_x3) (hintWords 512 56 [0x98cc25d2f979525c5496cb4912c95cb0752b2980875299300a51259380a5324214aa53282149c843a934900526928e491242190c852301008743a0148c7438,0x24a39014b2460298cc00456]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4_1 := [[II,KC,MJ,NA,OH],[AA,HK,KC,OH,OL],[AF,CS,KC,MJ,OH],[AA,CZ,MJ,OH,OW],[E,AA,CZ,MJ,OH],[E,AA,DW,KC,MJ],[AA,HK,KB,MJ,OH],[AA,DW,II,LN,OH],[AA,HK,LN,OH,OW],[E,AA,HK,LN,OH],[CZ,DC,HK,II,OH],[AA,CZ,II,OH,OU],[AA,CZ,HK,OH,OW],[E,AA,CZ,HK,OH],[E,AA,HK,KC,OU],[E,AA,DW,HK,KC],[AA,DX,HK,KC,OH],[AA,HK,KB,OH],[AF,HK,II,KC,OH],[E,AF,HK,KC,OH],[HK,II,KC,KJ,OH],[AA,BO,HK,KC,OH],[AG,HK,II,KC,OH],[AA,HO,II,KC,OH],[AF,AJ,II,KC,OH],[AA,DS,KC,MJ,OH],[E,AA,HP,KC,OH],[AA,AK,II,KC,OH],[II,IR,LC,OH],[II,IX,LC,MJ,OH],[E,CS,LC,MJ,OH],[II,KC,LC,MF,OH],[II,KB,MJ,NH,OH],[II,KC,MB,NH,OW],[DQ,II,KC,MB,NH],[AH,II,KC,MB,OH],[HK,JI,KC,MJ,OH],[DJ,JI,KC,MJ,OH],[GK,II,KC,MJ,OH],[GQ,JN,KC,MJ,OH],[GJ,GQ,KC,MJ,OH],[FU,GQ,KC,MF,OH],[GF,HK,KC,MJ,OH],[II,JS,KC,MJ,OH],[II,IR,JS,KC,OH],[E,FU,IR,KC,OH],[CS,JN,KC,MJ,OH],[II,JN,LN,MJ,OH],[CZ,II,JN,MJ,OH],[II,JN,KC,MB,OH],[CZ,FU,MJ,OH,OW],[E,CZ,FU,MJ,OH],[E,DW,FU,KC,MJ],[FU,HK,KB,MJ,OH],[FU,HK,KC,MB,OW],[FU,II,KB,MB,MJ],[AL,DQ,FU,KC,MJ],[FU,GP,KC,MJ,OH],[EF,FX,HM,KC,OH],[FX,HK,KC,MB,OT],[AL,EJ,FX,KC,MJ],[FX,GQ,IS,MJ,OH],[FX,HK,KC,NK,OH],[FX,HC,HK,KC,OH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_1 : LevelN true n56_T 4 n56_d4_1 :=
  levelStep_fast (nl := 29) (nx := n56_x3) (hintWords 512 56 [0x6e6e439bcdc0454230e66a43240e89243014d404029b14a6a021d4a8845b99cc404022110c0442994d268429a1525e422f4c8bf339917e5c43]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4_2 := [[E,DD,FX,KC,MJ],[E,FX,IR,NW,OH],[DD,FX,II,NW,OH],[II,IR,JF,KC,OH],[E,CI,IR,KC,OH],[E,FW,IR,KC,OH],[E,FX,IR,KC,OX],[E,DD,FX,IR,KC],[FX,HV,IX,MJ,OH],[FX,HK,KC,MW,OH],[DE,FX,HK,KC,OH],[E,CS,LD,MJ,OH],[CS,FX,MD,NW,OH],[CS,FX,HV,MB,OH],[AL,CS,FX,NW,OH],[CZ,II,JE,MJ,OH],[II,JE,KC,MJ,OU],[DW,II,JE,KC,MJ],[CL,CZ,MJ,OH,OW],[E,CL,CZ,MJ,OH],[E,CL,DW,KC,MJ],[CL,HK,KB,MJ,OH],[E,DW,FX,LN,MJ],[FX,HK,LL,MJ,OH],[E,CZ,FX,MJ,OU],[E,CZ,DW,FX,MJ],[E,CZ,FW,MJ,OH],[EA,FX,KC,MJ,OH],[E,DW,FX,KC,MJ],[E,DW,JO,KC,MJ],[E,CK,DW,KC,MJ],[E,DW,EZ,KC,MJ],[E,EA,FX,KC,MJ],[DW,EA,FX,KC,MJ],[E,DW,FY,KC,MJ],[E,DW,FW,KC,MJ],[E,CF,DW,KC,MJ],[E,DW,KC,LE,MJ],[E,DW,KC,MJ,NJ],[E,DW,FX,KC,NW],[E,BT,DW,FX,KC],[FX,HK,KB,MB,OH],[AT,FX,HK,KB,OH],[AX,FX,HK,KC,OH],[FX,HK,KC,NU,OH],[BU,FX,HK,KC,OH],[E,FX,HK,KC,KP],[II,IL,KX,MJ,OH],[DV,FX,II,KC,OH],[DL,FX,HM,KC,OH],[FX,HM,KB,MJ,OH],[II,KC,KN,MF,OH],[AC,GQ,KC,MF,OH],[II,KC,MD,NI,OH],[FX,HV,KC,MD,OH],[CQ,GP,KC,MJ,OH],[FX,HV,KC,MB,OV],[DU,FX,HV,KC,MB],[FX,HV,LL,MJ,OH],[FX,HV,JZ,MB,OH],[BV,FX,HM,KC,OH],[FX,HM,KC,MC,OH],[AD,AK,II,KC,OH],[FX,GS,KA,MJ,OH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_2 : LevelN true n56_T 4 n56_d4_2 :=
  levelStep_fast (nl := 29) (nx := n56_x3) (hintWords 512 56 [0x649fcfc04029b80a7d3b9ecf2773a9a4ce64022a4e4db389cce27138]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4_3 := [[DA,FX,HM,MJ,OH],[M,FX,IR,NW,OH],[EO,IR,JS,KC,NY],[DB,FU,II,IR,NY],[P,CZ,FU,II,MJ]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l4_3 : LevelN true n56_T 4 n56_d4_3 :=
  levelStep_fast (nl := 29) (nx := n56_x3) (hintWords 512 56 [0x136]) n56_cfg n56_l3 n56_len3 rfl (by decide +kernel)
def n56_d4 : List (List Nat) := ((n56_d4_0 ++ n56_d4_1) ++ (n56_d4_2 ++ n56_d4_3))
theorem n56_l4 : LevelN true n56_T 4 n56_d4 := (LevelN_append (LevelN_append n56_l4_0 n56_l4_1) (LevelN_append n56_l4_2 n56_l4_3))
def n56_x4 := toC16 n56_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len4 : 197 = n56_d4.length := by decide +kernel
def n56_d5_0 := [[HY,II,KC,MJ,MT,OH],[II,KC,MJ,MT,OH,OW],[E,II,KC,MJ,MT,OH],[DQ,II,KC,MJ,MT,OH],[II,KC,MJ,MP,OH],[HK,II,KC,KT,MJ,OH],[DJ,II,KC,KT,MJ,OH],[HY,II,KC,KT,MJ,OH],[II,KC,KT,MJ,OH,OW],[E,II,KC,KT,MJ,OH],[DQ,II,KC,KT,MJ,OH],[II,KC,KT,MB,MJ,OH],[H,II,KC,KT,MJ,OH],[HK,II,IO,KC,MJ,OH],[BE,HJ,II,KC,MJ,OH],[BE,II,KC,MJ,OH,OU],[C,BE,II,KC,MJ,OH],[BE,DW,II,KC,MJ,OH],[E,BE,HK,KC,MJ,OH],[BE,HK,II,KC,MB,OH],[E,BE,HY,KC,MJ,OH],[BE,DL,II,KC,MJ,OH],[E,BG,II,KC,MJ,OH],[BE,II,KC,MD,MJ,OH],[II,KC,MB,MJ,MQ,OH],[AL,BE,II,KC,MJ,OH],[H,BE,II,KC,MB,OH],[H,BH,II,KC,MJ,OH],[BE,IA,II,KC,MJ,OH],[H,BE,II,KA,MJ,OH],[GQ,II,KM,MJ,OH],[HK,II,KC,KM,OH],[HY,II,KC,KM,MJ,OH],[II,KC,KM,MJ,OH,OW],[E,II,KC,KM,MJ,OH],[DQ,II,KC,KM,MJ,OH],[F,II,KM,MJ,OH],[II,KC,KI,MJ,OH],[GQ,II,KC,MJ,MZ,OH],[CS,II,KC,MJ,MZ,OH],[HK,II,KC,MJ,MZ,OH],[HK,II,KC,MZ,OH],[AJ,II,KC,MZ,OH],[DJ,II,KC,MJ,MZ,OH],[HR,II,KC,MJ,MZ,OH],[II,KC,MJ,MZ,NS,OH],[Y,II,KC,MJ,MZ,OH],[DN,II,KC,MJ,MZ,OH],[HY,II,KC,MJ,MZ,OH],[II,KC,MJ,MZ,OH,OW],[E,II,KC,MJ,MZ,OH],[DQ,II,KC,MJ,MZ,OH],[II,JX,KC,MJ,MZ,OH],[Z,II,KC,MJ,MZ,OH],[II,JZ,KC,MJ,MZ,OH],[F,II,KC,MJ,MZ,OH],[HA,II,KC,MJ,OH],[AA,II,KC,MJ,OH,OT],[AA,EJ,II,KC,MJ,OH],[AA,GQ,HK,II,KC,OH],[AA,GQ,HK,KC,OH],[AA,GQ,KC,MJ,OH,OW],[E,AA,GQ,KC,MJ,OH],[CX,II,KC,MJ,OH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_0 : LevelN true n56_T 5 n56_d5_0 :=
  levelStep_fast (nl := 197) (nx := n56_x4) (hintWords 512 56 [0x1c0087039010e004382000880401c0e4743a1c808812c208e4712b950e2523a1c4a070391d0e8743a010e470381c8e4703a93c924f261d0ea4b241d48c7238,0x9a148743a1ccce6531201026040978e47238970e87402010e47239260e07040010089202010e004021c0080449014b48c4723110852d220e004381c8087002,0x1cccc7340204dc72391c0e8743a1c0e4713f1c4f874381ccf66d329e0e472381d4ec733a1c8e26b319c8e072489c4dc9002014da6a48241089130214bc8643,0x2454ea551a85268b4fa710c874da60e8743a1d0ea96552190e940da4d228f461d0e68b44a1d0a8240200e4723a1d0e680391c94c7202a00e472399ece48138,0xad102b342ac0e874021c8e41a551d0e47239068e4aa3a068e6ac3aa9808823a2a836af522555875511d1541b55a800aa8552c15432020115cae191d0080448,0x15200402010e804021cccab65ab057cb55e98d6836422d86c855d01008743aa286c84429810836432190884029780ab2171d16a89420100abb5c0150e5d5b,0xe0b961010080402]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5_1 := [[AA,II,IR,KC,OH],[AA,II,KC,MJ,OH,OL],[AA,II,IX,KC,MJ,OH],[AA,CS,HK,KC,OH],[E,AA,CS,KC,MJ,OH],[AA,CZ,II,MJ,OH],[AA,II,KC,MJ,OH,OU],[AA,DW,II,KC,MJ,OH],[AA,HK,KC,MJ,OH,OW],[E,AA,HK,KC,MJ,OH],[AA,HK,II,LN,OH],[AA,CZ,HK,II,KC,OH],[AA,CZ,HK,II,OH],[AA,HK,II,KC,OH,OU],[AA,DW,HK,II,KC,OH],[AA,HK,HY,II,KC,OH],[AA,HK,KC,OH,OW],[E,AA,HK,II,KC,OH],[E,AA,HK,KC,OH],[AA,HK,II,JZ,KC,OH],[F,AA,HK,II,KC,OH],[AA,AJ,HY,II,KC,OH],[E,AA,AJ,II,KC,OH],[AA,II,KC,MJ,OH,OM],[AA,II,IL,KC,MJ,OH],[E,AA,DJ,KC,MJ,OH],[E,AA,HY,KC,MJ,OH],[AA,HY,KC,MJ,OH,OW],[II,KC,MJ,NC,OH],[AA,II,KB,MJ,OH],[AA,II,KC,MF,OH],[E,AF,II,KC,MJ,OH],[AF,II,KC,MJ,OH],[E,AA,DQ,KC,MJ,OH],[AA,HP,II,KC,OH],[II,KC,KJ,MJ,OH],[AA,BO,II,KC,MJ,OH],[AG,II,KC,MJ,OH],[AA,IC,II,KC,MJ,OH],[AA,II,KC,MC,OH],[AA,AL,II,KC,MJ,OH],[AA,IA,II,KC,MJ,OH],[AA,II,KA,MJ,OH],[CS,II,LC,MJ,OH],[HY,II,KC,LC,MJ,OH],[II,KC,LC,MJ,OH,OW],[E,II,KC,LC,MJ,OH],[DQ,II,KC,LC,MJ,OH],[HY,II,KC,MJ,NH,OH],[II,KC,MJ,NH,OH,OW],[E,II,KC,MJ,NH,OH],[DQ,II,KC,MJ,NH,OH],[II,KC,MB,NH,OH],[II,JI,KC,MJ,OH],[EF,FU,II,KC,MJ,OH],[EJ,FU,II,KC,MJ,OH],[FU,GQ,HK,KC,MJ,OH],[DJ,FU,GQ,KC,MJ,OH],[FU,GQ,KC,MJ,OH,OW],[E,FU,GQ,KC,MJ,OH],[GF,II,KC,MJ,OH],[FU,II,IR,KC,MJ,OH],[FU,II,IR,KC,OH],[FU,II,IX,KC,MJ,OH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_1 : LevelN true n56_T 5 n56_d5_1 :=
  levelStep_fast (nl := 197) (nx := n56_x4) (hintWords 512 56 [0xb90c04550b972cf662e05c2e38a51702e541c0e2c561b296c3602b210804400152404022110c040201008054801592c6020b85ec4020105e8c02010e02e02,0xb85bc2f6e2e05c84420b86e9a600b950c16d2110836021d182680221db2d61b0dda82e1b0b97c2f4c0d920bc172eda2ce431d0e87569b310ed0171d52c8602,0xbbdcae370b654c8e479b10c860201108843a1d15aec02015d404560100ae8022100ae76fb580805520100a6a430115ae56a1d00a9e43010e80571b710c054e,0x105c04029d8080574b480aae0221808043801008043a010e804021c80804020157af8172398805542c008aa022a8088e02bdcdc04420bde80579215e00402,0x205e474021c0e87438010e6f0391c8e87438318e0a6021c902ee631c5f404170b8082f560100a7c17015f6f97bbad96c03a010e874391cdd804020b80abe55,0x218e470392060872381c8e004431c0e4b839c080804401c80b0002bf9000402010e404020114c2e552985c70381c05c0417015f82e553205c70381c0e82f3f,0x1c918b443c61688d88c5968378ac39688602016241a382190c743a010e7118701008743a1d618923ac2e108785218e8aa3a1d154863a2ae101b83010088781,0x402c010c04380de40044301008057f1c008058f010083638011008002c700b1a43010087402]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5_2 := [[CS,FU,HK,KC,MJ,OH],[E,CS,FU,KC,MJ,OH],[HK,II,JN,KC,MJ,OH],[II,JN,KC,MJ,OH],[FU,HK,II,LN,MJ,OH],[CZ,FU,HK,II,MJ,OH],[CZ,FU,II,MJ,OH],[FU,HJ,II,KC,MJ,OH],[DW,FU,II,KC,MJ,OH],[FU,HK,KC,MJ,OH,OW],[E,FU,HK,KC,MJ,OH],[FU,HK,II,KC,MB,OH],[GJ,II,KC,MJ,OH],[FU,II,IL,KC,MJ,OH],[E,DJ,FU,KC,MJ,OH],[DL,FU,II,KC,MJ,OH],[FU,HY,II,JZ,KC,MJ],[F,FU,HY,II,KC,MJ],[FU,II,KB,MJ,OH],[FU,II,KC,MB,MJ,OW],[FU,II,KC,MF,MJ,OH],[FU,II,KC,MF,OH],[FU,II,KC,MD,MJ,OH],[E,FU,II,JZ,KC,MJ],[FU,HP,II,KC,MJ,OH],[DQ,FU,II,KC,MB,MJ],[H,DQ,FU,II,KC,MJ],[BP,FU,II,KC,MJ,OH],[CC,FU,II,KC,MJ,OH],[BO,FU,II,KC,MJ,OH],[BV,FU,II,KC,MJ,OH],[FU,II,JZ,KC,MB,MJ],[H,FU,II,JZ,KC,MJ],[FU,IC,II,KC,MJ,OH],[FU,II,KC,MC,MJ,OH],[FU,II,KC,MC,OH],[F,FU,II,KC,MB,MJ],[AL,FU,II,KC,MJ,OH],[FU,IA,II,KC,MJ,OH],[FU,II,KA,MJ,OH],[FX,HB,II,KC,MJ,OH],[E,EF,FX,KC,MJ,OH],[AT,EF,FX,II,KC,OH],[FX,HK,KC,MJ,OH,OT],[FX,II,KC,MB,MJ,OT],[CO,EJ,II,KC,MJ,OH],[EJ,FX,GT,KC,MJ,OH],[E,EJ,FX,KC,MJ,OH],[EJ,FX,II,KC,MB,MJ],[H,EJ,FX,II,KC,MJ],[CL,GQ,HK,KC,MJ,OH],[FX,GQ,HK,LN,MJ,OH],[FX,GQ,KC,MJ,OH,OU],[C,FX,GQ,KC,MJ,OH],[BW,FX,GQ,HK,MJ,OH],[FX,GQ,HK,KC,MB,OH],[AT,FX,GQ,HK,KC,OH],[E,FW,GQ,KC,MJ,OH],[E,FX,GT,KC,MJ,OH],[E,FX,GQ,KD,MJ,OH],[FX,GQ,KC,MD,MJ,OH],[E,BW,FX,GQ,MJ,OH],[FX,II,KC,MJ,NK,OH],[AL,FX,GQ,KC,MJ,OH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_2 : LevelN true n56_T 5 n56_d5_2 :=
  levelStep_fast (nl := 197) (nx := n56_x4) (hintWords 512 56 [0xca9a005972210c04382d0088796ca950a85c2e19cce381c0e0706033e4cb4380d8372415ca10c8602010e832391ce471402c9e480581c810cb40220644898d,0x1008aa02c1008aa022a9133599c210c019a000080598000080583010e004022180888430110c0402c590c04021d0087399001900594cbe588e44219133398,0x110c04001c14ca6381c00336441c110003832154703832154045a22168c85a1c110800001110819c0110c059bc290c88382d00804442310caa022180b1800,0x33e17d0808866a31918c63ad106c879ed092436390de8072431c8e43644210e33e3a351181a0d1c10f3c3acf10ebb9d]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5_3 := [[EL,FX,II,KC,MJ,OH],[FX,GQ,IG,KC,MJ,OH],[FX,GV,II,KC,MJ,OH],[FX,HC,II,KC,MJ,OH],[FX,GQ,HM,KC,MJ,OH],[AR,FX,II,KC,MJ,OH],[FX,II,KC,LP,MJ,OH],[E,FX,IR,KC,MJ,OH],[DD,FX,II,KC,MJ,OH],[FX,II,IR,NW,OH],[FX,II,IR,KC,OH,PE],[AT,FX,II,IR,KC,OH],[CI,II,IR,KC,OH],[E,FX,IR,KC,OH],[FX,II,IR,KC,OH,OX],[DD,FX,II,IR,KC,OH],[FX,HK,KC,MJ,OH,OL],[FJ,II,IX,KC,MJ,OH],[E,FX,IX,KC,MJ,OH],[FX,II,IX,MJ,NW,OH],[CL,CS,HK,KC,MJ,OH],[CS,FX,HK,LN,MJ,OH],[CS,FX,KC,MJ,OH,OU],[C,CS,FX,KC,MJ,OH],[CS,FX,HK,KC,MB,OH],[AT,CS,FX,HK,KC,OH],[E,CU,FX,KC,MJ,OH],[E,CS,FW,KC,MJ,OH],[CS,FX,KC,MD,MJ,OH],[E,CS,FX,MJ,NW,OH],[CS,FX,HV,MJ,OH],[CS,FX,II,MB,NW,OH],[FX,II,KC,MJ,MW,OH],[AL,CS,FX,KC,MJ,OH],[FX,II,JA,KC,MJ,OH],[CS,FX,IG,KC,MJ,OH],[CV,FX,II,KC,MJ,OH],[DE,FX,II,KC,MJ,OH],[CS,FX,HM,KC,MJ,OH],[HK,II,JE,KC,MJ,OH],[CL,CZ,II,KC,MJ,OH],[CL,CZ,II,MJ,OH],[CL,II,KC,MJ,OH,OU],[CL,DW,II,KC,MJ,OH],[CL,HK,KC,MJ,OH,OW],[E,CL,HK,KC,MJ,OH],[FX,II,LN,MJ,OH,OU],[DW,FX,II,LN,MJ,OH],[FX,HK,HV,LN,MJ,OH],[FX,HK,LN,MJ,OH,OW],[E,FX,HK,LN,MJ,OH],[AT,FX,HK,II,LN,OH],[FX,HY,II,LN,MJ,OH],[E,FX,II,LN,MJ,OH],[FX,II,LN,MB,OH],[AT,FX,II,LN,OH],[CZ,FX,II,MJ,OH,OU],[CZ,DW,FX,II,MJ,OH],[E,CZ,FX,HK,MJ,OH],[AT,CZ,FX,HK,II,OH],[E,CZ,FX,MJ,OH],[FX,HJ,KC,MJ,OH,OW],[E,FX,HJ,KC,MJ,OH],[FX,HJ,II,KC,NW,OH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_3 : LevelN true n56_T 5 n56_d5_3 :=
  levelStep_fast (nl := 197) (nx := n56_x4) (hintWords 512 56 [0x105f4c02010e02e023600886022180b4a171c05f485d2f120ba1b241782e17d2e8c2e3a2180b49a3235888600ce8e87215226880443010007202218008602,0x11b805ad0112405ac1c808360d2e97c1a440105cbdab1c80804020110f0043b2697546c0110c05a92180b55a92369087902310f4e430100b50430b85f4e02,0x1d6d367b20690c866c1d054885cd685c74430100800020110c74172180b6217016b00443d86c42e5cd81741a5c2e834bdab2e974ba391c974bba4d7ebf5da8,0x235b0be5fdd1bed6420d834b417dcda8dc5f2e834dc170b974c7b7db11c8844dc6d405b7226d086020b90c05b3db6d42e1bd919c2e17201c03617201000443,0x2a6f48c6e2a18379bbb86d88c5cde170a8543385ca9bb2a132dc6e371b8dc6e391b8dc170b97cbe6e2f9b82e4924924c8170b92492172f98cba723717437b9,0xe37e461d6f8d446cb59c8c46231188c54]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5_4 := [[E,FX,HK,KC,MJ,OU],[FX,HY,II,KC,MJ,OU],[E,DW,FX,HK,KC,MJ],[CK,DW,II,KC,MJ,OH],[DW,FX,KC,MJ,OH,OW],[DW,FX,HM,KC,MJ,OH],[DW,FX,HY,II,KC,MJ],[E,DW,FX,II,KC,MJ],[E,DW,FX,KC,MJ,OH],[E,DW,FX,KC,MJ],[DW,FX,II,KC,NW,OH],[BT,DW,FX,II,KC,OH],[DX,FX,HK,KC,MJ,OH],[FX,HK,KB,MJ,OH],[FX,HK,KC,MB,OH,OW],[AT,FX,HK,KC,OH,OW],[E,FW,HK,KC,MJ,OH],[E,FX,HM,KC,MJ,OH],[E,FX,HK,KC,MK,OH],[E,FX,HK,KC,MD,OH],[E,FX,HK,KC,NW,OH],[E,BT,FX,HK,KC,OH],[E,FX,HK,KC,MB,OH],[E,AT,FX,HK,KC,OH],[FX,HK,II,KC,NT,OH],[FX,HK,II,KC,KP,OH],[DZ,FX,II,KC,MJ,OH],[FX,HK,IE,KC,MJ,OH],[FX,II,IS,KC,MJ,OH],[FX,GT,HK,KC,MJ,OH],[FX,HK,II,IM,KC,OH],[FX,HY,II,KC,MJ,OI],[FX,HY,II,KC,MJ,MY],[E,FX,II,KC,MJ,MY],[BT,FX,II,KC,MY,OH],[AJ,DL,FX,II,KC,OH],[AJ,FX,II,KC,MD,OH],[AJ,FX,II,KC,KP,OH],[FX,II,KC,MB,NN,OH],[FH,II,IL,KC,MJ,OH],[E,FX,IL,KC,MJ,OH],[E,DM,FX,KC,MJ,OH],[E,DJ,FW,KC,MJ,OH],[E,DL,FX,KC,MJ,OH],[FX,GT,HY,KC,MJ,OH],[AL,FX,HY,KC,MJ,OH],[FX,HY,II,LM,MJ,OH],[FX,HJ,II,KC,NP,OH],[FX,HM,HY,KC,MJ,OH],[AI,DL,FX,II,KC,OH],[DL,FX,KC,MJ,OH,OW],[AT,DL,FX,II,KC,OH],[DS,FX,HY,KC,MJ,OH],[DS,FX,KC,MJ,OH],[FX,HU,II,KC,MJ,OH],[DP,FX,II,KC,MJ,OH],[FX,HV,HY,KC,MJ,OH],[FX,II,IW,KC,MJ,OH],[FX,GX,II,KC,MJ,OH],[FX,HY,II,KC,MJ,OK],[FX,HY,II,KC,KP,MJ],[DT,FX,II,KC,MJ,OH],[FX,II,IJ,KC,MJ,OH],[FX,HY,II,KE,MJ,OH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_4 : LevelN true n56_T 5 n56_d5_4 :=
  levelStep_fast (nl := 197) (nx := n56_x4) (hintWords 512 56 [0x116f7443cc5d2d202218088443dc10ee63a2172c89ca1c0eb97cab47265bc8e3f078dc5e270f8597df6fc01bf220577e3ae08576843de6e6e5b7e06ff7771,0x691890170be80041b21808001b0b90c05d101008360223f388e6ce5f44864722743944623f3c744723efc9644e36f48e4be69b005cee666405cde61088402,0x2e172100074020110c2e0221800017c2191487d4ea74fa800e98008c000100887d22180804023d12c000201118721b]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5_5 := [[FX,II,KB,MB,MJ,OH],[AT,FX,II,KB,MJ,OH],[BY,FX,II,MB,MJ,OH],[AX,FX,II,KC,MJ,OH],[FX,HM,KC,MJ,OH,OW],[FX,II,KC,MG,MJ,OH],[AT,FX,II,KC,MF,OH],[AC,II,KC,MF,OH],[FW,II,KC,MD,MJ,OH],[E,II,KC,LD,MJ,OH],[E,II,KC,MJ,NI,OH],[FX,II,KC,MD,NW,OH],[E,FX,HP,KC,MJ,OH],[E,AT,DQ,FX,KC,MJ],[FX,II,KC,MJ,NU,OH],[E,FX,HV,KC,MJ,OH],[BU,FX,II,KC,MJ,OH],[E,FX,GY,KC,MJ,OH],[E,FX,II,KC,KP,MJ],[AT,FX,HP,II,KC,OH],[AL,DQ,FX,KC,MJ,OH],[DQ,FX,II,KE,MJ,OH],[DQ,FX,HM,KC,MJ,OH],[FX,GP,KC,MJ,OH],[DU,FX,II,KC,MJ,OH],[FX,HV,II,KC,MB,OH],[FX,HU,HV,KC,MJ,OH],[FX,HV,KC,MJ,OH,OV],[D,FX,HV,KC,MJ,OH],[DU,FX,HV,KC,MJ,OH],[FX,HV,JZ,MJ,OH],[FX,HV,KC,MB,OH],[FX,II,JZ,MB,NW,OH],[AL,FX,II,KC,NW,OH],[AP,FX,II,KC,MB,OH],[X,FX,II,KC,MJ,OH],[FX,HZ,II,KC,MJ,OH],[EI,FX,II,KC,MJ,OH],[FX,GY,II,KC,MB,OH],[AT,FX,GY,II,KC,OH],[FX,IB,II,KC,MJ,OH],[BL,FX,II,KC,MJ,OH],[AL,BT,FX,II,KC,OH],[BT,FX,HM,II,KC,OH],[BT,FX,HM,KC,OH],[AT,BV,FX,II,KC,OH],[CA,FX,II,MJ,OH],[CB,FX,II,KC,MJ,OH],[H,AT,FX,II,JZ,KC],[FX,HM,JZ,KC,MJ,OH],[AY,FX,II,KC,MJ,OH],[BW,FX,II,ML,OH],[AT,FX,II,KC,MC,OH],[AD,II,KC,MC,OH],[F,FX,HM,KC,MJ,OH],[FX,IY,KC,MB,MJ,OH],[H,FX,IY,KC,MJ,OH],[FX,GO,GT,KC,MJ,OH],[EE,FX,GT,KC,MJ,OH],[FX,GT,KC,MB,MJ,OH],[H,FX,GT,KC,MJ,OH],[AE,AL,II,KC,MJ,OH],[AE,AO,II,KC,MJ,OH],[FX,IA,II,KC,MB,OH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_5 : LevelN true n56_T 5 n56_d5_5 :=
  levelStep_fast (nl := 197) (nx := n56_x4) (hintWords 512 56 [0xecebc863aec0e887ae218e49839ec00886020b80bae550105c0402eb1b0044301000d83a0110c746c20754884be700004430100887cdea8088602e66680443,0x1d1087263210e8d9db1c9088463210e41a42d805c7243011188c46ce1008c46237688d9bdf1b80402e885fa00221f6474421c8e4c6420173c0443dfefc8d7d,0xef910da6d221b4883a1d1b488022185c744b006c7bc641d0e893deee76f604924990964924924c84929f7872392f774840d2990884420696fb8392e9081bd9,0x231a8720221924d4390110fc03a25913c2172a9902e381c0e3c0451c190d66b00000d638000e0dc6e1c1b800430114fbe3a0a910dc00218080000068e07063,0x2e40011102e02230e4c646069181a46230e4360d]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5_6 := [[FX,II,KE,MB,OH],[FX,IG,II,KC,MB,OH],[AZ,FX,II,KC,MB,OH],[AZ,FX,II,KC,OH],[FV,IA,II,KC,MJ,OH],[FV,II,KA,MJ,OH],[FX,II,IK,KE,MJ,OH],[FX,IA,II,KE,MJ,OH],[FX,IA,II,KA,MJ,OH],[AT,FX,IA,II,KC,OH],[FX,II,KA,KE,MJ,OH],[H,FX,GS,KC,MJ,OH],[H,CT,FX,KC,MJ,OH],[H,FX,GS,KE,MJ,OH],[H,CT,FX,KE,MJ,OH],[AT,FX,II,KE,OH],[H,BF,II,KA,MJ,OH],[FX,GN,HM,KC,MJ,OH],[CY,FX,HM,KC,MJ,OH],[FX,HJ,HM,KC,MJ,OH],[FQ,GQ,HK,KM,NY],[FX,II,IR,NW,NY,OH],[M,FQ,FX,IR,NW,NY],[CS,FX,HV,MJ,NY,OH],[FX,II,IR,NW,NY,OB],[M,BB,FX,IR,NW,NY],[CS,FX,HV,MJ,NY,OB],[FU,GK,II,KC,MJ,NY],[CH,FU,II,KC,MJ,NY],[EF,EO,FU,KC,MJ,NY],[FU,HK,JI,KC,MJ,NY],[FU,GQ,JN,KC,MJ,NY],[EY,II,JI,KC,MJ,NY],[FU,II,JH,KC,MJ,NY],[FU,GI,GQ,KC,MJ,NY],[EH,FU,II,KC,MJ,NY],[FU,II,IR,NW,NY],[EO,FU,IR,KC,MJ,NY],[FU,II,JS,KC,MJ,NY],[ER,FU,II,KC,MJ,NY],[FU,II,IR,LC,MJ,NY],[FU,II,IR,KC,NH,NY],[EY,FU,II,IR,KC,NY],[EO,FU,IR,KC,NY],[FU,II,IR,JS,KC,NY],[ER,FU,II,IR,KC,NY],[FU,II,IR,LC,NY],[CS,FU,HK,LN,MJ,NY],[FU,GF,HK,KC,MJ,NY],[CS,FU,JN,KC,MJ,NY],[CS,EM,FU,KC,MJ,NY],[CS,FU,HK,LC,MJ,NY],[CS,FU,HV,MJ,NY],[FU,II,IU,KC,MJ,NY],[CS,FU,HT,KC,MJ,NY],[P,FU,HK,II,KC,MJ],[P,FU,HK,II,LN,MJ],[FU,II,JN,LN,MJ,NY],[FU,HK,JP,LN,MJ,NY],[CZ,FU,II,JN,MJ,NY],[CZ,EO,FU,MJ,NY],[DH,FU,II,KC,MJ,NY],[FU,HK,II,KC,KZ,NY],[EB,FU,II,KC,MJ,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l5_6 : LevelN true n56_T 5 n56_d5_6 :=
  levelStep_fast (nl := 197) (nx := n56_x4) (hintWords 512 56 [0x1b8dc000b9acd66e359248a632d127c4632d114720221927c439319688be2260e0c65a000002e1726130000020110884b2591000172492400000b85c9249,0xda9c36a0200040f8a7ee1c378900977c9e42ea80ba04278991002010d49e8743cc10e861321ba9e320054885c360e82a44ce8e82a44319307000371b8dc00,0xc8e3607e653c200402015fe10021c00804021c29c70a7c7f96021b010080402017947602010094e02539014ecd20004058e0d8054ea11c0e142a05029cba1b,0x2200048c6700c06220180c062311c980607115064bcfe77bbddfa0200900ba0d0083540a000bdd9af7203dc04f7]) n56_cfg n56_l4 n56_len4 rfl (by decide +kernel)
def n56_d5 : List (List Nat) := ((n56_d5_0 ++ (n56_d5_1 ++ n56_d5_2)) ++ ((n56_d5_3 ++ n56_d5_4) ++ (n56_d5_5 ++ n56_d5_6)))
theorem n56_l5 : LevelN true n56_T 5 n56_d5 := (LevelN_append (LevelN_append n56_l5_0 (LevelN_append n56_l5_1 n56_l5_2)) (LevelN_append (LevelN_append n56_l5_3 n56_l5_4) (LevelN_append n56_l5_5 n56_l5_6)))
def n56_x5 := toC16 n56_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len5 : 448 = n56_d5.length := by decide +kernel
def n56_d6_0 := [[II,KC,MJ,MT,OH],[II,KC,KT,MJ,OH],[BE,HK,II,KC,MJ,OH],[BE,HY,II,KC,MJ,OH],[E,BE,II,KC,MJ,OH],[BE,II,KC,MB,MJ,OH],[H,BE,II,KC,MJ,OH],[FQ,HK,II,IO,KC,MJ,NY],[II,KC,KM,MJ,OH],[II,KC,MJ,MZ,OH],[AA,GQ,II,KC,MJ,OH],[AA,CS,II,KC,MJ,OH],[AA,HK,II,KC,MJ,OH],[AA,HK,II,KC,OH],[AA,AJ,II,KC,OH],[AA,DJ,II,KC,MJ,OH],[AA,HY,II,KC,MJ,OH],[AA,II,KC,MJ,OH,OW],[E,AA,II,KC,MJ,OH],[AA,DQ,II,KC,MJ,OH],[AA,II,JZ,KC,MJ,OH],[F,AA,II,KC,MJ,OH],[AA,II,KC,MB,MJ,OH],[H,AA,II,KC,MJ,OH],[II,KC,LC,MJ,OH],[II,KC,MJ,NH,OH],[FU,GQ,II,KC,MJ,OH],[CS,FU,II,KC,MJ,OH],[FU,HK,II,KC,MJ,OH],[DJ,FU,II,KC,MJ,OH],[FU,HY,II,KC,MJ,OH],[FU,II,KC,MJ,OH,OW],[E,FU,II,KC,MJ,OH],[DQ,FU,II,KC,MJ,OH],[FU,II,JU,KC,MJ,OH],[FU,II,JZ,KC,MJ,OH],[F,FU,II,KC,MJ,OH],[FU,II,KC,MB,MJ,OH],[H,FU,II,KC,MJ,OH],[EF,FX,II,KC,MJ,OH],[FX,II,KC,MJ,OH,OT],[EJ,FX,II,KC,MJ,OH],[FX,GQ,HK,KC,MJ,OH],[E,FX,GQ,KC,MJ,OH],[BW,FX,GQ,II,MJ,OH],[FX,GQ,II,KC,MB,MJ,OH],[FX,GQ,II,KC,MJ,OH,PE],[H,FX,GQ,II,KC,MJ,OH],[AT,FX,GQ,II,KC,MJ,OH],[FX,II,KC,LH,MJ,OH],[FX,II,KC,LO,MJ,OH],[G,FX,II,KC,MJ,OH],[FX,II,KC,LR,MB,MJ,OH],[H,FX,II,KC,LR,MJ,OH],[BN,FX,II,KC,MB,MJ,OH],[H,BN,FX,II,KC,MJ,OH],[FX,II,KC,MX,OH],[FX,II,IR,KC,MJ,OH],[FX,II,IR,KC,OH],[FX,II,KC,MJ,OH,OL],[FX,II,IX,KC,MJ,OH],[CS,FX,HK,KC,MJ,OH],[E,CS,FX,KC,MJ,OH],[CS,FX,II,MJ,NW,OH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_0 : LevelN true n56_T 6 n56_d6_0 :=
  levelStep_fast (nl := 448) (nx := n56_x5) (hintZip n56_h 2236 (hintWords 32 102 [0x14affd73f817f583ffffe739ae4b92d739ae735cd735ce6b9cd7fffffffffeb5ad6b9cd7294a5f94a5294e739ae6b9ce539ca7394e72fffff94a5294a525ce6b,0x3eb056bf003ffffffffffea57fe007eb5fae735fff307d6b5fc00ffc0007eb5fae735fffffffea52c0b07ffffffe0ad41fffffff800b5fe739fd75affff90240,0x3f39ce7394e739ce73fffffffe52ffe739ce739cff301fe0ffeb5ffff2956b5affeb5fe739fd7f003f307d6b5fc15ffeb5afffffcd735ffe0f83fffca4b9fc0b,0x3fff816b07d7f58e52180195fdaa52e7f9b5ad5c960fada094a5297e52fca5f94bedfb7f36fe6dfb652ffffffffffffff297fff6b7f2fcbf39ce7f9ce539ce73,0xa52a4390c7290fff1c872183fff8fe318feb18db918e43fc87297d4392fff0001ff8160003e0f83e30025200d60003e05001300012003e0001abfffff,0x163c8c03f806007fe307ffff83e0f83e0fca5294a5297e52fc8129025207e40900120025204a40fffff07fff07fe0f83fff8fe3ffc7ff8e5297fe0ffc1ff83ff,0x32bffe40ffffff801f9024307c036832007c0b00000f8000ffc00ffc000024007c0a003e0003ff07fe000e521af395fffffa95fffc1f07c0300c60ffc7f1fc63,0xb5fdab02d6d5aff958e521ad7ffb560f817f6ad739ae4b07d6d07c000001f07c6004a401ac190001f02800f800007c00ffffffffffffd4afffff0007290d79,0x273fce739ce4318e4390ff21ca5f90c63fac636e463f8c03fc8631c87218c6390d791c863f807f90e5f1ca5f6ad6bfffed5ad73fcdb95fc6b94a4b1ad7f00172,0x14a6fe736b56d583eb6825294bf294a52fca52937edfce529ca5294a5fffff294a5294a5f6b7ffffff39ce7f9ce539ce739ce7f9ce739fe739cffffffffffe73,0x3e427c00faff96e7ebad54afc81207ffce71bc07ffc02dbf003eb0000a003e007e60003e4203ff0039500160001a0003e0001abfffff02d60f908bfaeab0032b,0x84f916401084003e0ffc802001f07fff01080003f5afd79cac8452bfffffff503e0f82a00001f5001207c00f9080e0160c800068000f8000e7fffffc15a83ff,0x1795ad60f816b5ca4b9fe6d5b560fada0ffc802014007c1f003e0f82a058320210000009f20084fffff22bffffc84f92a459324f914a2109c25484f93e4fb499,0x1f07eb5e4bf2e2a5207ffc07fe4f9164213e45b7f39909ff909ca908b27c8026724ffd6422d6dcafebaac84ffdab07c0b5adbf5cff36aa7307d6d02d755fc84,0x8a211a40109f5ad7f1ac7fffc6bf8c6b5fc8418c6a1cc791806d00c6a50c64a9084ffc84aca5ff909c27d642372427c80256a4a9095ad484fffffcaf2bfff9f,0x3fffa95f9cfffffe52fa953966bfffffffffffffffffffeb5fffffafff5ad6b58e521aa640673f013f30294b5341f2124420c9f24c84511442116021324fffea,0x17957d64f93eacad5ff908b57f95ffd5ff8ea35fc6d572bffffe422ff39adad5ad6b5e40a065799cffffffffffd4affffffffff52bfffce7ffcf3fffffffffff,0x14a213ff0007290e73fe6649ac000100a529406b40d5280a04e7f1fc8418c6318e631cb2398c601c80357d4d68c0318da30286a1ce7ffcb95fa972fc94df9395,0x140902aa0280a5280ae015204a4052c0a5000000173faa64f91aaf8c73f8fe40117302aa31fc03fae6057c932008af908d201aa9cc8419244592645100468084,0xa0280a1a8035280af814b029401fc0a50c00003e3f8c635fc6b1fc8418c6b58c7318fea1a8031c80357c7f1814350d6a1b46050d43956555ad6b5ca4b0280a,0x24afabea5296b5fc001ca435cc8b07d4a02940f914a0295ffa96a52940537e02124420e6422c8b0108a0115f5114423480213ea5a96b5afe3f8d6b1fd6307d4a,0x3ff5ffffffff9fffffffdb39fffffe7ff1ffe39cfffffd5ffabeafabff5295f5294007ff39fd4afffffffffff801f9e67f57fff0281f57d4afaa55]) (hintWords 1024 51 [0x137105394dc454e131115374a84a1292310136120484d445108424d1334c931114404a04006442108404c0404bc404b92d4b12b4a929100404a1274992549123,0x1455114310040508405043e4c0404f52f100404f5401013f4cc404f93d100404f449124404d93c4c52e1004b4ec454dc454d4461192c10441494461193a4cc45,0x14b1005c59d66101655916352962585601004057c405795d571495055b15459154595695956157101565555454d525455053d4e5354c52d4a524401014851d46,0x405ed7a0654e1001818440184405e578184400654d1001b5dc1b5d9755d1735c96606d5f579715c16f5b96d06d4c064190641b0654206d6c5ac401016a5a568,0x1866104a61556519845f57c5e5755b17459d615544110545104411297d1044160c4160841605805f9735ad605fd545117d5f9785c8415f5531284a50c4a1297c,0x19a664406601265c40101966559464c4010040100401006619840649916418f1004010040638551018d6305962c5919440101775694762989620531017661d59,0x1b56b19d1a594641b46cdb26a84a64c4a63c4a1284a6c59c101b06bdae06c1b6b5ac68d9b6adaa6a5a869c1910040699a5691a31018e689a16819f6799d6719b,0x64191bc6d9ae721aa65c1216440101c76d040719c5711c3709c16e9b370040198666fdbe100406f5bc65992129bb6e9b16b5a46784165441645b9129b86ddb6,0x1d716dd6109ce1084216c4266d5f1004210842108427545b10842751d374845114456695d74445741cf114457395c735cc11445665cb70dbd10040729c971dc2,0x1e7799d4761e5131e478c4c769e274dcf785e0114457646b780467484611846730461199e58446118461184677dd8119de11846775dc119db769d910842109d8,0x427e9f916df868d66100427ddf3108407d9f57d5a2595f47cd647c9f17b1f0685ef7b9ed7b1eb7a9a058c6311449115e97a0491004610040114401004276dcd,0x172021be001745e17a011785d1745c1745d1705d7d85d179ec1745d1745d11a0069167119f57c1ea119ff7e9fe7f5fc7ec421085c])) n56_cfg n56_l5 n56_len5 rfl (by decide +kernel)
def n56_d6_1 := [[CS,FX,II,KC,MB,MJ,OH],[CS,FX,II,KC,MJ,OH,PE],[H,CS,FX,II,KC,MJ,OH],[AT,CS,FX,II,KC,MJ,OH],[CL,HK,II,KC,MJ,OH],[FX,HK,II,KC,LN,MJ,OH],[FX,HK,II,LN,MJ,OH],[FX,II,LN,MJ,OH],[CZ,FX,HK,II,MJ,OH],[CZ,FX,II,MJ,OH],[FX,HJ,II,KC,MJ,OH],[FX,HK,II,KC,MJ,OH,OU],[FX,II,KC,MJ,OH,OU],[C,FX,II,KC,MJ,OH],[DW,FX,HK,II,KC,MJ,OH],[DW,FX,II,KC,MJ,OH],[FX,HK,HY,II,KC,MJ,OH],[FX,HK,KC,MJ,OH,OW],[E,FX,HK,II,KC,MJ,OH],[E,FX,HK,KC,MJ,OH],[FX,HK,II,KC,NW,OH],[BT,FX,HK,II,KC,OH],[FX,HK,II,KC,MJ,OH,PB],[BW,FX,HK,II,KC,MJ,OH],[FX,HK,II,KC,MB,OH],[AT,FX,HK,II,KC,OH],[FX,II,KC,MJ,NM,OH],[I,FX,II,KC,MJ,OH],[FX,II,KC,MJ,OH,OI],[FX,II,KC,MJ,MY,OH],[AJ,FX,HY,II,KC,MJ,OH],[E,AJ,FX,II,KC,MJ,OH],[AJ,BT,FX,II,KC,OH],[AJ,FX,II,KC,MB,OH],[FX,II,KC,MJ,OH,OM],[FX,II,IL,KC,MJ,OH],[E,DJ,FX,KC,MJ,OH],[E,FX,HY,II,KC,MJ,OH],[E,FX,HY,KC,MJ,OH],[FX,HY,II,KC,LQ,MJ,OH],[BM,FX,HY,II,KC,MJ,OH],[FX,HJ,HY,II,KC,MJ,OH],[FX,HY,II,KC,MJ,NP,OH],[AI,FX,HY,II,KC,MJ,OH],[DL,FX,HY,II,KC,MJ,OH],[DL,FX,II,KC,MJ,OH],[FX,HY,KC,MJ,OH,OW],[FX,HY,II,KC,MJ,NW,OH],[BT,FX,HY,II,KC,MJ,OH],[FX,HY,II,KC,MJ,OH,PB],[BW,FX,HY,II,KC,MJ,OH],[FX,HY,II,KC,MB,MJ,OH],[FX,HY,II,KC,MJ,OH,PE],[H,FX,HY,II,KC,MJ,OH],[AT,FX,HY,II,KC,MJ,OH],[FX,II,KB,MJ,OH],[BY,FX,II,MJ,OH],[FX,II,KC,MB,MJ,OH,OW],[AT,FX,II,KC,MJ,OH,OW],[FX,II,KC,MF,MJ,OH],[FX,II,KC,MF,OH],[AV,FX,II,KC,OH],[E,FW,II,KC,MJ,OH],[E,FX,II,KC,KD,MJ,OH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_1 : LevelN true n56_T 6 n56_d6_1 :=
  levelStep_fast (nl := 448) (nx := n56_x5) (hintZip n56_h 1566 (hintWords 32 102 [0x3eaffdb9e0c7fffc63183fff8fe318fff18dad18ea3ff3e300c7ffa86affff2e57e050012f8075e557907c0a013e407d40f9080fcb95faf3ff800a1d460f8f95,0x3e3ffc73ccf23ccc7ffffe3ffc79fce79ce7f9fb7236e73f1fe739cf3ffffff18ffff8c63fffff1fc631afe3f8ffff8fe31ffe368db91fc63f8feaaffebf8c7f,0x7ff8da30286a1fc7f1fffffffe3ffc6bfafff58feb5fc7ffffeb5ad6b1ad6b1afff5ad7f5fd7f1ffe318fff1fc631fc7fffc7f18c7f1fd63f8c7ffff23fffff,0x63ffc841916b21333213e468084528842109221144190841cc8458084a93fffa88a211a40109fffff518e4affc83ffd5cfffe3fffff18c6b58c7998c7f1ffe3,0x3ff57fff003fffffea52bfff8140fabea1d7ffffff22547ffa863ffffffffffffffff8c639106b9cd75afc04fc80a57d4d07c7f18fffffff51d54457084ffc84,0xfffffffffffad7ffae52ffff20481ffffffffffffffff52bfffffffffffffffffffd4afca5fffff2ad7fffa95f27ffffa875192a4e295faaa5257fea57d5f,0x632286318fff1d47fffc6018fff18fff5cfed5fc7f50e7f1abf51abff2106b9ab9f6affffffe358c63f8fffffc63f8fe318c0318d431fc0318fffffc63ffd5f,0x84192445926451004680845288400252912439ae6b000640294a5714050252fabffffc84ffffffca55e7ebca8c7ffd40a057f504be095463fffe318c1ff8c84,0x3fff8c9f94a52900921fff35cd7faffe0f9075af3955014094bf521144910841924426493211645fc80213e4fd6aa22884690042709594bf5910045548494bea,0xa6fc04248841907321164f80845008afa88a211a40109f57d5297fe00579ff82a0fd484fd7ff18ffffffff94800e03ff07eab58c7faabff27ff2faa44f93f2,0x3ffffff2fabf3ffd6b9ffe457ffff909ffffe42294421144003ea57feafabeafabea5280094bfffa95f18fff18c7220d739ac1f5014a07c8a5014affd5f5294a,0x3e4fabf51ffff1fc7f52bff9cff2fae7f510842109f27c9f203ffffc84213eafabe3fffe3ffc63ffd4420c6358e63f8c046806352863f8ff2fabf2ffc6397c7f,0x333ccf2a0281304e6a983e427d6422d6b5ac0422940503ea0280a52884f815f0294052c0a50000003f2fa8605495ffffff57d5ffa8751c943fabeb9fd4b02a6a,0x722106420fff18d7318d4018e401abeaf8fe30286a18fe30286a1fd52fffffaffff028151fffff83f5e7c0af909f0108a0280a528846814d0294000000c9093,0x14a27c84f808450140529442700af814a00000054849565595540502409495207c841fc84f8fff1808450d401a80a07d4a5109f00fe05286af814a0000007c84,0x57fff52c84fe480213ffffc84fffff213e4f93e4f93e4]) (hintWords 1024 51 [0x214175f884e128444517c7169d6d06c401005d120487e1d61141b100401001b8420f7ddd583a0d8320b8281910040171fc7ba09821fa81e06815ed809fb81203,0x5415054150541bc6f1bc6f87a1d114548721b170706a16f1820c19c541144210845114458685f17e19176181761717c5d1785d1745d1785d1745d1761612215,0x2271d2268961c84971838747e9d84cc771da247e5d75a4754c87588c7486e115c20d1d622886201d073161aa4c4581705c1521f114451504517054150546a568,0x42886348cc688a84586174104688ca318c042114458be27880451a8458506a6b1735ac4583c688a624116175c84a8ba2d8b22b8aa278a4746ad6a1d1341d228,0x481163711448120421745d10a2d88852114451484806c191204806c528ea398e2378b22b896238861f11a1d85446189ad5d56c11c6211d3518a1018a368d442,0x23a8c9fc76e1e1ba1a1ba161004812241064488e6317edda864491e5ae065361e4487641b122408fc408fa3d06e381144210a2e1e04806c481223c120191223b,0x24b6c17b1164a114455e84515c5712c4b102491244915c6115c579205715c57914785e64418a4712c739197890e421d84010245912431cc40100769084010040,0x4595a4e956461fdb24e07f1da549384a9524394e5294a218a44594650128451164f1147e93a21118465f47d4dc7d129b15f04592c621187b1ee4d930451164b,0x23212e6899e66996638c6206d8409966498e306d58095a531284598a6112a6012a501284593c4a1144a97e5e9765c12a5b96a598884a1165895e558806a1a97e,0x775de10463936337f9dc1066d1066c9ac4b1306312840114409a44511445114456e26a1166911445115b76044b1166910264])) n56_cfg n56_l5 n56_len5 rfl (by decide +kernel)
def n56_d6_2 := [[E,FX,II,KC,MJ,MK,OH],[E,FX,II,KC,MD,MJ,OH],[FX,II,KC,MD,MJ,OH],[E,DQ,FX,KC,MJ,OH],[E,FX,II,KC,MJ,NW,OH],[E,BT,FX,II,KC,MJ,OH],[E,BW,FX,II,KC,MJ,OH],[E,FX,II,KC,MB,MJ,OH],[E,AT,FX,II,KC,MJ,OH],[FX,HP,II,KC,MJ,OH],[DQ,FX,II,KC,MB,MJ,OH],[DQ,FX,II,KC,MJ,OH,PE],[H,DQ,FX,II,KC,MJ,OH],[AT,DQ,FX,II,KC,MJ,OH],[FX,II,KC,MJ,OH,PA],[CC,FX,II,KC,MJ,OH],[FX,HV,II,KC,MJ,OH],[FX,HV,KC,MJ,OH],[DO,FX,KC,MJ,OH],[FX,II,JZ,MJ,NW,OH],[FX,II,KC,MB,NW,OH],[FX,II,KC,MJ,NT,OH],[J,FX,II,KC,MJ,OH],[FX,II,KC,MJ,OH,OJ],[FX,II,KC,MJ,MU,OH],[AN,BW,FX,II,MJ,OH],[FX,GY,II,KC,MJ,OH],[FX,II,KC,MJ,OH,OK],[FX,II,KC,KP,MJ,OH],[BT,FX,II,KC,MB,OH],[AT,BT,FX,II,KC,OH],[BV,FX,II,KC,MJ,OH],[FX,II,JZ,MJ,OH,PB],[FX,II,JZ,KC,MB,MJ,OH],[FX,II,JZ,KC,MJ,OH,PE],[H,FX,II,JZ,KC,MJ,OH],[AT,FX,II,JZ,KC,MJ,OH],[FX,IE,II,KC,MJ,OH],[FX,II,KC,MB,MJ,OH,PB],[FX,II,KC,MI,MJ,OH],[FX,II,KC,ML,OH],[FX,II,KC,MC,MJ,OH],[FX,II,KC,MC,OH],[F,BW,FX,II,MJ,OH],[F,FX,II,KC,MB,MJ,OH],[F,AT,FX,II,KC,MJ,OH],[FX,IY,KC,MJ,OH],[FX,GT,II,KC,MJ,OH],[FX,GT,KC,MJ,OH],[FX,II,JV,KC,MJ,OH],[BW,FX,II,KC,MB,MJ,OH],[H,BW,FX,II,KC,MJ,OH],[AE,II,KC,MB,MJ,OH],[FX,II,KC,MB,MJ,NO,OH],[AL,FX,II,KC,MB,MJ,OH],[AL,FX,II,KC,MJ,OH],[FX,II,KC,MB,MJ,NV,OH],[AO,FX,II,KC,MB,MJ,OH],[H,FX,II,KC,MB,OH],[FX,II,KC,MB,OH,PE],[FX,IG,II,KC,MJ,OH],[H,FV,II,KC,MJ,OH],[H,FX,II,IK,KC,MJ,OH],[H,FX,IA,II,KC,MJ,OH]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_2 : LevelN true n56_T 6 n56_d6_2 :=
  levelStep_fast (nl := 448) (nx := n56_x5) (hintZip n56_h 1637 (hintWords 32 102 [0x143afd6327c8afffff57c9327e4b9fd7f2109f57d4457d5f5108427d442124420c841fc6b98fe31fc03fffff18c7f1814350ffffabff51092ffd5fffd43213f5,0x1fffc0af9140ffc1f02875182a3f8c7ffa860f908318d6b18f3318e4400d5ff8c031fd4368c0a1a87fffd4af909faffeaffd4427f95ffd4af909f5ffff27d5f,0x273cb6529cff9fe54d68159500635ad6bfad7ffad6b18c7220d7324bfff8140ffc0a52d4d07c849108320e6422c8b0109f5114423480213eb5afff97c0a00e5f,0xa901409814002800acab2fd733fcfff9ca7ffffffaca55ffe799ff3fcfdb9fca52967f39ce7ffb739fe6bfcffffffeb2957fffce7fffc84f8e52183e3ccf2a,0x2529cc8494bffffc631ac6bffffffffffffff297ffff909ffad739e56358d79cff3ffffff5b673fad6b956559fe7f9ca7f5280a6815204a4054c13981405014a,0x8458084ffc8a228846900424a4b5d49221093210846933294e6420c845c884590999909f2008d0108a510939ca522487398c93583e0fd7f9cb5b957fe056540,0x27f213e3900609cd431e5adcce6a0280b6fd6b58c79ffff99cc849cfeb5af2b94a52992435ae6b20d6bffc1f07d7c52d40537809496b2124420e4424c8459164,0x7ff8c8418c8b18fe3f8c6318c631c8839cff99926bfffff07c1fcb5b956540535a09cc842488459064210732117320084f93ea2288469004237339fffff8c73,0x2591fdabe5484f93e459264f90842356b5fc6358c7f1afe31ad79210631ad631cc64f8c036806352863fffff21252fffff18d6bffeb5aca5fafc6358c7f1ffe3,0x26394c7f18fe01e5a318fe30286a1ce6427ebc6af3f213ff9cc042287290c139a884cb5b99cd40503fffcb955e473ccbff5b7ffe5579ffd6427d7fe57ebc8ea3,0x722106420d6b18d7318fff18fe01afe3f8d6b1ac63f8c0a1a86b5c884afd6422d6b9497f213f5aca55aad6b5ad642716b94a525ad6b5ad6b5ad642488419083,0x2609cc0a0000a013ff5b7f2fd7ff6ac75ff2a4235645e7339908427fe4f9084fe49f2106b211635ac7f213e3ffc6b5ad6b5909f58feb5ac6b5ad6b5ad6b5fc84,0x33fcfe739cfff6e73fcfffffffffffe73fac8458e521809354e796b7339ff3fca9ad02b2a07ffffcff3fcfffccfe0501405280a501530294a5014d029a05280a,0x143afffffd7eb9fd7ffae6d58ea39ac7ffd7ff18c639ac8418c721933318c7f00f2d68f231ce6368c0a1a87fffff3fcff3fcfffffffffffff9cff9fe7edcfdb9,0x8427fe4f908418c7f58ff3e549f58c63fd5b9fffff18ffffffffffea424872011739ac630294018c7ffd480a8fe318c0a18fe3a8c631fc7f68fe31fc03fc863,0x1ffffff2100a20c8421063ffc84193ff211bf213e401155257e424a5ff808450e521ae7359095e4a5faa80a0109f27c92f909f21084fd7f520c8418fff21143,0x1fffc84]) (hintWords 1024 51 [0x2341044b99a39884419a1e07744118c458e2759d04118e739ca37800419c66e18e70610459bc469626e91c737fddf201b912d3a20236884419ac808d2351044b,0x421085b16e7c114459c84596e011085d174429ee59178421086b6fc409e8451004010040114409c2769e4746f4459e260986776f2761166f1d1bb614459c23a,0x2869663b18c63126851268312449a08499f28488a02124491904b1244912453a0e81114531145d174531ec7b1ee8210a8110842a027f9fa7d8045b16c4210842,0x45a4045704451b8721b86ea286e1b86ea3e8e1b86ea34491904912449a24539d65f9223ca325da2e5ea2a899d045a225d1ac541145411445114451144511687,0x6aa6445a5c4ba55c7102961ac45a4697114451144571a98a5c45114457158a12e96114451004012e95114458fa9314e90a5045a4dc31004ca484ca0dc214e91,0x29ea6840100401029f1029e1184611846745dd11446a74401029c1184611846118461184611846115dd1164f114401024011846118461029b1029a1a86a1146a,0x4c18ea7a920679040a9aa5126a412c404f481a8c49a8aa11244912e8da127794204788737218b1cd3c1cea01cc7312c4ba844ba805912c40a7e9b10063a4849,0x2a2aaeaaa9c76116a91d840102a8])) n56_cfg n56_l5 n56_len5 rfl (by decide +kernel)
def n56_d6_3 := [[FX,IA,II,KC,MJ,OH],[H,FX,II,KC,KE,MJ,OH],[H,FX,II,KE,MJ,OH],[FX,II,KE,MJ,OH],[H,FX,II,KA,KC,MJ,OH],[H,FX,II,KA,MJ,OH],[FX,II,KA,MJ,OH],[H,AT,FX,II,KC,OH],[FX,IN,KC,MJ,OH],[FX,HM,II,KC,MJ,OH],[FX,HM,KC,MJ,OH],[FQ,GQ,II,KM,MJ,NY],[FQ,HK,II,KC,KM,NY],[FQ,HA,II,KC,MJ,NY],[AA,FQ,GQ,HK,KC,NY],[CX,FQ,II,KC,MJ,NY],[AA,FQ,II,IR,KC,NY],[AA,CS,FQ,HK,KC,NY],[AA,CZ,FQ,II,MJ,NY],[AA,FQ,HK,II,LN,NY],[AA,CZ,FQ,HK,II,NY],[CL,FQ,GQ,HK,KC,MJ,NY],[FQ,FX,GQ,HK,LN,MJ,NY],[FQ,FX,II,IR,NW,NY],[CI,FQ,II,IR,KC,NY],[CL,CS,FQ,HK,KC,MJ,NY],[CS,FQ,FX,HK,LN,MJ,NY],[CS,FQ,FX,HV,MJ,NY],[CL,CZ,FQ,II,MJ,NY],[FQ,FX,HK,HV,LN,MJ,NY],[BB,FX,II,IR,NW,NY],[BB,CS,FX,HK,LN,MJ,NY],[BB,CS,FX,HV,MJ,NY],[FX,GQ,HK,KM,LU,NY],[EF,FU,II,KC,MJ,NY],[FX,HK,LN,LU,MJ,NY,ON],[R,FX,GQ,HK,LN,MJ,NY],[FU,GQ,HK,KC,MJ,NY],[FU,II,JI,KC,MJ,NY],[EO,FU,GQ,KC,MJ,NY],[FU,GQ,II,KC,MJ,NH,NY],[EY,FU,GQ,II,KC,MJ,NY],[FU,II,KC,LH,MJ,NY],[Q,FU,II,KC,MJ],[FU,II,KC,MX,NY],[M,FX,IR,LU,NW,NY],[FX,II,IR,LU,NW,NY,OS],[FX,II,IR,NW,NY,PC],[R,FX,II,IR,NW,NY],[FU,II,IR,KC,MJ,NY],[M,FX,IR,KC,LU,OS],[FU,II,IR,KC,NY],[FX,HK,LN,LU,MJ,NY,OE],[FX,HK,KC,LU,MJ,OE,OP],[FX,GE,HK,KC,LU,MJ,NY],[CS,FX,LN,LU,MJ,NY,OP],[K,CS,FX,LN,LU,MJ,NY],[CS,FX,HK,LN,MJ,NY,PC],[R,CS,FX,HK,LN,MJ,NY],[CW,FX,HK,KC,LU,MJ,NY],[CS,FU,HK,KC,MJ,NY],[CS,FX,HV,LU,MJ,NY,OQ],[CS,FX,HV,MJ,NY,PC],[R,CS,FX,HV,MJ,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_3 : LevelN true n56_T 6 n56_d6_3 :=
  levelStep_fast (nl := 448) (nx := n56_x5) (hintZip n56_h 1250 (hintWords 32 102 [0x3339e739c908dc8db9ce4799ce73ce739c906427fe420c7ff909f1917f27c9f235a42672427fffaffff5fc84fe7ff210630108a1c8035ce6b213fffffff50140,0x8b1ad63f909f1ffe35ad6b5ac84fac7f5ad635ad6b5ad6b5ac832108418fff21064cfc9f27c9ff908b5909fff2a4f927f5ffe427c7321323ccc7f213e3ffc79,0x252af252fd6b5ad54de015550255957ffffeb29540a0280a9014a0280a5280ae015204a4057c0a501400014027c84fd483ad65221084ffc9f2109fa93e420d64,0x3ffffffffffe7fffe007ffffffffffcff95655ffffffd655957ffffeb2957ffffeb5ad795aca52956bfad6b5af2b5ad7f5fffffaca55ffffff9083192435ce6b,0x3fff800000000ffc000000007c0007c00f801ffffe007fffffffffffffffffff94bffffffffffff83fffffffffc3fffc00fffffffffff97fffffffffffffffff,0x7fffffffffe3f8fe318fff18c631ffe3f8fffffc631ffe318c631ffff1fc23f9fff003ff00000003ff07c00003e5000031fc0018c7ff8c6318c63f801f18063,0x3fffb7fffffffffc21ffffffffedfffedfc4031fc0018c7ff8c6318c63f801f1806338ffffffffffc6318fff18c631fc7fffe3ffffe3ffc631ffe318c63ffc7f,0x2e087ffffc3f0ffeb5ffe10afffffc84f842bffc0100020ffc1ff97fff8008ffffffffffffc3f0ffe1f9fffffffff8c7ffb5ffffc63ffc6318ffff8c611ffff,0x14d001a0681ae6fd810ff81607e1f87ff0803f68401087ff0843f0842e085815109ffffff003ebffc00004015ffff6fdab584210ffe1fb0210fc21f843f0b021,0x1606018c07c18601805a940e7c1807c0b07c000001f77dc06018c07c0e6340d0381f0000007c9f27c9f23080201a45289f213e007feef87ff73beb000010058e,0x3fffffebfffebf909f003ebfffff0fd80601800802affc1f07fff07c1f67c7ffffff1fc631fffffad7fffffffffffffc5ff885f17fff17c5fc7fffffd7f5ffff,0x3fffffe007feeffd5f003ffffd9f67f1f6043f633ff47fff47fff5fd7ffffff5ffff583ec60180601606018a503ff07d60ffc1f07c1f001800244217fe21085f,0x3ffffc216fc3f08421f85bff843ff87ff]) (hintWords 1024 51 [0x2aca98531144514c537298dacc82ab6ab116a820d4020aad132b21aea39e2621ac6bac6b010040a8eadaaaa9abeae1004010049ab463ab2a21d9c9630764fc76,0x3e214340d0360d4350d0340d8365043621084210841029910294a3e288d267adab510040ad040a3a798d26794e091004079c74100401144011440a4c40ac86e,0x4f06c260988b2143e2143b0ec350d4342108456c8b21084210842204f2208813c4f13c4fadc4f2144f2144f2283521c875088706c1b2241b06c360d83e0fab7,0x1a23c952548f5a09524c9423c8f24c2606d66248910983e13c8e58c8e0ec4f23c8f239622383b0d4340981b098300d4352348d57c312348d234262342613eb7,0x1a0681b069f828df7239ef2383b13eb90681a2881a2844f13decae01a0d01b759d5098992309923d6f2642624c1b260852141c0701b06c9706c965b41c13c4f,0x263841f3842609826adca70981a068bdaf41a28c98af01a068a2282bb0981b84c992320c2641b250940f885068a123c8f0689a26a01ae89a2689a0681a0d034,0xfd3dec3afec63f440b0046406c53dc3bafcfd3f6c43dcf8b044e6604eb0ca729c9b3dc9b3f44266c1b06ec2b04fa1384e666c03e03b0ecf73debfaf8e129c1f,0x1b29c1d280a0074a0280a7280a0b1ca006c5d1741d074f4af2b90681d3f43b3f43b0ec3b0ecad3f4fd3f43b3f4ad3dcf73dcf70ec3b0ecf70ec3b3dd033dd03,0x3b0ec3b0ec3b138a7b1ca70eda10ec4eb44a7b42cfb388e2383b0ec3b0eca713ac7334a70ec3b1384e3dcf73343b682cdb304eb2ecab26c83ec1d0741d384a0,0x1d074fa3e89a076d71745d280a03d8a726ccd29c3b0ec9b3dcf7b49a3432d6b56d40ecfd3f50bb4c28412d240c280743b])) n56_cfg n56_l5 n56_len5 rfl (by decide +kernel)
def n56_d6_4 := [[CS,FU,II,MJ,NW,NY],[FU,GF,II,KC,MJ,NY],[CS,EO,FU,KC,MJ,NY],[CS,FU,II,LC,MJ,NY],[CS,FU,II,KC,MJ,NH,NY],[CS,EY,FU,II,KC,MJ,NY],[P,FX,HK,II,KC,MJ,PC],[FU,HK,II,KC,LN,MJ,NY],[FX,HV,LN,LU,MJ,NY,OP],[P,FX,II,LN,LU,MJ,OP],[FX,II,LJ,LN,LU,MJ,NY],[FX,HK,LN,LU,MJ,NY,OQ],[R,FX,HK,HV,LN,MJ,NY],[FX,HK,LK,LN,LU,MJ,NY],[FX,HK,LI,LN,LU,MJ,NY],[P,FX,HK,II,LN,MJ,PC],[FU,HK,II,LN,MJ,NY],[FU,II,LN,MJ,NY],[FX,HK,KC,LU,MJ,NY,OO],[FX,GY,KC,LU,MJ,NY,OP],[M,CZ,FX,LU,MJ,OP],[CZ,FU,HK,II,MJ,NY],[CZ,FU,II,MJ,NY],[M,FX,HK,KC,LU,NW,OP],[FX,GR,KC,LU,MJ,NY,OP],[FU,HK,II,KC,NW,NY],[BT,FU,HK,II,KC,MJ,NY],[BT,FU,HK,II,KC,NY],[FU,HK,II,JN,KC,MJ,NY],[FU,II,JN,KC,MJ,NY],[EM,FU,II,KC,MJ,NY],[FU,HK,JP,KC,MJ,NY],[EO,FU,HK,KC,MJ,NY],[FU,HK,II,KC,LC,MJ,NY],[FU,II,KC,MJ,NZ],[AJ,BT,FU,II,KC,NY],[FU,GJ,II,KC,MJ,NY],[DJ,EO,FU,KC,MJ,NY],[FU,II,KC,LA,MJ,NY],[FU,II,JU,LC,MJ,NY],[FU,HV,II,KC,MJ,NY],[FU,HV,KC,MJ,NY],[DO,FU,KC,MJ,NY],[U,FU,II,KC,MJ],[FU,GY,II,KC,MJ,NY],[FU,II,JM,KC,MJ,NY],[FU,II,JM,KC,NY],[AM,FU,II,KC,NY],[FU,GI,II,KC,MJ,NY],[FU,HH,II,KC,MJ,NY],[FU,II,KC,KZ,MJ,NY],[FU,HT,II,KC,MJ,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l6_4 : LevelN true n56_T 6 n56_d6_4 :=
  levelStep_fast (nl := 448) (nx := n56_x5) (hintZip n56_h 1151 (hintWords 32 102 [0xb0001ff800070000003ed00000f801ff8401003ff0000108000003ea2101f07c0107c010002007fe058000001df5affff87ee0ffffffdad737eeffffffffff,0x3ee0ffe1fffff0fc21f87e1f87e1f87ff0843ffffe1f85bf0ffffffffff84c1ffc1fffd81f857f087fffadc0fff1f0700b703fff83e0fffeef801ff8401003ff,0x3ff0fd7f5ffebffd615fc3f5fd61f843f0fc3f0fc210fffff87e1ffc3fffc2e0ffe20fc5f08421ffffffb9df77feefbbe1f87e1f85df0fdc1ce7edffdbffb5df,0x3e1087ffffd7ffaff8fffffffffff801f5818cf801fc7fe16040c0fffffffecf801fffffffffebffd7ffffe007fff4fffffffe1ffc3f0fc2b5fffffffffffc3f,0x210e021607fffb31f67d8cf801ffffff6715c00021003e1e7000f9081007eb085df08421e054427c0007d8cfafff5ffe00803ce7ffce0380084210302cffc1f,0x7ffffffe00001fc2d7fc7f1f213ff213f8fff1f21038f87f80fc3f0d6a4e13f8fff1cfff81ffc38ffd81ffc3f0ffffffc01ffc210f38000401087e10fc3f,0x21cb42d68420687ffffddf0017fffdab5800a213ff07dc0ffd600802bfffedfb56b5ac00f83e007c00087e00000007d4420020f8160f802000400ffc1c07c00,0x3e0c03e0703e0601806300cf8180f8000003fffffeefbbfffbbe1f8701f87ee0bbe1ce7edfff1ffe1dffb82d687e1f8701f87ee087e10fc840803f0802177c21,0x19f0040157380e0020e003ff843ff9081f8401007e10872d0b420687fffbb1ffe1dffbb1ffe1dffb9ad6b7e4f91c4f93e4f93ed26724fffffffffffffee5280d,0xc5281cf83e0f8000003fffe3ffc7f1fc300c07c1fc03ffffffffffffffc0c03180603ec0300c5281ff83e0f83e0f8000003fffffffffea427c005ffeb0300c,0x3810703ffd484ffffff83ff5ffe0080396b5ab07c01ffc210fc2a2103f0fc20085df08421cb42d083e10841fa908008560f80200040000000003ffffc0c0300c,0x1f87ff0a8840803f0fd610bbe108435e0001]) (hintWords 1024 51 [0x10f3dadab56cdb2ad9102d83f6cc3f4cd422d63dd8e422d1b2d010eed53deceb22d3b28fd3dd9f0eca1284a0282d7280a0334a0174a0282c7334a0280a03dcf7,0xa13dcf7280a0280a0280f70d8364490340cf73dca0282db070a029c1c40ed22841c2804e3e07169c1b06eddb710fb6cef0981a098280a2da0eca729ca7b48f8,0x4e1391144511139a91389419ccd33467b7d113e11144c4e1384e1384e4444e138f833494265111c1a8180603e067b78f83e09b3e09926510284360d8a13dcf7,0x192208829ca73e0a72b44806c1b29c1b06ca729ca729ca729c4e3dca729ca729c88220a729ca7280a029ca73e04e3e0a73f4fd1201b06c1b440941384e25111,0x11b46c373f4fd42d0b46d1bb84a7b5ae03dc4e3dc4006c1bb7d01468fd26c1b06c3b3f4fd26cf8464f8b7519b543b138f70ecfd064f73ded4b09a6462deb71a5,0xfdb5cf70ecfd3dcfd3f4f73dc4e138401383b3dcfd3f4f7138401390b0ecfd479013e0fd3ddaf0ecf815c61184ad3f4fd470a72b4fd0ec370dcfd3f51b46cfd,0xf73dcfd3f4f73dc4e3f4f70d8360d8fd0ecfd0ecf70ecf70ecf73f4f70ecfd3dcfd3dcfd0d8fd26cf73dcf73f4f726c363f6d73dc360d90c3f4fd3dcf726c36,0x3b0ecfd0ecfd3f4fd3f4fd0ec3b0ec3b0ec3b0ec3b3e01b06cf83e0190ec1b06c190643b0ec3b0ec1b3e01b3e03b3dcf73e0363e0f70ec4e3dcf73f4f73f4fd,0xdcfdb64fd138f70d8360ecf73dcf73dcfd3dd0bb844e0d8f83dee23f4f713ac53dc3b0ec3b0ec3b18461])) n56_cfg n56_l5 n56_len5 rfl (by decide +kernel)
def n56_d6 : List (List Nat) := ((n56_d6_0 ++ n56_d6_1) ++ (n56_d6_2 ++ (n56_d6_3 ++ n56_d6_4)))
theorem n56_l6 : LevelN true n56_T 6 n56_d6 := (LevelN_append (LevelN_append n56_l6_0 n56_l6_1) (LevelN_append n56_l6_2 (LevelN_append n56_l6_3 n56_l6_4)))
def n56_x6 := toC16 n56_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len6 : 308 = n56_d6.length := by decide +kernel
def n56_d7_0 := [[FX,HK,II,LN,LU,MJ,NY],[FX,HV,KC,LU,MJ,NY],[EC,FX,II,KC,LU,MJ,NY],[FX,HF,HK,KC,LU,MJ,NY],[FQ,II,KC,MJ,MT,NY],[FX,HQ,II,KC,LU,MJ,NY],[BE,II,KC,MJ,OH],[BE,FQ,HK,II,KC,MJ,NY],[FX,HK,II,IO,KC,LU,MJ,NY],[AA,II,KC,MJ,OH],[FU,II,KC,MJ,OH],[FX,GQ,II,KC,MJ,OH],[FX,II,KC,LR,MJ,OH],[BN,FX,II,KC,MJ,OH],[CS,FX,II,KC,MJ,OH],[FX,HK,II,KC,MJ,OH],[FX,II,KC,MJ,NQ,OH],[AJ,FX,II,KC,MJ,OH],[DJ,FX,II,KC,MJ,OH],[FX,HY,II,KC,MJ,OH],[FX,II,KC,MJ,OH,OW],[E,FX,II,KC,MJ,OH],[DQ,FX,II,KC,MJ,OH],[FX,II,JU,KC,MJ,OH],[FX,II,KC,MJ,NW,OH],[AN,FX,II,KC,MJ,OH],[BT,FX,II,KC,MJ,OH],[FX,II,JZ,KC,MJ,OH],[FX,II,KC,MJ,OH,PB],[F,FX,II,KC,MJ,OH],[BW,FX,II,KC,MJ,OH],[FX,II,KC,MB,MJ,OH],[FX,II,KC,MJ,OH,PE],[H,FX,II,KC,MJ,OH],[AT,FX,II,KC,MJ,OH],[FQ,II,KC,KM,MJ,NY],[AA,FQ,GQ,II,KC,MJ,NY],[AA,CS,FQ,II,KC,MJ,NY],[AA,FQ,HK,II,KC,MJ,NY],[AA,FQ,HK,II,KC,NY],[AA,AJ,FQ,II,KC,NY],[AA,DJ,FQ,II,KC,MJ,NY],[EF,FQ,FX,II,KC,MJ,NY],[FQ,FX,GQ,HK,KC,MJ,NY],[FQ,FX,II,KC,LH,MJ,NY],[FQ,FX,II,KC,MX,NY],[FQ,FX,II,IR,KC,MJ,NY],[FQ,FX,II,IR,KC,NY],[CS,FQ,FX,HK,KC,MJ,NY],[CS,FQ,FX,II,MJ,NW,NY],[CL,FQ,HK,II,KC,MJ,NY],[FQ,FX,HK,II,KC,LN,MJ,NY],[FQ,FX,HK,II,LN,MJ,NY],[FQ,FX,II,LN,MJ,NY],[CZ,FQ,FX,HK,II,MJ,NY],[CZ,FQ,FX,II,MJ,NY],[FQ,FX,HK,II,KC,NW,NY],[BT,FQ,FX,HK,II,KC,NY],[AJ,BT,FQ,FX,II,KC,NY],[FQ,FX,HV,II,KC,MJ,NY],[FQ,FX,HV,KC,MJ,NY],[DO,FQ,FX,KC,MJ,NY],[FQ,FX,GY,II,KC,MJ,NY],[BB,EF,FX,II,KC,MJ,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l7_0 : LevelN true n56_T 7 n56_d7_0 :=
  levelStep_fast (nl := 308) (nx := n56_x6) (hintZip n56_h 4193 (hintWords 32 102 [0x4812041b39c170501118c6308c61182137c3608822084210fcc13183f7fde24205f7842f798c6305ff08c22f87e10883f0fc3f0882108427d0421f88230b7e1,0x3ffffffffffe7ffcfffffffff3ffe7ffffffffffcfff9f9ffff8117c3f10421084c10fc21104a1084c108041f8023f8801080692104109021214461044208040,0x3fffffffffd739afeb9aff35fe7f5cfff9ae6b9dc22f86e111c29210220882408487384260842100827080a1fffffffffffffffffcff3fffffffffffffffffff,0x1bfff65decbfd937f2fb65d97640104253e81ffffff04620fffffffc0039ffffffe78c79cfff9fff3fc0701ffffe0f80a5ffcfff80ff3803ffffff9ae6b9ae6b,0x16b52d5f5abeb5a96a5ad6a5a94a5295d5ad7f5a94b5f3fcfb7edfb78dffffffff9cffdadfffbde75bfe35bf6fdadeb7ad97e5f6fdbf6ca5ffffffffe52fffed,0xa0280a0294a0280a9ad4a5280a6814d02940501405014054c1398000003fffffeb5ad6b5ad6b57fff57feafabff5296b5a95f5ad7f5ad7f5ad755ad6a52b2b,0x26b57d5f57d5f5a94a9ad795654dca9b9cab2a9ce735a94a57f399ff399ff399d7399a9535ad79caa6a5667ffffea07d4a07d4a0554a07d535cd73faf335ab33,0x3eb5ad6b5afeb583ea5014a0281f52d4a5014a5280af815f0294052c0a50000003ea503ea503ff52940fd54a5016a52940ea940503ea50140fffffccd73fae6b,0x1fa8ebf1ffffffc75fd46afffeafa875ad54afabeaffffff8ffff8d4a1fd7ffe47fcffeb1d6b5fab8aff07fffebf57c6aff3eafa94a5287dfb79ffa94d1ffff,0x2b252a4bae659aae5fad6b55494aac940fa940faa559555597ffffe54a0280b55652a81405294050152aa9405014a5015c0280a0280a02a409480af814a00000,0x14000000fa943fa943fa86b528795286a503aa50143fa94050eb2acbf5ffffffd6559555f57eaa52a55aabeafd555572aafcab294ab557eb55554a52bf5acbf5,0x3eafa94affebfaffff5ff3fcfd7ffffff57d5ffabfffabeafffeafa94a5294dfa94dfd4751fffff8eb5183ea501555294050d40503ea5280af807f0294357c0a,0x9ffab2a51144fa96af909ffffff5280a0289f52940503ea50140fabea50144513aa5014a213e057c0a5015f0294000000fffffffffffffff52bfffa94afabea,0x9ff909fffffffa94a27fff57d5fffd5f57fff5109ffabfffabeafffeafa94a52944ffea4affe45ff24cfd64ffffd6ffea27d5f5348af93eaaa944513eafabe4,0x16b5ad6a1f56b5fd6a5ac6b5ad7ffffffffffffffff529405280a0280a0294a02be057c0a5015f0294000000fa95f528155280b528195280a5014050140503e4,0x3eb9e66bcaf2b6e54bfcf33fcd53ce57294a595ce739ad795e6a3a8d6b5ad635aeab5fd6b1fd6b1e5635ad7ffffe3ad46b5ad6a1fd6a5ac6b5ad7f58feb5ac6b,0x2525ad6b5ad6b5ad7f5ae5f5ae595c96b5fd6a9296b9756b5aa5f52d6b9667fce67fcd65597eab5cb335cfebce6799ae555afffffff95673354ff9fe6b594bf5,0x3e35ce6bcaf2b6e46dce5635ce739ad795e7f9c8ff9c8d6b1e733fe54356723ee73950feacaf2395655fad6b5aeab5ae4b5fffffd652aad6bfad6b5ad7c5ae52,0x16b5afeb5e56bfad6baad6b5ad7fffffffffebfad6b5a97f5a96b5ad6b5fd6bfad6b5ad6b5ad6a5f56b5fd6a5ad6b5ad7fa8ebf1cd735d56bccd63fffff1feb5,0x16a27d4b5ac8b592b9c9324fe7e427f399e66b27d6b9ae6b56724513f9f909ffffff5ce6bfe54bc9144ee739cac846e56dce5795ce739ad795e7ffffd6b5afeb,0x3ffce553fab39ccf39faa7352ff99cfe427feb5ac8b5ad6b5fc84ffffffad6b5ad6427d6bfad6b5ad6b5ad6b5ad79593ff5ad64fd56b5916b5fd6a2296b2756b,0x3ffaf2bfe0ff5fd46a1f7ede7feaab475ff3f5e5795e7fffffd6bccd6b9fd799affffffffffd799cfebcaf2b6e56dce5795ce739ad795e56b5ff399d7399e733,0x144fd7e427eb2957ffffff5556a4513b5ad6b521395aca52956bfad6b5ad6b5ad7e3fd6b5ad7ff1ffffffc75fd4791aff9fac7ffffe3fd6bf1a87ffabff1ffff,0x3e3ad47ffffffa909fe0ff5fd475ff3f5e5795e56a4ffc7f5fff927f3ffac9ffa88affc9d6ff8a27d5fab495f92b59565527eb5cd564c9175f909faca55556a4,0x3ffffff595655fffffad652fd7ffffeb5ad795aca52956bfad6b5ad6b5fd6b5ac975ccb355cbffad552faab5acab5faa52557b594bf5ad49f1fc84f8eb51fc84,0x3ff6b5a7f9c1f3b401ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdbffb7ffffffffffedffffffb7edffeb5acab5,0x3e0003ff01c000001ff800000000f83e0f8c00ffc033800018003f80a007c000001f003e0003ffffffff80e707cff38fff1800f3fffffffffffce3f8fff294ff,0x3ff1fc7f1fc03f807f18fe31fc1f07fe0ffc00000052946000fe3f8c7ff8fff1fc7f183fff8fe318fe718daf18fe318fff18c6318c6318c7ff8ffff947f08fff,0x3e0f83e0fffff07ffcf83e0f8000003fffffffffffff83ffe7c1f07c1ff83ff07c00f80000001ff83ff07ffff83fff83ff07c1fffc7f1ffe3ffc7fffffff8fff,0x3fff84271ffff19fe319ce31ffe318ce3f908318ca3f8de300da018ca518c83193e01806307c63ffc6318c7f1fc7f18ce378c0318c63f806007c63f8c1ffffe0,0x2b01f2106318c63f8c7f78fe31807f00cbf2fda300c6368c051947ff8c7ff8c641906328fffffca5ffffffffffffca5ffdf1fffffffffffffffffffffffff,0x6028ca33946d180a328c63ffc6318c6318c8320c651fe3f89ce739fff380a02941f044a0280a5280bf017e0ffc05380a50000007bfe07ffef0220f80e038000,0x1f29405014051940329405f80a7014a01fc0528c00003dff0ffff786738fc718c631f80328065603e3f8c633fc671fc8418c6738c7f18fe5194031fc032fc7f,0x3ffffdfffffffffffffffdefffde7fbfffbfff1ffe3ffffffffffffc00ffdfff97fff80a0f97e5fffffffffff9585f97f1f97e5f94a52fce739fe3f8ce71fce3,0x3e3f8c7ff8da36bc7f18c7ff8c6318c630847f1fcb1ffcff18fff2ffed7fc7fffc63183fff8fe318fff18dad18e2318fff18c6318c7fffc6018fff28ca119fff,0x3ff78fffffc7f1fdff78dff1fffff8fff1bffffbdeffbfff78daf7fc7ffffff7fffffb7ed1ffed68c6318de3f8fe3f8dee78ffff8c63fffff1fc6319fe3f8fff,0x3e71fce7f8ffffffdff0ffff786318c7ef0fdf19fc739ce738ce738cfff9ce7f9fe719ce3ffc631ffe3f8c63f8ffff8fe318fe3f9c7f18c7ff8c6318c630847f,0x3fff9c631fc7ffffe318c7ff8c6318fe3f8c6300c6328c7f00c6318fff2fc00ffffffffe73ffe7fffffffc1f07ffffffffffffffffe3f8ffffffff1ffe33fcff,0x3edfb7ef73fffffe3ffc7fffffffffc84f8fff183e37fde5ffdffffffffbfef2b5a02bca06b7ff6b7edfb48d2043ffffffffffffffffffc00e03ff01ce31fe3f,0x1107c1f07c05600a0280a5017e0283e02800500000003f1fc7ffffffffffffffe3ffc7fffbfff7fdfffbffffffefffffffffed7bfef6fdbfffdadfc7ff8ffff,0x25ffc01000202941ff8c7f0fc3ff8c7fffc84f8fe0183ff28c6ffb5fff9405035bffb5ad691a4087f1fc7fffffffffca5017e02fc1ff80bf07fe0fffe0fffff,0x1cfff843ffffe1]) (hintWords 1024 51 [0x360d4350d4350d4350d4350d0340dc360dc3748c370dc360d4350d4350d4350d4350d4340d0320cc3207c310c0260b82807826098260981f0781e0741c06c1a,0x12a0f4404a4404a04549c454984510040495240fc3f48c120fc1f0d4350d4350ec350d4350d4350d0340d0340d0340d0350d0340d4340d0350d0340d4360dc37,0x3f4ed3a4e5384dc404d9354d1334c9314c12f4b92d4b0120fd2b4a84f13c210f4260984e084211383d0d0340d03e494210f43e0f43b0ec4d0d435098260d03e,0x159114451144011445114451015810157559555504554d525455053d4e11445114451154d1154c52d4a4f52d04949521475194551143509415013f4f93d0493c,0x1765d5745cd601154d115725c5705bd6e5b56c5ac455a9695a0184fd304bc19060194941811567048185996559163589615813e4b95f5795d5715b0484056840,0x7c129261287c1144a128451144511587115404c845619850601261040114401158360981100454c4406017f0617e5f44011440114405f17b5e8455e4455e177,0x451144511445115915d045049424d0456659865d96654456504564c456484562588645815cc451159063d8e6356d6304562d8a11469625881f04a5044a4cc4a,0x1ab6a9a9115a8115a7115a66258861d825d97558445538451a54310535104691052710469115a5691a35c0456887c6258868441048691a5a067d9e6759c66d9a,0x4511445115bb6e845049b96e1b76d84569c45649b56d1b35dd620fc126c9b1114451144511545100126c1af6b9ad11445114451144511445699444d8451f1ac,0x1cd731cb1141272840725c37204565045100405e41271dc6715c470db67084511445114451144511445115464dc12705c0115a81159360d786fdbe6f4126f045,0x1845edda765d85b563565575405952139165d7048594a059101d6101d5739bc115a911595114401017a53dd474dd2744660fdd073dce11445114451144551d38,0x152195494e8654a465165dd7a5e879de6795e478de278570780121946577840715df6b997590401015104840775de195dd755cf725c4701b7771db6b5aa67196,0x364ac360d8360d4352102d0d0340d0340d0340d0340d034210847a8407404071dc16c1ab675995f1661004054c40165ed7b1eb049ea775d6719af6616556958,0x360d0340d0340ec340d0350d0340d0340d0360d0340d0340d0350d0340d0340d0340d0360d8360d83e0f8350d5ef0f8340d0340d0340d0340d1ee0d0360d836,0x350f83523c8f241f40f92e24037241f30d4350ec340d5f20bc8c0f83e7c43e230370bc350d4842112d0bc8421084210842103b0ec347b8340d5f0210350d835,0x1f406df123037085f7231f606c350d4350643706530084190641b06c1906419064370dc1b135ef06c350d4350d4370dc350d43e0f8370ddf50d52f0dc3b0d435,0x180dc370dc370dc371843e0dc370dd310dc37184610d4350d4350d4350d435064350d4350d4350d4350d4350f8350d4350d4350d4350dc8c06c370842108437,0x340d1f909830098350d4260d0350982626df10f82609826098267e026098262689a534312689a268262688b0f43d1394a22c3b0d0370f9320dc370dc190ec3e,0x3e2683b239fa2383b7ec3b5748e0ec8e7e83b0d08e0d43b7cd5c238350d4350d4350ec350d4350ed5b27c350ec340d4340d4260ec340d15427426098310c426,0x1a068a40681a284340d08f23d622941a068a0069fa0681a0d0340681a098262902624892098340d1fd0edf40f8267f09a269602489a0989a2689a244350d426,0x1c0701a7f6000d81c0f4a31c41c7d81b0f83e06969070a2289fd7e43d06c3e0f83e5a01b084217f1f8084217fc8c59c210ec3b0643e0f8982941a0681a7f81a,0x9929070265f7181ff19c985ac990f4260983d0f43d28ca30d0340d01a0701a0d8a30681a0d0340681a0d81a068340d0340d01a0681a068365a81c0d0a6068a2,0x350d4a22204d13c4f13c4f06ca206c1b5dca806c1b06ca229ca4290982643d0f498138a4260982604e7d49826098260981396c2649826098260982643d2604e,0x34098266ccb42689a2a8b02bcaf1846160cae184612a8aa2b4350d4aa2a8aa2a43d098262a8a22204f13d782a4a2288192a03d288a20981a068262883d0f4a2,0x260d4350d435098340d0340d026098260d89a6d0b40d8350d4260d0340989a268362d03d0d8350d5fe0981a0d034068260ec3b0d435068340d0340d8350d434,0x342d4342d4340d4342d43b0d4350d4340d0340b03b0b1b52d82c0b0352d4340d4340d4350d0260d0260d0350d0260d8b42d0360d4357f8260d0340982609836,0x22cc02f8bf2fcbe2f4bd0b4bc0b42d2e03d0d0340ec3b0d4340d0360d0346f4b80d435])) n56_cfg n56_l6 n56_len6 rfl (by decide +kernel)
def n56_d7_1 := [[BB,FX,GQ,HK,KC,MJ,NY],[BB,FX,II,KC,LH,MJ,NY],[BB,FX,II,KC,MX,NY],[BB,FX,II,IR,KC,MJ,NY],[BB,FX,II,IR,KC,NY],[BB,CS,FX,HK,KC,MJ,NY],[BB,CS,FX,II,MJ,NW,NY],[BB,FX,HK,II,KC,LN,MJ,NY],[BB,FX,HK,II,LN,MJ,NY],[BB,FX,II,LN,MJ,NY],[BB,CZ,FX,HK,II,MJ,NY],[BB,CZ,FX,II,MJ,NY],[BB,FX,HK,II,KC,NW,NY],[BB,BT,FX,HK,II,KC,MJ,NY],[BB,BT,FX,HK,II,KC,NY],[AJ,BB,BT,FX,II,KC,NY],[BB,FX,HV,II,KC,MJ,NY],[BB,FX,HV,KC,MJ,NY],[BB,DO,FX,KC,MJ,NY],[BB,FX,GY,II,KC,MJ,NY],[CS,FX,II,LB,LU,MJ,NY],[FX,HG,II,KC,LU,MJ,NY],[FX,HK,II,KC,LB,LU,NY],[FT,FX,GQ,HK,KC,LU,NY],[FT,FX,II,IR,KC,LU,NY],[CS,FT,FX,HK,KC,LU,MJ,NY],[CS,FT,FX,HK,KC,LU,NY],[CZ,FT,FX,II,LU,MJ,NY],[FT,FX,HK,II,LN,LU,NY],[CZ,FT,FX,HK,II,LU,NY],[FX,GQ,HS,KC,LU,MJ,NY],[CS,FX,HS,KC,LU,MJ,NY],[FX,GQ,II,KM,LU,MJ,NY],[FX,GW,II,KC,LU,MJ,NY],[FX,HK,II,KC,KM,LU,NY],[FX,HA,II,KC,LU,MJ,NY],[AA,FX,GQ,HK,KC,LU,NY],[CX,FX,II,KC,LU,MJ,NY],[AA,FX,II,IR,KC,LU,NY],[AA,CS,FX,HK,KC,LU,NY],[AA,CZ,FX,HK,II,LU,MJ,NY],[AA,CZ,FX,II,LU,MJ,NY],[AA,FX,HK,II,LN,LU,NY],[AA,CZ,FX,HK,II,LU,NY],[EF,FE,FX,II,KC,LU,MJ,NY],[EF,FX,II,KC,LU,MJ,NY,OG],[FX,II,KC,LU,MJ,NY,OG],[M,EF,FX,KC,LU,MJ,NY],[EF,FX,II,KC,MJ,NY,PC],[R,EF,FX,II,KC,MJ,NY],[FX,HK,KC,LU,MJ,NY,ON],[S,FX,II,KC,LU,MJ,ON],[CL,FX,GQ,HK,KC,LU,MJ,NY],[FX,HK,HV,KC,LU,MJ,NY],[FX,GQ,HK,LN,LU,MJ,NY],[FX,GQ,HK,KC,LU,MJ,NY,OP],[FX,GQ,KC,LU,MJ,NY,OP],[K,FX,GQ,KC,LU,MJ,NY],[FX,GQ,HK,KC,MJ,NY,PC],[R,FX,GQ,HK,KC,MJ,NY],[FX,GQ,KC,LU,MA,MJ,NY],[FU,GQ,II,KC,MJ,NY],[EK,FX,II,KC,LU,MJ,NY],[FX,GQ,IF,KC,LU,MJ,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l7_1 : LevelN true n56_T 7 n56_d7_1 :=
  levelStep_fast (nl := 308) (nx := n56_x6) (hintZip n56_h 2037 (hintWords 32 102 [0x507c05014000000c603ec0441f01c070000001580fffff003ff7fc3ffbdff3800008025f80050140cfb02c08c7ff87e50843f087e10fc250842f087ff0ffe1,0x1f600e03818060000000ac07ffff9ce7ffce7fffff000e73ffff0fca0280a008025014050140cfb00c0302c08c7f8fe2739ce7ffce0280a507c11280a029405,0xfffffe1fbc3ffffefffffffffffffffffffffffc00ffdfff8005f97f1f9421f959f2b0e739fffffce73fce707ca50140501405014a0280a0280a0280000018c,0x3effbfe1f87e1f85ff0fde1fbfeffbfeffffef0ffe17383f705c1f85e1f8421085ee7ffe1f843f0fc3f0fc3f09fe1087ff0b7e10fc210846107fff287e13fc21,0x3ff87e1f87e7f9fe7f9c3ff84e739ce739cff0ffe13ffe7ffc3ff87e1f8421084fe39c27087e10fc3f0fc3f0843ff87ff0ffff0bc3f0fc2108461ffffffbfef,0x5087e1084210842f0ffe00001ffffe73fe3f8fffff9fff3fe3fffc00f9c0529c00ffc63fc4ff09420287ffffcbf003ffffffff9cfff9fff003ffffffffffff,0xfc7f1fffffffffff87e1887e1ffc2ff87effbffffbfffffc2ff85ce0fdc1887e1f87e1084217b9ff0fc310fc3ff843f087e1f8401f84010bfe1084217fc21,0x1084000001ffc21ffc3f09c200803f0842101421f84210bc3f8fe3fffffffffe50140507c0507c0501405280bf0141f0000003180fb01107c1f07c0560000,0x210bff1084217c4210842f8bff10bff2fc00ffc00fffffffe3ff800005821b082109829210220882408480084c6084210bc3f080a103be6b0000f8021003e2,0x421842208841f884711ce207fff00005003e00140007c42d00008801f783ff41623f884200840188420245f10c4311ce217fe210842288421084200bff1085f,0x2109821f844108021098210fc011fc5f17c42f8c4217c42108423885f17c42f8be3f8bff17c5f1085f18842f8be21084213c42f885f1fc5f1084217ce3f8be2,0x3ff10000b043610426490811044120424004c10842f080a1b3ad6d6bfaf80c601ec841dc0018d639cff71c0007ffff80053000007c0042001084200000d087e2,0x220001fffffff800847ffffffffffffff94bff884dffffafa484489080902120006284000b4e211cfff9c22283fffffff003fff801fffffff97ffffd1ffffff,0x3fff80a007c0007fe0d001f280000001f3ffe000005183e30000907c030006707c050080010840fffff00000000a00001f00124200a200100110212040600400,0x3fffffe3ffc7fffffffffffffc42ffffffffffffffffffff1ffe3fffffffffffffe217ffffffffffce2ffc433fc673fffffffff184230ffe110bff3ffe21ffe0,0x7f18c8320c7ffad708043ffffff5afe427d24224215ffea0abe16a94d843e2ffd22087e280842211042088221084210c421c04204a4203e449043108bffffff,0x370882108434f8426304210a0418863f0c45ff888221042f91042108221c81204284085ff97fffffffb84294fffffffff1c21f1a48418c7f1fc76180601fc70,0x21f8581085c10843f0fffffffe1085210ffe11042130421304210884217fe637fe94ffe1f86f7f845f107e10fc2110741084c10fc41fdc22f86e1088250843f,0x3ff0b18b7382b5ffffffdbf6adce5fc2cfb03f0b7ffffc22489210a522308421245fffffffa53ffffffffffffa53ffdaffffc21ffc3f08421ffc3f60421f843f,0x7c21f88210982420449084860843f10a10843ff090870a102204242988008081014a0ffffffadcb72dcb67c3f607ec0b3e162dc17319fffc3fffc3fffc38]) (hintWords 1024 51 [0x8e238be8048e328be2388e2fa01290be2fcbf2f8bd2f4a4238ca308c2308c2308c2324c22f8bf2fcbe2f4a32f4a3308bd098c4098260c4bd0c0c20982630426,0x20231c1c068c006c1b06871288a228a02300982941a06a030681a2901a06a012901a0681a2f4bd280cc068a0098262902624892098bd2f602244c2308c532cbe,0x982ec2d1c02d334a4300a42ec992606018067260c0300263007028c1c28cc72f4bd2f4bd0681a0681a068bd0681a0681a068bd2f41a0687128cbd068a2070a3,0xc0288aa288a2288a229ccf288bd288a22a0c0288a20981a06826288c0300a2308c229cce288a729099290bb2609930098260982609826098260982609826098,0x262f4262f4c22f42631cb430a03098bd09826098c2308262f4bd0982635cc2098bd31cc030a03098bd2f8bf308bd098d7308c22b4d22a8ad288aa2a4c009826,0x260981f098e129ce13841f07c1f07ce007cdc07cdf288a2098de290dd300c02f4be2fcbd36cc2308bd2d4bd2d4bd308bd2d4c22f4c22f4d8308b52f4c2308bd,0x2043a9ee398de378ee244310c02639cdc26460260ea0981b370e90701b3a01b06c1a07c1b290e737098290a4378e50981b07c9109826290e4238dd07c1b38830,0xe20981b0983006c26098267c48d0982607e0407c1b0982638c8b3a8ea7c084384a73841f29c1f384e107c1f07c1f8101f3a81f3a81f37ce1288a2289ef29ca2,0x1f0681a0681a3c0de3c0cd3c0f0378ea3c098379f5378f1378f0378de378de26098378de378ef260e50981b7d0910981f390de239f32381f398de3788e7c81b,0x8b22cf42fc6039c993a899264de378601c0607dc6026098098de06c1b26098260983a8ea06ce90701c06c1b3c8f206cea3bcef06c7106df606c1b06c1a0681f,0x280a0310c42881c1f09a0606df907c28098267e0262fc280a026098260a0280a028818300c0300c0fb3f0fb3e8f92f02d0b42d0b6050b48b0b42d3d8f63d4f4,0x3b8320b828f81384e8244e138ff3fc280a0280a0283e8fa81c280a0283f8fe0a0fa3f82806c1b3049a0a0a729c283d8283d6080c442108e2388280c0280a028,0xa0280c48b22c3b1384e0ec3b1384e3e2080ec3b1384e1383b8144e1384e1384e4f44e])) n56_cfg n56_l6 n56_len6 rfl (by decide +kernel)
def n56_d7_2 := [[BZ,FX,GQ,II,LU,MJ,NY],[FX,II,KC,LH,MJ,NY,PC],[R,FX,II,KC,LH,MJ,NY],[Q,FX,II,KC,MJ,PC],[FU,II,KC,LR,MJ,NY],[BN,FU,II,KC,MJ,NY],[FX,HK,KC,LU,MX,NY],[FX,II,KC,MX,NY,PC],[R,FX,II,KC,MX,NY],[CI,FX,II,IR,KC,LU,MJ,NY],[M,FX,IR,KC,LU,MJ,NY],[FX,II,IR,LU,MJ,NW,NY],[FX,II,IR,KC,LU,MJ,NY,OS],[FX,II,KC,LU,MJ,NY,OS],[FX,II,IR,LU,NW,NY],[FX,II,IR,KC,MJ,NY,PC],[R,FX,II,IR,KC,MJ,NY],[FX,II,IR,KC,LU,NY,PD],[S,FX,II,IR,KC,LU,NY],[FI,FX,II,IR,KC,LU,NY],[CI,FX,II,IR,KC,LU,NY],[M,FX,IR,KC,LU,NY],[FX,II,IR,KC,LU,NY,OS],[N,FX,II,IR,KC,LU,NY],[FX,II,IR,KC,NY,PC],[R,FX,II,IR,KC,NY],[FX,HK,KC,LU,MJ,NY,OE],[CS,FF,FX,HK,KC,LU,MJ,NY],[CL,CS,FX,HK,KC,LU,MJ,NY],[CS,FX,HK,LN,LU,MJ,NY],[CS,FX,LN,LU,MJ,NY],[CS,FX,HK,KC,LU,MJ,NY,OP],[CS,FX,KC,LU,MJ,NY,OP],[K,CS,FX,HK,KC,LU,MJ,NY],[K,CS,FX,KC,LU,MJ,NY],[CS,FX,HK,LU,MJ,NW,NY],[CS,FX,HK,KC,MJ,NY,PC],[R,CS,FX,HK,KC,MJ,NY],[S,CS,FX,HK,KC,LU,MJ,NY],[M,CS,FX,LU,MJ,NW,NY],[FX,II,IV,LU,MJ,NW,NY],[CS,FX,HV,LU,MJ,NW,NY],[CS,FX,HV,LU,MJ,NY],[CS,FX,II,MJ,NW,NY,PC],[R,CS,FX,II,MJ,NW,NY],[CS,FU,II,KC,MJ,NY],[FX,II,IZ,KC,LU,MJ,NY],[CS,FX,IF,KC,LU,MJ,NY],[CS,FX,II,KH,LU,MJ,NY],[FX,HK,II,KV,LU,MJ,NY],[CZ,FF,FX,II,LU,MJ,NY],[CL,FX,HK,II,LN,LU,MJ,NY],[CL,CZ,FX,HK,II,LU,MJ,NY],[CL,CZ,FX,II,LU,MJ,NY],[AJ,CZ,FX,HK,LU,MJ,NY],[FX,II,KC,LN,LU,MJ,NY,OP],[K,FX,II,KC,LN,LU,MJ,NY],[M,FX,HK,KC,LN,LU,MJ,NY],[FX,HK,II,LN,LU,NW,NY],[P,FX,HK,II,KC,LU,MJ,NY],[FX,HK,II,KC,LN,MJ,NY,PC],[R,FX,HK,II,KC,LN,MJ,NY],[FP,FX,HK,II,LN,LU,MJ,NY],[FX,HK,II,LN,LU,MJ,NY,OP]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l7_2 : LevelN true n56_T 7 n56_d7_2 :=
  levelStep_fast (nl := 308) (nx := n56_x6) (hintZip n56_h 2220 (hintWords 32 102 [0x6318c63f8c7fb0fe31807f00d3f00c60f8d831906468c636318423124227ffffddf0ffee77d6a5282a0b1cc67d8d529ad5354d83a10d6884420c67bc0601a06,0x14a037e0681a068180601a06b80ef800000184233e4233eefb9442314c5318affdcc6298427d8d629aa6abffca94a53084230892248927c8c228895114a22484,0x33f6ffed6b5aeffdc16303ffb83f77c3f738387382c67fee0b5ce0b5ce0fffffb01ffb18c07fec630186301f67ffffffee77dcc77c0c0300c0318c0300cfb98c,0x2aa5a96a529484210cbe30c4a108427fffa108463ecfa6f74a0a8c3198a7f5ad7cb12c508420b1896312fcbf2c4b1ffffffbbfffbbee60581605817318cfb839,0x907fe0f83e0f83e0f80000018c65c1f07c1000000070000780c4b3ecfb3f84fd2962d8b4ad2bfffeb5314c5314c62bffc314c52d8a6315f6718a5254a4abff,0x3e218c47f884217fe2108421085ff8be3489224a45f60842ffc501244210850f884117ca2ffca21084210be71086210805117e9fa53f4fe1fffc0902520f82e9,0xe718862ffc5ff8bff17fe218be210842ffffffffff1fffff8c5ff885ff8884220842904421044210842188438084090452101f224491085f4905017c5f17c43,0x7f00c60f8c60f8d8318c6319064f8c636318c4a529fc17fffd6c211892112a54170fffe14b14c533e15058cfb3ea52beafa9aa6fffffffe3ffc7f1fc7f17c47,0x434a442108424fc6910c4311ce217fe2108422884210842008a21098360d29f9fe74a52987c0200929280a0ffd2348c63ffc701a48418c70f8c7f18d291a403,0x3e2f94452952260be248842109222881f3ffe000005183e3008001084907c030006707c050080010843f884200840188420245f10c4311ce217fe21084210840,0x1221886239c42ffc4210842108022884260d834a7e7f9d294892287c0200be9124450141ffb1294b129fa7f0fb3e948be917c4c143e2fc04549525fb0bff97e5,0x18cf8e0318c6300c03f8060f0d896316c5a5695b18c625294c17fffd6a6298a4b18a6298a5a98a6314c62becfb14a4a94952d4b57d5f5294a1a52210842127e3,0x3ffffffffb7edfffffd7fe10ebed07e20034bfd47e52a109487fffffe9d27e52fffffffe9fa7e91a470f8ff01812948120483e34807f07c1f07c0307c600000c,0xc6fffff4a5294a7e9fffe5d7effb5bffb39dfffddf718c6318c6318c637dff7fdff7fdeffbde6318dfffffffffffffffff9be6fffffffffffffffffffffffff,0x3e9fa58cffd89633ffffd2952bff77fec67d9f52bff6259fc7d810fd9ffffffffffffffff10bffffd29fffff4a4214fd29f98c6fa7e9ffff74ff5ffa405fa529,0x3ffffcc67bde217c5ff88c637cc2b38c210be210adf308421084210842f99effffffffc42f8bff17fffb7fffffec8ffc092dfffffd29003ffb7fe002529fdfe9,0x3fffffff6fffffbbffffffffffe2f883fffc3f0fc22f87e11044108421fb7ff17fe2ffc21ffc2df87fffffe2fffe2f843f318dffffe6b1be6fd9c1305d6b1bff,0xc5a940ffc1f07c1f583ee07c006001f6301f6301ffb18c07f0c6301f62d8c0340c07c0c07ffffffffb7fffffedff8fff1fffffb7dffbbfffad7fffc3f707ff,0x3e221042319ef4a7ff4a40531bff21128421210e9294a53ff8084289094144920424398814a52901001ffca0283fffffebfaddf5fdcb07d8c03180603ec7318c,0xe21842df8bff10c21f8be3087e11fc3f08821084210fc22fbc3f1845f0fc2110741b07e110421084fa084c60842100823083e1fffe6fffff307e60bde427c5f,0x29fffffff8be2ffe890d036487f0a04c131089224d435137f8c21f883f10462f8741f8827087e1fffffffc421ffe3f843fffffffffe2ffc4308461ffc210ff5f,0x3f0fc21fffed78be16bc23f8fe9bfffff8c7f4abfffb03f0afe10fff627cc2404a1092c4ffc42ffffffffffffff4fd0ff]) (hintWords 1024 51 [0x3b0ec360ecf83dc4e0ec3b0ec3b8383b08c3b834f70ecf70ecf73e0f73dcf70ecf73d8f63d8f63da0e3d8f63d8fa3f8fa3f8283e4f63d8f640cf640cf53da0d,0xfb3ecfe3f8fb3f8fb3e4f93e4fe3e4f93f8fb3d4f53d4f52b4f53d4f53d60f3d4f5098280982609826098260983b0d8360ecf73dc3b3dcf73dc360d83b3dcf7,0xa007c1d8441a8401e0681e0681f3741a0681b0681d0681f07ca2804a0069fa06c1a0681a2fe11378de378cd378f0378de378a4400f4840f42388e2381b3f8fe,0x1003d0f4238f43901b239fb2381f3908e3741f238dd07c1f07cde2388e3ee133ecfa3f8f93e4ca29e12334a73d8f6334f68508e390e407ce107c1d28213848a0,0x21909826098280a2180a21724491244913ecfb3ee133ecf93e4f93e4f93ecca29e1229e16238e43908e3741f07c1f846152388e3d0f43d0f4855003d2102388e,0x1a0741a0781e0681e0781a2801a2801a0781a0681a06a1d8701f378de07c1d86e1a0741a0689a280a0268260981b06e027f41a0681e85c1e3bcef0781e7f026,0xf03c0e0378e03781a290a4078de3bc1e0a0f02449142428425094242886c2687909424283c092248284242886a180741d280a0074a02801a0681a0681a0681d,0xf40741d294a58401d0741a0681d074f00741d424263c0280a0f00a0283e8fa874fe3f828418cb268a70a0cd29c283d8f68721f248e5394f53d50a378de3c0cd,0xf63d8de37a2226a21074de076200681a074de3781a80dfe2681a0741a0741a078de078de2801a0681a0681a074de068de378de0781a3741e3781d0781e068f4,0x21483c4e890fb3ec1d0741d076220741d074f00741d84c1d074fa3e8a0280a00741d280a0074a028221280a0334a0280a088ca01745d280a028212334a0280a0,0x1b068dc3c4993a81b3701f0701c0681d074de0741d074f0434dd0741d378de24892378de2388e0ec3b0ec3b0ec3b13a230ee1f4f83b8a22713a268943b0ee16,0x1a07c1f07c1a07c1f07c1f37cef07ca2288a2384e13d21b868f0378de3c02619ce7264ea19c7019dff19cea06cea3a8f119c993c4de37898260983a8ea260ea,0x1e075103701b288e13861d81cfb3f22929ca729e1c40a2a8a507384a7384e10781f])) n56_cfg n56_l6 n56_len6 rfl (by decide +kernel)
def n56_d7_3 := [[FX,II,LN,LU,MJ,NY,OP],[K,FX,II,LN,LU,MJ,NY],[FX,HK,HV,LN,LU,MJ,NY],[FX,HK,LN,LU,MJ,NY,OR],[M,FX,HK,LN,LU,MJ,NY],[P,FX,HK,II,LN,LU,MJ,NY],[FX,HK,II,LN,MJ,NY,PC],[R,FX,HK,II,LN,MJ,NY],[FX,HV,II,LN,LU,MJ,NY],[FX,HV,LN,LU,MJ,NY],[M,FX,II,LN,LU,MJ,NY],[FX,II,LN,MJ,NY,PC],[R,FX,II,LN,MJ,NY],[S,FX,II,LN,LU,MJ,NY],[FX,GY,HK,KC,LU,MJ,NY],[FX,HK,II,KC,LU,MJ,NY,OC],[BK,FX,II,KC,LU,MJ,NY,OP],[CZ,FX,HK,II,LU,MJ,NY,OP],[CZ,FX,II,LU,MJ,NY,OP],[K,CZ,FX,II,LU,MJ,NY],[M,CZ,FX,HK,LU,MJ,NY],[CZ,FX,HK,II,MJ,NY,PC],[R,CZ,FX,HK,II,MJ,NY],[CZ,FX,HK,II,LU,MJ,NY,PD],[M,CZ,FX,LU,MJ,NY],[CZ,FX,II,MJ,NY,PC],[R,CZ,FX,II,MJ,NY],[CZ,FX,II,LU,MJ,NY,PD],[S,CZ,FX,II,LU,MJ,NY],[M,FX,HK,KC,LU,MJ,OP],[FX,HK,II,KC,LU,NW,NY,OP],[BT,FX,HK,II,KC,LU,NY,OP],[BT,FX,II,KC,LU,MJ,NY,OP],[BX,FX,II,KC,LU,MJ,NY,OP],[FX,HK,II,KF,LU,MJ,NY],[K,FX,HK,II,KC,LU,NW,NY],[M,FX,HK,KC,LU,NW,NY],[M,BT,FX,HK,KC,LU,NY],[FX,HK,HV,KC,LU,NW,NY],[FX,HK,II,KC,NW,NY,PC],[R,FX,HK,II,KC,NW,NY],[FX,HK,II,KC,LU,MJ,NY,OD],[BT,FX,HK,II,KC,MJ,NY,PC],[BT,FX,HK,II,KC,NY,PC],[R,BT,FX,HK,II,KC,NY],[DY,FX,HK,II,KC,LU,MJ,NY],[FX,HK,ID,KC,LU,MJ,NY],[FU,HK,II,KC,MJ,NY],[FU,II,KC,MJ,NQ,NY],[FX,II,KC,MJ,NZ,PC],[AJ,BT,FX,II,KC,NY,PC],[R,AJ,BT,FX,II,KC,NY],[AJ,FU,II,KC,MJ,NY],[DJ,FU,II,KC,MJ,NY],[M,FX,HV,KC,LU,MJ,NY],[M,FX,GY,KC,LU,MJ,NY],[M,FX,II,KC,LU,MJ,OD],[FU,II,JU,KC,MJ,NY],[FX,HV,II,KC,LU,MJ,NY,OQ],[FX,II,KC,LU,MJ,NY,OQ],[FX,HV,II,KC,MJ,NY,PC],[R,FX,HV,II,KC,MJ,NY],[FX,HV,KC,LU,MJ,NY,OQ],[L,FX,HV,KC,LU,MJ,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l7_3 : LevelN true n56_T 7 n56_d7_3 :=
  levelStep_fast (nl := 308) (nx := n56_x6) (hintZip n56_h 2273 (hintWords 32 102 [0x3fffc29fffffff845f0fc21107e1b07e1104210869a0843f107e16bc230fc211fc22084210c3e1085a1f8421f8be21082308fff350d4fffe1f8421fffedfb7ff,0x7f184610fffff87e10fc3f084210fc3f0fc30f8421087e1ffffff85b90fedff8bff086960fc22ffc2108830a07e20ffe108441f8421b04210ffffffffffffff,0x3e67bdef17fe27bc217bcc63182f786c1b06c11044108421f9821307e1b044110421084c10842f0bde10bfe11ffff18c7ffffe3f8c6387c7f1fc636fc6108c63,0x3f705d97043f735d9cdb39fe7f96e7ffc87f90fc3f084220fc21ffc22088210843f098210fc3f0fc5f106ce705c1f8446318c231846084d60d8220882108426,0x2c3fdbff1dbe3fffff1ffe3b7fffb5bf6ffc7ff8fffffffffb5ce70c631d87f1fc7f1b5a3fb46eb39ce085cefdadff842efb9df77feefb821087e1f87e1f85df,0x3ffffffffffff3e8ffffffff87e1f843ffc3ff09429210240fcc308be1f882109821f84220942109821f8823f88421dac2f8fe21086108ac230822107e2f8be3,0x3ff0c3e10ffe1088210843f107e1ffc22a069f084220842180421f84610fc22f882317fe1f844108421087e1f86df0843f17c42104611fffff861ff87ff0fc3f,0x3fffc3ff1044108421f87e1f87e10ffffffc631ffe3f8c63f8fe31ffe31ffffb0fe108c631fc6118421f843f084210fc3f0fc210843f0ffffffc3f587fff85c1,0x21087f00c3e1f87e1fafe10fffffad705afebfafe1fac300857f5c17082e105857f0ad6b5fc5010610807e1f845f87fe2ffc5ff843fffff0fc05f84050087ff,0x2308e10f87e1843fffffffffe1ff9e1ff8e03fc3f0ffc7ff8ff0ffc7ff8ffffffff87e03fc20387ffffffff87a0318c7e1fc7ff0ffe1fc701fa10f843ffc21f,0xfa084c608421f88230b5e1210ff48a0420be917c4947fe9f8be90883ff8421f883f08421087e210870143e2f8c50f88421842208841f8be238a0210bfff8be2,0x3f4a7e9fffd1fffffff885f1085ff885f1084910be2f8be21084210bff10bfffd21fa7fffffffffa7e94ffffffd084fff4fdc6117c3f08441d07e42044120424,0x3e1607ec08825124840905030c7ffa7e007ffffffff87ffffffe007fffffffffffffffffffb3ea57ffffffffffe0bffd7ffffffffffffffff10bff2ffffffff4,0x3e117c3f084412848410421304243043f107f0d04a127fffffc631fc7f18c6018c6918c03f8fe318ffffffff5ffebfe3ffffffffffffffd4afad4c67ffffe21f,0x1807c1f07c000001ffe3ffffffffe3f8fb3e1fb02c66038633ec0b3e1fffe1fffe16319ffffee0fddfffc38c07ffe7fffe7f18ff3fcfffe167d81f85bcffda1,0x840e3e1fe03f0fc38ae084fe3985548a25ebffd6bfafc3fa8580fb180fb3ffffd98ffffffb98c0301f663ffc0180631806019fc31806018a5039f0700c0300d,0x318f858cfff0e0bb1f0ff016e301e6301ffc00003ff18ff7fffffffffffffffffffffa95cfffffc2d7fc7f1821098263e42631f2113821317212f8fff012103f,0x1c0601f07c1f0018007d8c07d8c07d8cfb180731806300d0301f0301fc7ffffffffc7f1fc302c0e18c67f0160581ad7fcfff18fff98fffff0b181fff1fc07ff,0x2c148421104a10fec110426084c10d8290842209421087f608822084210d3e1098c10842130421687e1fffffffffffe31f07d8c0330c6300c6300c07d8a503ff,0x1240dbffffdcb72dcefaf0e77fff5ffff5b9ceffd7ffffffc63eb7396c5ffecffd6b5ffffff3186fd6efb97f5b7ffffd7f6fda4110821405f218842104421844,0x210843f0d8380fc3f7043f084242052420541f85410bbe1084210fc2dce42dc842d5048441082208842108431085200843102421037bffe52101f27c360843f,0xc10842d0fc210a04810841f87f6b1be6fffff0fc37bfff6ffdbf6ffffb5bf7ffefffffffffd242247ff8c1f1dbf6fffff6fdbf07c010b7edfb48d235a1b0421,0x160fc210883f08421fd8220882108434f8426]) (hintWords 1024 51 [0x1c3841d0701c07a313bcef0701c07a30068e1411040741d0681a3801c0701c0722f07e2e07a2b06e0086c1c8b41a3bcef0701c8b01c0681a86a2b0681a0701c,0x1d0741c0681d0741a3bcef3bc1e3bcef0781d068e10701c0761d8bc1d070fc4101b414718c81c280a7071038701d070a040a33070711c4e93a6328b1073841e,0x1d3e8fa074fa0741d0741d4101d074fa3e9054141d41105414fa3e9054141d414fa2981d4141d074f63d8f6074f63d8a0280a0280a03da34075033d8f62801d,0x9941c284406726107378de26499260f0440988dc99440f03c09819c9819c99264992651044110441100a028380f13c01c072364401f8da3506c1d070ef4101a,0xf4380f13c4f43d0f1378f13bc993f0f13c4993c06019cfb3f0280a0fc1c102334f1265118e0991c07039ce739d0240828408993c63726499264993d0e009907,0xfb3c4fb3ecfb3ecfb3c4703ecfb334cd3c4f144511445110b42d8e42d2642d3c4cd39d113c5113c4f13c0f43d0f13c0f43d099265003c4f43d0f43d0f43d0f4,0xe18e9108ea3744021084f13c099378f0260de378de3c49837898378de290de290a4290de378de3c4f13c4f13c4f03c4fb3ecf13c0fb3ecf13ecfc3c4fb3ecfb,0x1e07c1f07c1f07c1f37c1f288a2288e1384f42a4a93844738426384e13863a384f4384f4384472a0a83841e384e10981d0742641d1507c1f0701d06e3b8d8e1,0xfc384fb3f8fe29ca706c1b29ce129ca729ca729ca729ca7384e129ca729ca0280a729ca729d02408a73d4f529ca78f0a706c48120a7064e129ce13841f0781f,0x1b0c0e1384280a0fb45ce129c1b384e129ca729ca7408a72b4a729e3e29c1b1204829ca729ca729ca729c1929ca73da3d3d8e1384e1384280741d0a0e13f0fb,0x3b3f4f842c3b0dc3b0ecf80843b8fa3d8f0f80842187e080ec3b084210843b8e44e8e0f88d2338a84e0603b4fc210ec19064f8910f890e42906408fc2807c28,0x61184ad45cad2b6462b46115c572b4ad3d4f52b4ad2b51729cad3d4f53d4f546d1b3d51b46e453d4f54290f46c3b0ecfd0ecfd0ecfd0ec3b0ec3b138fd3f4fd,0xf83e03b3e1400ecf83e2480ec3b0844e91cfd3f43b0ec370dc3b918fd3f4fd0dc370ecfd3f4f842d0b3e0230ec3b914370ecfd1384e084fe3f8fb3ed172b4ad,0x288804e1384e1384e0ec4e1384e1383b1384e1384e1384e3e0f83e04e1384e139451384e13a4a1384e9244e138f83e0bf2e0b4098260ec3b0ec3b0ec3b0ec3b,0x260989a26826098280a0280a02888028098262d0b40a0283f8fe88828074fa3e81d0a0fe3f81d3e8fb3e8fa415053e4f92689a0a0f5884f63d4f692c280a0bf,0x280a0b4])) n56_cfg n56_l6 n56_len6 rfl (by decide +kernel)
def n56_d7_4 := [[FX,HV,KC,MJ,NY,PC],[R,FX,HV,KC,MJ,NY],[DO,FX,KC,MJ,NY,PC],[R,DO,FX,KC,MJ,NY],[FU,II,KC,MJ,NW,NY],[U,FX,II,KC,MJ,PC],[FX,IH,II,KC,LU,MJ,NY],[FX,IH,KC,LU,MJ,NY],[AN,FU,II,KC,MJ,NY],[FX,GY,II,KC,LU,MJ,NY,OO],[FX,II,KC,LU,MJ,NY,OO],[FX,GY,II,KC,MJ,NY,PC],[R,FX,GY,II,KC,MJ,NY],[BT,FU,II,KC,MJ,NY],[DK,FX,II,KC,LU,MJ,NY],[FX,HL,II,KC,LU,MJ,NY],[FX,HN,KC,LU,MJ,NY],[FU,II,JP,KC,MJ,NY],[EO,FU,II,KC,MJ,NY],[FU,II,KC,LC,MJ,NY],[EV,FU,II,KC,MJ,NY],[FU,II,KC,MJ,NH,NY],[EY,FU,II,KC,MJ,NY],[FX,GR,II,KC,LU,MJ,NY],[FX,GU,II,KC,LU,MJ,NY],[FX,GU,KC,LU,MJ,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l7_4 : LevelN true n56_T 7 n56_d7_4 :=
  levelStep_fast (nl := 308) (nx := n56_x6) (hintZip n56_h 1560 (hintWords 32 102 [0x3fffffff6fdae73afffdfffffdbf6fdadffdbf759cef842e77edffbbe10b9df77ddfffdc10843f0d8380fc3f705df0bb2e087ee6bb39b673fcfff5cfff90b721,0xc4b3ecfb3e9fa7ecfb3e9fa7fffb98a6315f6358a5254a4abffaabffcb14c5314c5319f67d4cffd4a5295fb7fffffffffffffb5bf7ffeffffedfffedffffff,0x3eec63fffe3eefbbeece7edffdae77ddf6bb1ffe1dffb9ad6b7e9fa7e9fa7fffffe0f83e0f83e0f812048129027e0483e0000006319707c1f07c0d0001f00000,0x8ec7ff877fee765c427dcd767ffae7ffce5b96b8842389027c8e27c96258965115927ffffb9cefffee77ffffbbfffbbee73beefbbf873bfffffee639df67fee,0x3e42044110481090c1305e423c484088f085e4318c60bde1b07e42044110481090c130404204411048109001304840bc2f78420285df211ce77c8473bfffb9c4,0x3fffb96e5e1ce77febfffffc7ff8faddf72d6bff3ffc7ff85b9cbfb7edffffffffff73bfffafff67d9fffdbffff9fffd0420896238840902431086118c220424,0x1242247f00c1fffc63f83e0085a4691ad0d8210dbe10fc242052420601f8541f8421087e16e7216a824220841108421086210a0210240ffe52101f206c14903f,0x240848511841108801145ffffff77dd8739df73bfffffffc63ff77feece7edffdb8c35aefbbee6b5adfb9dffbbfffb9ce77fee67d8e77dae77dae77ed618fff,0x3ff12102b043ff86c11044108421a7c36b07f1fc44842222fc4218c7ffffc31f860117c3008a0149081110412042439c2130421086210142380a010fc6521041,0x18c07fffffffffb7edfb01f6301f6301fc318c07fec6300e6301f601806300c07d8c0301f631805281df8380e01a06819d0300c031a0409020dad60fc2808bff,0x33ffffedffdad6b5df739cefb9ae6b5adfff9fffdbf6fdbf00401f8020f87e0083e1efc1de8380e01a06818d0300d0fc1f0fc1f0fc180e01f0fc0e0b81f0b5a1,0x3ed6b5ae6b9cefadad6b7fffaffffadbffaf1ffafff5b7ec5b3ff5b9ceffffffffee77fee77f0e77feefbbee77ddffb9cefffffffffffb1cefb3ff77ddf77dd9,0x31fc631ffffff763ff77ff8c7ff8fffff6631f67ff8c7ff8fb5bfad7fffff9ffe398c631fc370d6b5bc6f1bffffee5b96d72ddf5fffffffffffd6e6b96b5fdbf,0x4120424010c10842f080a1c7f1fffdbf6e31cfffffe631cfb5bfe7dbce7f0dc630d6b5ad6f1bc6ffffe739ffb5adff1cd737fce719c673fcc631ffff18fff1f,0x4110421087e6098c17bdef13de27bc217bcc63182f786c1f86c11044108421f982130427210220882408480090c6084210bc2f78420286c10d841098e420441,0x3e2b08367382e0b822318c6118c230426f86c1]) (hintWords 1024 51 [0xfe3fa220a0fa3e828415050a1053f8fe475053e8fa41505414fe3f8283e8fa0a09a269054149a3d4f53d4283d8f63d8f63d4f60a0f5884f6930283d4f53d8f6,0xfa3e8fa3f8fa480f93e4f93f8f93e8fe3e8fe480fa0b0f53d4f53d4f63d8f63d8f63d4f6934f53d4f63d8f53d4f63d8fe3f8283e8283e8283e8fe3e8280a028,0x24e3d4f53d8f63d4f60ecf7938363dc230ecfd0d8fd1384e3f4f73dcf73dcfd138360d84e934f73de4c92cfd3f63c88cf73dc360d84e3dcf73f4fd3dcf73f8fe,0xfd1384e1384e138fd3f44e3e04e1384e3f4fd3e0f80ec4e138fd1384e0ecfd3f44e138f8138fd1384e3f44e138fd1384e3f4280a0f53d8f63d4f63d4f53d8f6,0x4e3dcf73dc4e0d836138f891a3e8f4f73dc360d84e3dcf70ecf70d83b3dc4e3de4f3dcf73dcf73e8fa3f8fa3e8fb3e4f9408f63d4f693d078d4bf3f44e3f44e,0x2258283b0ed214843b94e411384e0ec3b0ec3b0ec3b0ec3b3e0f80ec3b94a519404e908f80ec280a0260a02609828098260982609826098260981f22c4e0d836,0x4e138360d84e0ecf70d8f70ecf73de553dcf73dcf7928f7138360d84e3e10b42e443dcf7952263dcf70d8364ec360d84e138f70ed210ec3b3e03b3e0f892243,0xfd0dc370dc373f4fd958fd3f62782c370dd3c0dc370dcfd1384e1384e1384e1384e138f83e0f83e04e1384e1384e0ec4e1384e1383b1384e1384e1384e1384e,0x280a10d0a10d0dc370dd220dc37489220de28830370dc3b0dd220ec371384e9043b3f4373f43b3f4fd3f4370dc370dc4e3f4fd138fd])) n56_cfg n56_l6 n56_len6 rfl (by decide +kernel)
def n56_d7 : List (List Nat) := ((n56_d7_0 ++ n56_d7_1) ++ (n56_d7_2 ++ (n56_d7_3 ++ n56_d7_4)))
theorem n56_l7 : LevelN true n56_T 7 n56_d7 := (LevelN_append (LevelN_append n56_l7_0 n56_l7_1) (LevelN_append n56_l7_2 (LevelN_append n56_l7_3 n56_l7_4)))
def n56_x7 := toC16 n56_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len7 : 282 = n56_d7.length := by decide +kernel
def n56_d8_0 := [[FX,HK,II,KC,LU,MJ,NY],[AJ,FX,II,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,NW,NY],[FX,II,KC,KW,LU,MJ,NY],[FX,II,KC,LU,MJ,NF,NY],[FC,FX,II,KC,LU,MJ,NY],[FG,FX,HK,II,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,MV,NY],[FX,II,JD,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,NG,NY],[FA,FX,II,KC,LU,MJ,NY],[FX,HF,II,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,MT,NY],[FX,II,KC,KS,LU,MJ,NY],[BE,FQ,II,KC,MJ,NY],[BE,FX,HK,II,KC,LU,MJ,NY],[FX,II,KC,MJ,OH],[AA,FQ,II,KC,MJ,NY],[FQ,FX,GQ,II,KC,MJ,NY],[FQ,FX,II,KC,LR,MJ,NY],[BN,FQ,FX,II,KC,MJ,NY],[CS,FQ,FX,II,KC,MJ,NY],[FQ,FX,HK,II,KC,MJ,NY],[FQ,FX,II,KC,MJ,NQ,NY],[AJ,FQ,FX,II,KC,MJ,NY],[DJ,FQ,FX,II,KC,MJ,NY],[FQ,FX,II,JU,KC,MJ,NY],[FQ,FX,II,KC,MJ,NW,NY],[AN,FQ,FX,II,KC,MJ,NY],[BT,FQ,FX,II,KC,MJ,NY],[BB,FX,GQ,II,KC,MJ,NY],[BB,FX,II,KC,LR,MJ,NY],[BB,BN,FX,II,KC,MJ,NY],[BB,CS,FX,II,KC,MJ,NY],[BB,FX,HK,II,KC,MJ,NY],[BB,FX,II,KC,MJ,NQ,NY],[AJ,BB,FX,II,KC,MJ,NY],[BB,DJ,FX,II,KC,MJ,NY],[BB,FX,II,JU,KC,MJ,NY],[BB,FX,II,KC,MJ,NW,NY],[AN,BB,FX,II,KC,MJ,NY],[BB,BT,FX,II,KC,MJ,NY],[EP,FX,II,KC,LU,MJ,NY],[FX,II,KC,LB,LU,MJ,NY],[FT,FX,GQ,II,KC,LU,MJ,NY],[CS,FT,FX,II,KC,LU,MJ,NY],[FT,FX,HK,II,KC,LU,MJ,NY],[FT,FX,HK,II,KC,LU,NY],[AJ,FT,FX,II,KC,LU,NY],[DJ,FT,FX,II,KC,LU,MJ,NY],[FT,FX,II,JU,KC,LU,MJ,NY],[FX,HS,II,KC,LU,MJ,NY],[FX,II,KC,KM,LU,MJ,NY],[AA,FX,GQ,II,KC,LU,MJ,NY],[AA,CS,FX,II,KC,LU,MJ,NY],[AA,FX,HK,II,KC,LU,MJ,NY],[AA,FX,HK,II,KC,LU,NY],[AA,AJ,FX,II,KC,LU,NY],[AA,DJ,FX,II,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,NL,NY],[EF,FX,II,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,NY,ON],[FX,GQ,HK,KC,LU,MJ,NY],[M,FX,GQ,KC,LU,MJ,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l8_0 : LevelN true n56_T 8 n56_d8_0 :=
  levelStep_fast (nl := 282) (nx := n56_x7) (hintZip n56_h 6694 (hintWords 32 102 [0x29a4d048a204308465f8765094480a0a208421d9425a0529f87ff484a51782c0b03e0d0f4a183f37f470a1012f0a917d08f887f087e32e8b4094a1285bc295a1,0x102c0438284a1414481202108425094258962242111116210c6258962129429420374202840b0140581404e8304c8407680c508095080a048107e3f846118449,0xc6318c6318c6320c6318c685ad0d98a6318c6f9a8642108a21ce73be6318c63bcef298c6319e6421083bde77bcc6318ef3bd0240837c60290a0224dee9d0908,0xc6338c6318c6314a5294a5294a5294c6318c5318c6314c5294a5294a5294a5294c6318c5318c6314c5294a6358c6324c842106419d6739ce618c6319c642108,0xa24090228848108a2288a2288a2294a528908420a212108288a5294a5294a5114a2b5ad6759ce739ce738c6b18c6498c6418c6d18c6618c6718d6318c6368c6,0xa2494a2e14a26945e1944c1944729846294451144811445294482944845c48424481204840b17c6318609084230212102bdef730908320e212102c6318288a2,0xa1284a2084a208421084a12842128428084a10b4212862288b9c1ff8310c626fdbf146221b5a3288a21144228862288a2288a529445294a2194a528ca529445,0xa842108da0a8421082b0ac2ecbb2c4b12a10842228421088a0b1896312c4b1294a5e045f09421104a1487e11042108687085af0842100825084250b420284a1,0x45114481145b115a5489b12b443e30bc195a56944d6a0ad108a51211742109421084210865f186258842108c210842137ba4c8420c83a1a842108c31982a4a9,0xef3bca8321087a108421e83bde77bce739cef3be228899c1fd8310c624d1a968a2d8886c60d29f8b9c488a51786c1307e11e86119a711445114422884311445,0x46794541144513c4f794483984845d08425084210842217c631062108423084210879de732108320e8421083a1e779e17bc0a842108a210842288c63183bde7,0xe1284e0280e188a228707ff8c43189e779c473bce219de380a8215042a0862f88e2788ef3bc4f79de21bde778ce739c4f3892f78b8f788e71786f1306f11ce6,0x3a0f840100446398e23984008400f86800d04117c21705c1080c13002901c3f01c3f1202811c3e09c2c09c250182601c26304a02804028807084e0280c009c00,0x1d662108423084210831cc731908318e831906320c731ed7bd8a842108fa1084230e760e631cf739ce72a108420e8421083a0e739cffc1ce7318e739cf616841,0x4c19c46398e611cc610ce619848398c71585f1084210c4e1145a1144711c4611ce7388e739c4339ce7194473a0e711cc6388e7121174210942108418c675f18,0x29affffff9fe7f9fe7ffffffffff3ffe7effbefffbdff3dff74ffffcfdf7fdf3fcfff9ffff9fffffcff3fcffff4ff88a227707f70c431892738b47388c617867,0x3fdfffbfff7ffeffbfef3ffffe808c41ffc3ff80000738073d0c6368f18f3e00739fe73452e8a02813afa45f4011f1006108ca5f87e5d97e1384e6d00ff39820,0x3fffb7edfffffffffffffffffdadff7fd6fffdeffbcff7ed6b5adeb7adfffffefffdfb7fffb7fdff7edeffadffffffffffffffffffffffffffffffffffdfffbf,0x3ff294e7394bf39cff39cff39cf139ce5295e739ca72fce5f9ce5394e7394e5294a52f4e73fce529cfeffbdfffbdff7bde39ce7f78be2f8e7f1fc739cfe3ffff,0x50140529405017e7294a5017e02b405280a0280a0280bf07fe000000fffe0fffff07c1f07c050141e07ce07fc0000005603ffffce739ce739cbfffcbff97e5,0xe5294adfb7dffb5bf6f9be3ffe7f94be7b9ff7bfff7bfff7bff17bfe52fce73bde5f94afff9effb5efffffff941f2941f294112941f2fcff3ffe77fce57fc05,0x3c70780028005603e5283e5283ff294a0fc4a5280e5294a0e94a0283e5280a0f00a0f00a0ffffff9fe7f9fe72fcbf2fcbf394a5f9cef2bcbf795af795e5fffff,0x7ffffe318c63f8fe3ffc7f28fe3f0fe3f0fffe7ffff9ce739ce7f9ce0f94a02940507ca7294a0294a5017e02fc05280a7014a000000f7fc0fffde0781e01ce0,0xac044711ffffffc71fc465fffe5f94718c4a5f97e5ffffff8ffff8ca51fcfffbc7f7ffe71c631f9785ff07fffe3f2fc65ff3e5f94a52947dfb79ff94ad1ffff,0x3e5fc7f12c7fffffef2940501cb1ffe20280a5280a02fe25280a0294a02fc050140501405f83ff017e0294000001fffc1ffffe0f80a0283c0883e0f83e000000,0xa5fc625f97f12c4bf897ff8ffff8c4bf8c4b1294a5e7f9ffff9cfc7ff8ffffffca5fc711fc63ffc63f297e78bfef89fff8c6312fca58ffd18ff918fca0f94a0,0x528cbf014a000000fffe3fffff18c631fc7f1fc0328065603e528fe528fe519ca51bca5194a0e94a028fe5280a3f0ca3f8ca3fc7f1ffffffc7f1fc4bf2fe25,0xe3f9ce719ce739ce51f4e73fce539c6739cfeff87fffbc318c6339c7e38ce3f0fc338fc3f0cfe3c4711fffff8e31183e5280b1294a028ca0283e529405f807f,0xfffffef3fffff9cef3bdbf6fbff6b7ed7bfefff9f1ffe27ffcedf37cf73e2388ce739ce339e273fce71fce71bce339cfffffe38c46739ce51fce539c6739cff,0xe5f94e7ff4e7397ff29ce7ff8e7ff8e7fbfff7bfff7fe3f89cfff9fe77bfeff9ff139ffffffef2bdff2ffeffbe31ffff1f9feff9de779fef29fff7ffff2fdef,0x1e778fc378da378ff1fc4e739e2739fe73fffffc7ff89ce7f9ce739cff39fffffce739ce739ce73fbfef7ffef7e3ffc4e739fdef78f83fce7ffce7fbcff39cff,0xff3c4e77fce3fffff1fe31f8cfff9de779fef1b5ef38cfffffe73bcef6fda3ffdad18c631b4e37fc6d1b46f73fef78fef78ce71bdfffbca32bde3ebdef28fe5,0xe7397e1f943f284bf094a709ca5f9ce1f9ce1f9ce189ce1294af384a729ca729ca729c25284a139ca5387ff0ffe1f87e1384e10842138581f84e13f8f11c47f,0xa5044a507cbf3fcfff9dff395ff014050140529405017e7294a0280a0280a0280a0280a0f80000018c07d8060180600a028180383e0000002b01ffffe739ce7,0xe50942509427294bf384af2bcaf2bcbff9c25287ef787ef787ef7862f784a5f9ce17bca1295e17383f705c1704e1f8421085ee7bc2c0b82f0fffff941f2941f,0x507ca7294a0294a0280a0280a028000003e5283e5283ff294a0fc4a5280e5294a0280a0280a06301f60180600e038000000ac0140c0300507fffffcff3fcff,0x3fff87fff84a52fcfffbc3f7ffe70c6212f0bc2fe25fc4bc2fc25284a16f0a5687ff0ffe1c0621f87e108421f8581f8581fff9ffffe739ce739fe7383e5280a5,0x529405017f129405014a0280a0280a0280a0f80a0280000018c07d80600a028180883e060180000002b011fc7ffffffffc7f1f97e1f94252c431297e5097e1,0x2312c4b1094a1c603fc0621f8701c0421086388fe310fe31094bf3c5e17c4e1fc431894252c42c0c4380c42507ca507cbf8fe258ffffffde5280a03963ffc405,0xa000000f94a0f94a0f94a72940f29405280a0280a02818c07d806022060180000002b0050300c0141f8fe3ffffff8fe3f894250c4a52fe21284a12c4b12c7ff,0xa7f9ca739ce739ce739ce739ca739ca739ce739fff77feec462e39ce739d87f9ce7fbbee3f8f1fc7fffffff8c7e0f94a02c4a5280a5280a0f94a0280a0280a0,0x3f1f9feff9cef3bca77fcbf7bcfffbcfff9cef3bdce77dce73dff7fd8f8fff13ffe7739ce7b9f1fc7e739ce739cf139fe739fe739de739ce7ffffffc63f39ce7,0x23ffc4e739f0ec38f83fce7ffce7fbcff39cff397e539fe7397e539fec39ff839fefffdefffdff8fe273ffe7f9deffbfe7fc4e7ffffffbcaf7fcbffbfef8c7ff,0xe73bdfffbcbf2bdff7bcbf29dff739df739d18b8fff9dce739ee7bfec7b9efffe3f89ce73c4e73fce7fffff8fff139cff39ce739cfff9ce739ce739ff877f0e,0x310022148221f822188901408a1f062160621380c1300e16c4310142502031fc7ff3fcf139dff39ffffffff8c7ff3ffe73bcef3bcef3ffe73bceffbdfffbdff,0x3e6f98c6318ef3bcef3bcef79def298c6319e6318c6798ef3be228883d07c20080226fdbf146220042000401888228842108401004a0280402881108620280a0,0x5e084471184110827089a21444238447146318bace739d18c626358c6324c6320c6344c6330c6338c6318c6318d1318c6318c6b5ad68c631fc5ce738a6318c6,0xe7003e60000000000b83e0f88008a0021800310800000006880500220014406fc5f10be21084715c5f1084210c58100421084229ce2688111144917c42,0x5f15c5f1084310c5f3884d7884210be2008b1189a204445144511084308451144510885110825088a21444268448103e7ffc0007fe038802000a000120f80a0,0x40f8be2f886218bff17fe28c44501403f801f19405008001145f07ca51445110c43147e2fc45111445888451145bdc442ffc1114443f886310a3110be288842,0x40100401004011405002200440501402000511444010051d0a31108a228848402228880288a2288bf1100a22944528bff1ffe3fffff1ffe307c5f0086200be0,0x4710842109021fc4010842008421000388a221086218a2288a22108a210802b8be2f884310c4713c4213402144021344228851108a216380fe017ffee0c6000,0x28404a0280404081d087a0280a00b400684a1680a0684511fc4211ee2d08421886240842108421084738c4d1022228a22888421886239c42898422884610a22,0x1cf794c6318cf318c633cc779de812041e83e10040115fedb890810021003e1f80224050208701c043f0041f0a41f0fc09094480a05b0f82c0b03e09c0609807,0x2c8b3ace739ce421c6358c6324c6320c631cc6330c6338c6b18c631906318c6718c6318c6b5ad6d6908fe9ce738a6318c6f98c631be63d9ef3bce843de77bcff,0x50010007c004000dffffad7f5f01ce0b9fe7d210701f00001e769c45288e7ffce5014096fd252f821f1ce737ccd3fc2d2ecad09c2741c1f3b50100848,0x38fc71280a04a2e84206108f48d2028284a540840fffff0001fd00e00000528000003e005c1f07f40021000000001c00000000241f01400000070181f00005,0xa0f83e007fff0140500000014a02941705c000001ff83ff000a028005297ff022e8bdf180201f42357b81084201ad5ef7b8000c601f3fded7e8e845e222a3e2,0x10042108fa108021054200802000000084034802008015000450042100da108063e0fe017ffee0c6000fffe0b800007c1f07ff7ffee0c601fffffffa1082fc1f,0x3e305c1707d0000000381e00000000120b810018003d03401000210be0062e0c6017bdee0c6000b82e000000f8345b822504411003f8880a0280000010842008,0xf039848419071090841c583e0f015c48288c240be8a090240848a0b02c0be717fe23c4f12890842222121023c6278c4e739c5138818b81000001a0144000860,0x5f11fe780b4710fff3fc6739ce2f9c4987c5ffa44738bc360983f08e7308da28a8228902309bf288a768908b89084890240908142f8c620c121084604242050,0x1262149082684241344d13fa13ff21e09394ed2149081c8449fe7f93ffffc8739ce749e9016850f8fff18863140f0388e7d1c433f870f8a9f10a821504317c47,0x210877bf98280fff4087ffffc5fd7fe2ffc21fffffffc3ff843ff84e72221f22090827e42412c2788c240848120427c9f21925218873a4e421cf03c0e4ffc85,0x3e1ffc30da7e208be1084214fcc132521484c1fc1210a43f0fc5a107fff87e1f845fffff417e9a17c21fffe1ffc3bd88210869f304dfd07f40ffe1a090145041,0x48a020c2100a43f0893f87c5f80a010fd3048610487e208a01084214a7ff87d22ffc5ff843ffffff]) (hintWords 512 56 [0x118d87c341e0d07a231a0f0683c1a49c68121e0d068341e0d0681015ca24e1017c985f25080b45a101106c4210158ae481e0c08442221088441230c8643018,0x994c6612f9704824129684a58120904a52120904824510f87c422613084421895084a050930984d2b1b08c7c361a0d068341b08c7a361e8f87d2a1a0d06d29,0x1b8d46a3e1b88c4637a652c6a35a552691471bcb046371a8d446371a8dc6a121a8f06b461a8d46a351ad168943a1506813f9f4f6793b9d4e671379b4d66933,0x1f0ed3823a78d068341e8d068341d8d06834160ec592f4e0b0582c160b05834270bc5e4e178f47a4e1e8f69c3d118be9a4ea38489d2e179386a371a8dc6e23,0x4824077544854c77481dcc520234854aa350090d93c3e1b0d068341a0f46c3e1e8d06c341a0d06836982786c341a0b07a341e8d07a341a0d068341a0d0769c,0x108f4423dae56c422110886a63da70f44621108844223ad5647b58abd583021a552432180cca8303daa84830180c06264210c0607a180c0b030180c060303b,0x1a8d47c37164d158371a8d47a2c1f0b0582c118d558351a8d46a181a8d46a355588c6a351a8ec7a3e1d8d46a351d8d46a351f0b0762c99aac582c160d4582c,0x1a08d644e1e8f49c3d270f8244e9d2c8763d1e8ed623d1dd307a2c1d8b26ab1160b0582c1608d6218090b06a351b8f47c37ae8d46aac1b8d47c3d1bd2c6a35,0x1a8486a351a8d16634118d46a351a0d068341a8d9663d1b5806834afd786a35add5068341b0f06834090d068351a8d46a341a0d068369dacc6c341a0d46a34,0x168b468341a0d9723d1b576b8341a0d868341a0d06d3d5c8d046b91a58424351a8d49c3d1e9386a351e9386a351a8d49d3c5b9386a35118d56e351a8f46a35,0x11a42cf66b2b218e9e62b1d7abd5eaf57abd5eb0180c05eb197abe4e3157c9c11d917abd5eb017abd5eaf586bd5d8bc5ebb17b018163118bec4bb16ae85a2d,0x5f3018abe6130984c268308422110b0042c0b8dc2dec010886d1631188442211088edd6d605b2d76a0c86580181086030c00c04824180c2f920905f5a52168,0x5eac97623592ed80c05db0180c05d8b5aa2d168b45ab15f2f980c05f30180b16008d62186a30984d360315a7726130984c26134584235630830ab11b0984c2,0x612edb2c26108d84b76130980c26130984c2612f566bd11b0984c25eaf57abd6131d66c063dd57abdba5cd84c2b7da57abd5eaf584c25eaf5acbd5eb0984bd,0xbdb8db97a178bef378bb841b8dc562e58ebd5eaf58eb96031d8172b8dc17abd5eaf446bd5caf57b765eaf57abd6d2f57abd5eb0984c25db0180bb6130980c2,0x10887058176885d82e58865d6dc3086432192886436dc0db70361b10886fb7a1088700dcbf86c32190c860a1790c864a221be086fc1973291217dbe242ee90,0x75084438e7506f1a1b7506430190cd2832190d9430a1b0c864378cc586692e66f379218aa42431290c1621c62f7561dd42fa3a105f83c0e1b0b84c1d1820ea,0x1365c4c261308b2cbf5fafd7f955fafc5e2f17afd7e2fca64c5b9279bcde68bb10b69af311647218f920783c1ea60643061a586432517506c422110e283787,0x17bd1e82f17c01e8f47a3d1e8f4cfe71e82a7a0a33c9ace8a13428130a04c264d098519ccde684d99146545026926604c31130a30e26bd09ac74e4d0984c26,0x1007a3d1e8f4c93d1e8f4])) n56_cfg n56_l7 n56_len7 rfl (by decide +kernel)
def n56_d8_1 := [[FX,GQ,II,KC,MJ,NY,PC],[R,FX,GQ,II,KC,MJ,NY],[FX,GQ,II,KC,LU,MJ,NY,PD],[S,FX,GQ,II,KC,LU,MJ,NY],[FX,II,LR,LU,MJ,NW,NY],[FX,II,KC,LH,LU,MJ,NY],[AQ,FX,II,KC,LU,MJ,NY],[Q,FX,II,KC,LU,MJ,NY],[FX,II,KC,LR,MJ,NY,PC],[R,FX,II,KC,LR,MJ,NY],[S,FX,II,KC,LR,LU,MJ,NY],[V,FX,II,KC,LU,MJ,NY],[B,FX,II,KC,LU,MJ,NY],[BN,FX,II,KC,MJ,NY,PC],[R,BN,FX,II,KC,MJ,NY],[S,BN,FX,II,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,MX,NY],[FX,II,KC,LU,MX,NY],[FX,II,IR,KC,LU,MJ,NY],[FX,II,IR,KC,LU,NY],[FX,II,KC,LU,MJ,NY,OE],[CS,FX,HK,KC,LU,MJ,NY],[M,CS,FX,KC,LU,MJ,NY],[CS,FX,II,LU,MJ,NW,NY],[CS,FX,II,KC,MJ,NY,PC],[R,CS,FX,II,KC,MJ,NY],[CS,FX,II,KC,LU,MJ,NY,PD],[S,CS,FX,II,KC,LU,MJ,NY],[FF,FX,HK,II,KC,LU,MJ,NY],[CL,FX,HK,II,KC,LU,MJ,NY],[AJ,FX,HK,II,KC,LU,MJ,NY],[AJ,FX,HK,KC,LU,MJ,NY],[FX,HK,II,KC,LN,LU,MJ,NY],[FX,HK,II,LN,LU,MJ,NY],[FX,II,KC,LN,LU,MJ,NY],[FX,II,LN,LU,MJ,NY],[BK,FX,HK,II,KC,LU,MJ,NY],[CZ,FX,HK,II,LU,MJ,NY],[CZ,FX,II,LU,MJ,NY],[FX,HK,II,KC,LU,MJ,NY,OP],[FX,II,KC,LU,MJ,NY,OP],[K,FX,HK,II,KC,LU,MJ,NY],[K,FX,II,KC,LU,MJ,NY],[FX,HK,KC,LU,MJ,NQ,NY],[FX,HK,KC,LU,MJ,NY,OR],[M,FX,HK,II,KC,LU,MJ,NY],[M,FX,HK,KC,LU,MJ,NY],[FX,HK,II,KC,LU,MJ,NW,NY],[FX,HK,II,KC,LU,NW,NY],[BT,FX,HK,II,KC,LU,MJ,NY],[BT,FX,HK,II,KC,LU,NY],[FX,HK,II,KC,LU,MJ,NY,OZ],[FX,HK,II,KC,MJ,NY,PC],[R,FX,HK,II,KC,MJ,NY],[FX,HK,II,KC,LU,MJ,NY,PD],[S,FX,HK,II,KC,LU,MJ,NY],[FX,II,KC,MJ,NQ,NY,PC],[R,FX,II,KC,MJ,NQ,NY],[T,FX,II,KC,LU,MJ,NY],[FX,II,KC,KO,LU,MJ,NY],[FX,II,KC,LU,MJ,NY,NZ],[A,FX,II,KC,LU,MJ,NY],[M,AJ,FX,II,KC,LU,MJ,NY],[AJ,FX,II,KC,LU,NW,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l8_1 : LevelN true n56_T 8 n56_d8_1 :=
  levelStep_fast (nl := 282) (nx := n56_x7) (hintZip n56_h 6211 (hintWords 32 102 [0x3ee0860b4adcb72dcb0842164030607ec0b3e162dc17319f0b02c0c0294c0308243f840388402c62dce0fd7f087ffffd6b82d695fd7f5ad6b0b161807abfae01,0x2094fd3f4ffe9fc2104a52987e104fff087ef087d29fda10fc3e9fb7edffffffa7ed87dbfffe1f87a1ef7bdf843fe4a7d0ffa1e843fff7ffef7a10f843f4c209,0x97108e123445108494a449107c1f421fd18e63c0fbd1425fe83086b498413fd41040a0903c0292113a42204ffc894da05695bffc791826104a7f0fc3f0fa609,0x3fffffffffcdf37dff798c637fff7fdeffbde6318dffffe91085080a021085015d2227c82108421105f2244217fe2e44501085e0844711841d8842f844708be2,0x36511b422b4a9135a56887f617e3289ad295a2298cf114a2318c6fdbff37cdfb39dff98c637fff718c6318c631be6318c6318da318c631bffffcc6318c6f9bff,0xc642368420a842228420a842122d099f1fd8310c624a7e2d69223185e1b04c1f846b192616b5a31843618661691afe8c6388a2288a211442188a22890228b62,0x89494852b4884210cbe30c4a10841ac6498c831906619c5495254210841585614c6d96258a108445058c4b1894c6794a52a50845d08418c6c2108621083a0c6,0x9f4b084f93e431886224d03409ff90a5214892a4a927fe4494c6824ad211292b4ad27ffff90a633ca5294c6225282213f2248c2309e21d26218c722525214a9,0x3ff4b18cffd2c633f8633ff67d9f67d3f4ffee77dcc77d4c5314c5314c5318c5314cfb98c6298c57d8d629495292a6a9bf533ecff54afff2a52949493444b089,0x3e9ffe16fc136f8120481204a5204813f8253f07c1f07c0d024090341f07c000000c633e0f83e048120f0200f8000001a0003e06258c631894a52cfb18cfb18c,0xc1798c1298c14a7494a524224484089ff93f61092948a02ffe298f13a4a40c602e9b98043013f49287f98c6b1d2002405281294a5204a5204a520ba520fa7e9,0xd0305e6310a631102408367382e0a022318c6118c230426b06c11044108421f9826305ef7bc48409ef085ef318c60bde1498c1b18c14184e0982c0982631bf4,0x2c67e0e0ff2e0ff2e0a484112c47108120486210c23184408489210220882408486304c60bc84789ef111e10bc86318c17bc363134231102311c431184310c6,0x2dff59b6b7dd673821726d64bbe10b9df77d3f77dc10842c0b02c0b02e6319f705d97043f735d9cdb394e5b96e7ffc85990b82c0b02e0a52e0d9c90fdce0e1ce,0x44b884609136b27f0fa7f0fc1294a53f4fe094a7f087edf4fdbf6ffffffd3f6a536fdac9ffed6fded6fa53f8420dfdbedfdbee739be6fa1ffc3e94f9adffdbe,0x3e8da0ac2b0bb29cb12c4a8421088a0a8421088a0b18963129ca7294a548842b5a0210bff490821084220be448842f8a22b0842f0422388c208841688a23045f,0x225fb0bff14e5394a52a1174210942117421094210865f186258842108c218842108c212781cc8420c83a348421083a30761ca92a7682a1083211b420a842108,0x4311445114461204516c45f952517f452fc43fb0bf194e53944df94ad108a5122e84b3fefb12c423093c0fa420fe3b0e54953b2a11fd9585617653978549508,0xbf617fe29ca72fcbf294a54a7e2fe92267c7f60d82f0d83f092781e82a1cfffd34710cec1a53f17fe9114a2f0d8260fc2a1e87308dfd1c45f8b651145b1145b,0x1292948522525497e927fe42a4a7295a429129290892fcbf27ffff90a729ca52959ff7d8949e07f1d874ffe9f319ea1e9fa1cbf4eca92b0ac2eca72ecbb2fca9,0x185ffcbf2fcbf2fd3b2fd25ded05fa37b2b0ac2d37fd6f65294a529109f91044a52422584f11844908922484f93e4324e4310e749c8439e0781c9ff90a5490c4,0xac2b0b04fca5294a52a5294fd296313f324c9fa4a54a5294ff4967fff6259f67d3fffe9aa7ff4d7fff67d3ffffe9294bf633f4f9b5f37f5f2fca92ff45ffcbf,0x1fffffffffffff7fffffffffffffffffffffffffffff98c6fffff4a529625296259f67d3f4fe10ffe1f87d9f2a4a92fcbf2fd85ffcbf2fd292a525ffd292a529,0x14c6314c63149631496315ffb18c57f0c6315062d8c5754c57d4c51ac6ffffff9cfffffdffffe633bfffffffffffffffe637ffffffffffffffffffffdbfffcc6,0x18cf03c0f820000000f8000f0120f03c0481896318c625294b16c5a5695ba0bfb96a6298a4b18a6314c57d8e6318a62d8a6315f67d8a5254a4abeafa96a5a94a,0x1284212927fe482529e46294a5294fd3f843ff87c094a40948120fa6094a409ffc1f07c1f07c1f00000025290252907fe94a41fba5290413f4a40d0241f0240c,0x2294e9290318039e06f9be74940907d3f014a02813f492e9b9404d25294e929601804a4c731fff2a40907f494a53a82529280a0ffffa4a0804112548124227fa,0x41f87e1f844108421ffc216b4210840208c2d083e12a43f0944108421a5021fe82188425087814a7494a61f4a53f80922ffd24227e24a2e84889ff90424a791,0x2108741d06212879ffffff04620fffffffc0007380fffed6b7ff8c79f103e200f9f1f021f84a568409e7d22fa0082880308474d6a8129425294211845f0fc21,0x43884311c631886310a101ba02840821087480a101ded0140501b8448b86e1d88281042108761d8521b84a2084210d3410eb410a04188631086250a43709441,0x3faf87ffd06dffdbff6b9cd3ea94d50c60d341d6bffffcba2f29ad51ed7b502408371e02308c22bdef7d09084086108ee1b851b104210ff41d68318c62242111,0x2c1ffc4d0b82e0b434a529ad07ffffc5fd6be21fc21f8ffad7c3ff85e16fdff687ff4ff4928be8a23e218423d5354f8bfafebe218423087f4feb5fde8a12ff41,0x3e6f98c6318d433def7bdef7bdef7bde5318c633ccf318c633ccf7bdfa16841f8fe11846116bfaffc5afe8430847ff87ff0fc5a0ebe208421ffc3ff86dff87ff,0x1ff73fed798cf7fdedb5ad6759ce739ce738c6b18c6498c6418c6d98c6618c6718c6b18c6b18c6d18c6d18c6718c6718c635ad6b7f5fd39ce718a6318c6f9a86,0x3f0882108434d04c608421f88230b5e1487e1a08210843fd07e109c21e04a1b7f5677dbf759cd734d6358da368ce33adffdbfafffee737ff31bff7b5f67b5ed,0x3e2f869f104210c3ff0fff00ffe2f07e1f87c1a7c3ffffe2fffff10fe10fc61ffc270ffe7ffc34a52941529410c211869ffd03ffd294a528308be1a04220e836,0x2f72f0bcffffffffff87ff087fdffc3feffa1fa53f0fd3f4f7ffe3fcf03fcff3ffe7ff8ff3d20781e943d287f1fc7a1fe739ce7f8be20fc7f08c2308bff0d3e1,0x3ff27d3f4ffe5fb485237e92113fbdfe4fffff27fffffd29f842812042104611fffaa6a9ff95170efe50ffe1f8537ba7ff4a529f903f4852927fe4ffffffffff,0x3f0a44108421a5021fe821b842908781287ff221252209bfa7e427d2c2788c27884f93e427c9f21be721887fa4844fef7f93ff215282149ffa7e427d29ba7e4,0x2921122bdc44f843f27ffff85290ffe44a45e2308c27c943ffe627cdff9c97b85bf290bff906117c3f08441f87e90fc81088240849ff843ff84210fc41187ff,0x108d08484086c60d22b8be8f890510c4315342d68458962242042420438c4b11962588a2512484113e4f90812048921122bdc440848921022088240849f4853f,0x29b4d289a52f4bd3ec67ef7ba53ffa525297ec67e90a529fa4285294a5f9525fdcbff97ec2ffe5a1685f97e8b8908120481210265c7860c434084318937ba448,0x12127c8108824084948043fb04210fc41f8529087e5094291042910421084290a4210a42140489087e1224250efe945ca82ed37ba5852b19fffd8965d9fdeca5,0x3e90a52208421fc3f40fff00a7ff48bf7bfc5ff843ffd3ffa07ff0ef69489014244108421a2429a0521407ff484290a42908a890ed210a44108821084290a429,0x108c085f17d02d5efb41428fa03f4210847f5ffea17bc288a23f873b143d0c6368e8415088fd088c62789e2915c41fffe1486e11269f4fc57fdc5f08689fa43f,0x3f4fffffffff4a7ffba17ff2fff4fffffa7fffffe94fffffa529fffff43d29fffcf44211ffffffffffffffffffffffffffffffffffe8ba128ba3e845f011847f,0x6216be2f88541684210b4280be21086218a87108c61084217fe2f8c4d38922f88421842240be110b62104e111842d884608b8228bffffffffffffffffffffff,0x3ff1ffe2a7c4317c54f8bf417c5f10c4311e9417fe716b42fffff1fffff8fffffc5ff885ff8be2f886218a9fffc451168211c4516f7410bff17fe2f8b421fc43,0x18c0fc3dffffd0ea88120411847ffa529d275ffefe5097ff0fe89bdd3ffc21f3102626a100a4844a524ffc903d0c6368f7b9745e7ffff9da76ffe3ffc7ffffe3,0x309be13f087e9ffd3ffe3f8f84210b3e1fb02c66038633ec0b3e1f8581607e14a7e1ffd216319f87fee0fddffc038c07fff843ffffff4ffff4fff8c7ffffffe1,0x123bdee94fd3f4ffe94fc7ffa46948ff0ffec3fdbff80ef7ba79f48ff7bfc7fe7fff4a79f1b79ffb47fffc6318fe3f8fe348fe3f0fe3f0ffc1f3e3fffffc043f,0x9710be125c451084842049104611df1a4235a415080a1080dee94211ad2509490894249ff93f0fdb56d41082a111446318c63148ee34ffe9f8effb8d3f4fd29,0x19c629495293f533ecff54affeaafabea5294910843b8ae2b884217c574889f208421104327e0217ec21085717c62e4448108430845715c570885710829088a2,0x120483c0b83e0f83e000000e0000f8189633ec633ec633e9633e967d9f67d3f4b31f6318c4a5297319f67e0cc7ff85314c5314c6314c533f86314c5318a6315f,0xe9310c939122290a249129290a5691204a5204a7e9fa537fa5294d929024104dfffb81204a5204813fba5204813f07c1c024090341f07c1f07c000000c633e0,0xc633cc6318cf7bde841104111244908227c892112242044ffc85290a41244215c4417c85114452112242044fffff21745a08a5121044890440ae449184613c4,0x2298f116459d6739ce7210e31ac63192631906318e631986319c6318c6320c6318c6318c635ad6b7d08d39ce714c6318d4318c6350cf7bdef421ef7bdef794c6,0x1044b09e230972609727ef8213e4f90d7390c43dee926889ba11727fe42a7e4292f74fc84ba6e9422f727fe44e93f2c5a4292f78f084ba6284449ffffe48ea3f,0x81224844890811021224840a04112024084890a43121222420448843124631886310dd04420582208c22087418864209f40628410a84110822117220894a104,0x3e8fa114421084212115d210844108521b883f4a424f90211048109201b07e10fc25094291042810421084290a4210a4250a021f84890850122084112e4c1081,0x7d1f47ef8c7fe8ffd1ffffe8d7fffffff7bfd0547d1f4231ffe3ffffffafc7f1423ff8a3f18fe31ffffffc7f142108da108fa3e84210841d08]) (hintWords 1024 51 [0xfb3ecfc3f19e3f0fb3ecfb650fb3ecfb3ecfb3ecfb3ecfb3ecfb3ecfb3ecfb048fb3ecfb3ecfb3ecba3ecfb0b42d0b5026742d64c2d0b5a00b42f0b4e338c12,0x1d380a02801d280ef3bc200681d0681d0781a078ef3bc1e0781a2801a2801e0681a068ef3bc1a0681a0681a069962fc2f0bd9c089a3689a12fcbf0bc2f3ecfb,0xf93e82c0b02c3e82c3d8f63d9a63d8233d8f6690f63d8f63d8f6408f63d8f669c123d8f63d8f6698bf2fcbf2fcbf2fc9c2fcbf27022695a4088205914f3bcef,0xfa3e8fc3e8fa3e9053e9053e8fa3e82c415053e8fa3d8f63d8f63d8f66a0f63d9023d9024081e490bf2fd042709c08904694fa3e8fa3f0fa3e8fa3e4f93e4f9,0x1b823967549b76d9b56d1b36c9b16b8226c1af6b9ad239895ed66545ac6adaa6a565541a92789e2fd07088fa3e8fa3e9063f0fa4150541505414fa3e90541505,0x28098267182626826099c5711c37089a26826705c0098926297d5f16854c9a098266fdbe6f5a9098222fcbf2fcbf6f4bf2fc90240902fcbf241bc6edba6e5b1,0x1d069cb0781e6c5ae0781e3781e3781e068a0068a00681a0681a06900400f43d0f4728f43d0f42409024090400f43d1b86b4f4714f43d1c97209a71c9a26826,0xa0074a0280de378cd069ca0741e0681d0781a079cd7301e0781e0681e378de7181e0781a2801a2801a0681d0681a378de2901a5a4a0069540681a0681a0741a,0x1c542422378de74890241d16d0bf2fcfb3ecfb73cfb720fb3e4f93e4f93e4f96f1b36acfb048fb321ce71dd0240e6399bb6c9aa0481d378f03781d378a073dce,0x19976dda0781e06c1b5a9567645106c1b084216fd970842108421760ea75dd63a81806555060210641b085be08421754dc06021750f072490241b52fcbf74cf0,0x1e97a01c079dd079e77981e0781e7001e079e5071e478de20781e1c41c1c41c6357f5ad571c5e10781e75871781df7781f07cdd07ddd07ddc0781e661c00781e,0x2d0b5d91c0991c0996398b1c1805b559380e0761d71c1d5380e00812307df306df248df17c1ef7b9ed0781e07923079c1079ec7ad6c5601e0781e491c1079ea,0x1f47cde3769e244021084210847508475085ff7f9fd7f02d0b42d7ece0380e00b4e02658c5f96e0b55a380e0265fa7e5f8381f7380e0764e0265f67d5f4380e0,0x21084bf2fe0444203440bf2fc21084ed084212fcbf70d1066d101d4211d421084bf2fc21440211d5101d4210842180a0108600084217099a088212fcbf7d510,0x2108421084210842c0842145916084217159c0842141c211dd07084220882208820088220882208a06085c4084227d907791db084211dc21814220882108821,0x1c60781e078a208462084218220718821800217edf779ddc08462084211882108462084620846208c213b5ed0842110422084210b0210b02c0b0210842c0b1e6,0x1b0781e07c1e07ce181a013841b29ca706c1f7741f2881b288e12885007c1f064a22896f29ca256c1b2881f07ca22881e2881b2881b2881b384a73741f6601e,0x1f37419288a2140e1834dd07e0306ca25c20c7c41f3841f384a782c1b828a7384a707c1f29c1f3841f384dd07c1f29c1f29ce181c1e3841e07c1f8241e29ca7,0x2110a0210a028840bf2fc1b06c21084a783e0e29c1f3841f384a707ce1820f329cf307ce1808dd07ca206ca23857129ca2570a207c1f288f32881b288e1384dd,0x114409020860e8360a40821085c76751445021084217f1f8409ee7a5df0845108612450211441814418060181445114502144184081214412060210841f07c28,0x1f0084222fcbf7f9fa3f02183e0b08421720fc678fc08421085fd7e4fc7bdea78018064193f0183f0180481206021060183f0180b01806018060180601845114,0xf32fcbf2fcbf2acbf2fcab3f8fe3f8fe3f8fe3e4f93e4fe3e4f90b0fe0b02c0b0f53d4f53d4f53d4f53d4f53d4f53d4f53d613048f53d4f53d50a409c9089ff,0xad37cad45d1737cdf2b4ad0781e37c1e37caa2a8df37caa2a8aa37cdf2a8aa2a8df37cdf37cac3b42110422086142fcbf2fcbf088ed2fcbf41cac2fcbf2b107,0xdf37cad2b51737cdf37d1737d1737cdf])) n56_cfg n56_l7 n56_len7 rfl (by decide +kernel)
def n56_d8_2 := [[AJ,BT,FX,II,KC,LU,NY],[AJ,FX,II,KC,MJ,NY,PC],[R,AJ,FX,II,KC,MJ,NY],[FX,II,KC,LU,MJ,NY,OF],[M,DJ,FX,KC,LU,MJ,NY],[DJ,FX,II,KC,MJ,NY,PC],[R,DJ,FX,II,KC,MJ,NY],[DJ,FX,II,KC,LU,MJ,NY,PD],[S,DJ,FX,II,KC,LU,MJ,NY],[FX,II,KC,LU,ME,MJ,NY],[AU,FX,II,KC,LU,MJ,NY],[FX,II,KC,KG,LU,MJ,NY],[FX,II,KC,LU,MJ,MM,NY],[FX,II,KC,LU,MA,MJ,NY],[M,FX,II,KC,LU,MJ,NW,NY],[M,BT,FX,II,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,NY,OY],[FX,II,JU,LU,MJ,NW,NY],[FX,II,JU,KC,MJ,NY,PC],[R,FX,II,JU,KC,MJ,NY],[S,FX,II,JU,KC,LU,MJ,NY],[FX,HV,II,KC,LU,MJ,NW,NY],[FX,HV,II,KC,LU,MJ,NY],[FX,HV,KC,LU,MJ,NW,NY],[FX,HV,KC,LU,MJ,NY],[DO,FX,KC,LU,MJ,NW,NY],[DO,FX,KC,LU,MJ,NY],[FX,II,KC,MJ,NW,NY,PC],[R,FX,II,KC,MJ,NW,NY],[FX,II,KC,LU,MJ,NY,PF],[U,FX,II,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,NY,OA],[AN,FX,II,KC,MJ,NY,PC],[R,AN,FX,II,KC,MJ,NY],[FX,GY,II,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,NY,OD],[BT,FX,II,KC,MJ,NY,PC],[R,BT,FX,II,KC,MJ,NY],[S,BT,FX,II,KC,LU,MJ,NY],[FX,ID,II,KC,LU,MJ,NY],[FX,II,KC,LU,MH,MJ,NY],[AW,FX,II,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,MN,NY],[FX,II,KC,LU,LZ,MJ,NY],[FU,II,KC,MJ,NY],[FX,IF,II,KC,LU,MJ,NY,PD],[FX,IF,II,KC,LU,MJ,NY],[DR,FX,II,KC,LU,MJ,NY,PD],[BZ,FX,II,KC,LU,MJ,NY],[S,FX,II,KC,LU,MJ,PD],[FX,HX,II,KC,LU,MJ,NY],[FX,II,KC,KH,LU,MJ,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l8_2 : LevelN true n56_T 8 n56_d8_2 :=
  levelStep_fast (nl := 282) (nx := n56_x7) (hintZip n56_h 5254 (hintWords 32 102 [0x3f80f6b80feb80fffffffffffffffffff17c5f17c5f17c5fffffffffffffffff8bff17c5f17c5f1211f1144510b9f17f42f8ae2c0be23e85f38a9a1445f16b42,0x3e10e31fc7d3808709bdd3fc7f1fc04210b02c0e18c67f0160581c57010ff1cc56b7ad535c7fffad7f5f85950e02c0b0380fd384e03fbe3090b19f861c176201,0x3f7fdff74a529ba529fdee9fa7ffbfd3fbfffcfffffffd3fe2537fdee9fa53f85edfb5e1ffdeedfdffcfdff8c62fffdffffffe94ff9cfff9fbffd7e5effc5f18,0x1844908922484f93e4324e4310e94d0844a697bd09ff90a5491044a4a5214892a4a927fe449525a24a5690a44a4a4224b72fc9ffffe42d0b4294a5fdfe94dee9,0x1824a52915ee2fb19f2a4a915ca22fd85ffcb42d12912522fa44c130504892911445114a512048109226092912682488a24a44529109f91044a53f21129613c4,0x31f5314c5258c5330c6314c6314c57d8c5318afb3ec5292a5255857d5f57d4a5298c6298c6292c6292c62bec6418c5398c5318aea98afa98a489226252962457,0x120483e9f83e0183e3f83e0000004a5234a523fa4704a4764a469481a048fe048d8c60c631fc7f180601fc0307c691f87f1a46c4b18c631294a58c631294a7f8,0xa22885f112e211444109084092260d034a748468084090800929421094e8a040231fa12921128493ff241364a1118c6291a4694a523bdc604a5204dd2948123,0xa2d9445a08bf2a45fb97e2289bf295a21fd85f8cb42d04528922108691244210922f8ee9113e4108422086480ac210b82889021086218ae2b8ae2108a210802,0xc8423684211b2a1084450841508427e2fdc484fc5ffa4452899f1fd8317c63f8982f0d83f0934a2682bd2e2308f4350e21b183288a228845108a2408a2d8862,0x1ef7a2e84210cbe30c4a10846109bdd3a421084618cc15254a0a8421084158561765d96258a108445058c4b189625894a52a50845d0842108c2108621083a0c8,0x1c6324c631cc6320c6368c6330c6338c6498c631b46318c6318c6319294a5294a5294a4c5318c637cc9318c6318c933def7bdef7bdef7bde5318c633cc6318cf,0x108c0848409294a4c2420c83884840b18c6122489051204817d091204810909124491244914631894484211110908146318c6318c6228c4494a5294a5294b9ce,0x122bdc4611d2649c43ffc691244248849114491204910c49125224fc494a522bdc45135254a443fffff1fffff892912109121091212242048409294a52960908,0x216fc136284bfb06f7fde9f87ff02d8bfffedf4d926310c64fec4ba117f39dea1fe631be7841a73b52912522424a24a522fa44948d29188631305e1b06912529,0xe7a1e96b0a02140421085f10a02ffd29113e41084220424b0be110922107e228ac210842189c2388c2109a2388c217c44488461112422610b58240904214050,0x20622090843e42420c2788c240848120427c9f21a08218873c0e421cf03c0e4ffc8586885242102121abdf44ffc87840e53b4852420721207b9f44fffff21ce7,0x3eb82d7f5fcc8321024090843ae3c38681986218c501405f469063086218a02b89081190210842189c2f885f108f13c506320484087189e2311ce2144e239c88,0x3fe1fa10c39d88421072dcb72dcb73a0bc39df8316c74169841708256e73a105fdcefc21087f18fadce5b17f832105fd7f72fffffd6b82d705e17f5ad6b82fab,0x47140701c3f0fc070fde104c20384123b407087e1084077b8ff087d23fc13080ff0fc077f8fffffe036ffff80fedfb61e80c631fc701c07e1f8701f87e1ffc3,0x288a39ce77cdf318c6318cf319ef7bdef79de77c04210e0210a174889f2084211043220421085717c62d44481084310c473885730847108c225c423888210857,0xe13182f6bec24204ff843f6bcc67bc2dfbded0942d695ed09ac6b1916704c170842308d6b5ad437cc6098c64210847d14739cef9be6318c685ad029be842108,0xc6319ef7bd024083f6fc360a022358d6120c23042eb5be1a7ec1f890140be1685c1705a1fd3ff304df35029b7c3ffa4251202816c3e0b02c0f825ffcc1f9be6,0x1ef6bda6358c6358c842106419d6739ce718c6319c642108318c6318c6318c8318c631ad6b5b66a1908423e8739cef98c6319ef7bde6318c679908421ef7bdef,0x10843def7bde6318d6b5adf350d442108439ce718c637ccf7bde8ba2cefb7eeb3908c1ac6b1906d19c675bffb7d08fb5ce6fe86f9a8f6becf4222ffb9ff6bcc6,0xa92a1112fd85ffca633d254977b46d0561585d98c5294a531ac63192642108320ceb39ce730c6318ce32108418c6318c6318c6418c6318cf7bde5318c633cc8,0x1df77f0e739ce742d687dcc73becffddf7631ffff1f77ddf73b2e767ee6bb39b6730fe5df77fb9cfff5cfff9cb72d45d0967fff62588460d6324c8368cc338ad,0x3f6fc1bfb7edf6ffffffffffffedfb5ce736d6fdbfeb5fffbc3ff837cdf35bffb7ceb39df6399f7393ffd9ce77fe9739df77dcefdbf0743eefbbee77ddf739df,0x8482108413ff218c6314c62188f33c847a108411fffbc86318cf7bde9fdad6fa61fb7e1087ff0fc2d6fdbf0fde1085ad0fd936b7d3ffdbf6bdffffdff0fdbf0,0x1af698c44c104422e4b1184613c43c0c4318e4b58a42dbe4b58a42bda4358864190422184310c47109623884f93e4318c6210c6318c4ffc9b314c62189f37cd0,0x20729da429210390903a11127ffff90e739cf43d10822090712c4fd9c427c9f218c43120641a04ffc9021217422e4ffc9031a0f6909683d08893ffffc8f319ef,0x1df8417f833ec843fd5c3ff5c3e841108b90c44c10822090613c46120424090213e4f90d0390c439e07210e78210727fe42c2842921084094242e845c9ff90f0,0x3fff7a1ff43d087f1087ddfc7e1f861cb7416e5b978739df82f0e762108431ffe20b77dcbc2f0e5ff1cc2d705ae0bffeab5ad6bfaff8833ec743e9843f0827ee,0x1e1285ad2bda1fc3f087e1fbc210fc3f084217ffef0fc3f0ffe1f87ffffffffffdbf6a610fc209fda1f843ff827e9843edfc3fcfc3f0c42fffdff087fdef7b9e,0x5a107edf86c168446b1ac2d1846085d6f869f0d04117c210843f304c60a6df0ffe90d0480a0470f82c0b03e097e6098c7098c17b5f6135e27fc21fb5e633c3f,0x3e425a0c2788c25884b12c427c9f218c721887818c43120681a04ffc85b7c8525ad0f909687ef7f93ff240c6815ed21496b3c8483eef693ffffc8f319ef6bdb6,0x30e73bee739ce742d687ff8c7feeffdcecb9d9fb9aece6d9cc338cb73ffe72dcb5ce67d8e77d2e77ece4fe0e739dffb99f639dfee5dffe5df3188881c8825ad0,0x3e387ff0fdbf01dfe3ffffffb7ed4c2c3b592384076b7ff648d36b0dbfb0dbfb0dce70c631c07f1b46d1b5a3fb4761f86d1d86eb39ce739ce85ad0fbbeefbbee,0x2057c03010843b0a021085f1dd2227c821084410c8810842170511204210c4315ce2118c21084215c471184238897108c2240761fe1f85e10b7e0385ad01fef7,0x2100a42d088d032450308c10b9300c121a0822f842108526098c12a4e184121f890140a01f0581606012a4c1318e13182f83d226bc4ff843f6bcc67852f0942d,0xc27407070c4318982f0d83808d0340c2818c230910318e21b8c380a021084228b4228a02189c2808c27c1f015de2289b02be021fdcff8de633c4d7892280830,0xc8338ce8421042108c39d8818d07c5f1421087c62f8c5e633df17c52842208420c6361084310841d06318c847d08415084450841508442028404881c5082446,0x108320e8421083a2c7b1e16b43682a108423e8a210842288c63183dac73c4f12a10842228421088a0f189e3139ce73c4f144108421d0841d042108340d031906,0x7015842a0854114541145610c5f11c5611ec780bf73fc45136c53d843ffcff19ce738a871211641909422c84210842216b5ad0621084230842108c220781cc8,0x231fffffffffffffffffffffffffffffffffbfff7fdff7fdff7fdff61615ac2440c2b592239c50b0ed618bc31f84c1786c1d8503c0e239ec71184739ac710cf6,0x27f9826d1c284063c8a44840a3f087fc8ea3f0a621285bc2c5a110908409220a038be34846928205044108846b4542524225084209ff9216b40848a1118c631,0xa040231fa1292112842104ffc904d924246318a048107fcf852140449fe9224205a087e9f87e908901408210843f4853f0953f0ffe9094480a05b0f82c0b03e,0xc631be67bdef7a10f7bdef7bcc6319ef7bce631ac6318e631906319c631986318c637cc6314c633cc6314c63212842109430080253a4234822104024844213a,0x84108421105f2685a12084409081123ffc4918c6228c45b45c88b8884212e4b90441122489116441d6739ce7210e358c6318c8318c6318c685ad0d211a739ce,0x4115c21084290a4254a037ba437120281243e0b02c0dc27b9826b9c3fb8537ba457b8bff087fffffff0a521285b72dee1421042108220c882110242044ffc88,0xc6718c6342d685ef7bb9ce76cc5318c637cdf37cc6318cf7bdef7bdef7bdef794c6318cf318c633ccf7bde915c41bdee1486e1126f748af717c21fa6e1ba437,0x85ad0759ce739ce738c6b18c6398c6418c6b98c6618c6718d6318c6318c6b98c6]) (hintWords 1024 51 [0x2143d421048ad85861854ad45cdf45cdf45cdf2b4df2b5173ccf32b4f337caa184aa45caa5c8ad2a95d184aa37cdf2a8f32a91745cad2b4df2a8aa45cad37caa,0x1063f11d4751d3f8fe4751d4191d3f11d474fe3f8fe3f8fe0611d3f91d3f8fe3f8fc0b1060b02c0b11d4742c3f8fe3d4f53d6153d4f53d6173d4f53ad0a40823,0x212fcbf3f0f93e4f93e4f9060120b02c3502c0b10240902860b10b902408210482c0b0b12c42c08422088bf2fcbf2fcbf2fcb12c4bf2fcb13f8fe858fe3f8fe,0xb92e61b868413b41e866077281d074412ccb3078ed0741d0891547d9f2c480200b1454b12011508c2a0882108821084210842c0b0210842108421084b108822,0xfb3ecfb3ecfc3ecfb3ecfb3ecfb3ecfb048fb3ecfb3ecd53ec2d0b42d409024082d0b61c0b4b20b4ec04902408200781e088bf2fcbf2fcbf2fcb22fcbf2ca08,0x2260b2255d5600b12407a2488e2288516661cd7b17457e097322087e1907916661cd0781e078ed87a1d0781e081eb5cd5e0781e825cc0781e0781e088b23ecfb,0x1053e8fa41505414fa3e8fe3f8fa3e905414f63d8f68a0f608cf53d4f53d4f53d8f63d8f63d8f63d6253d8f688e1f3d4f5829ce3d8f689c123d8f63d4f53d8f6,0xbf2fcbf2fcbf2ccbf2fcb33b4bf2fcbf2fe2a8a4bf2fcbf2fcfa3e8fe3f8fe3e8fa3e8fa3fa263e8fa892203f8fe82dcf3e8fa41505414fa3e905414fe3f91d,0xfc3f8fe3ecfe3ecfe3f8fe3ecfb3ecfb3f8fe3d4f53d4f53d4f53d5028acf53d502408f53d4f53d4f5408f53d4f5048f52fcbf2fcbf2fcbf2dcbf2fcb78a0bf,0xbf3b61b4420c2fcbf2e4bf2fcb98be2e868f37c4f33b62d8b0f35d9613ccfe3f8fb3ecfe3ecfe3f8fb3f0fb3ecfb3ecfe3f91d3ecfb3ecfb3ecfb3f8fe3f8fb,0xfa3e8fa85a0f3e8fa41505415053e8fa41505414fa8bd05414fa414f63d8f63d8f640a1583a0d3d8f68c0f63d8f63d8f63d8f68b8f63d8f6048f6088bf2fcbf,0xbf08c2308c2308c2308c238c22b89e1c08c2308c238621784e12741a869da0048124b4238e6388de368d6340b4b92e4b90b4b98ce322c8b2846310bc2f2e422,0x8f23b74c7641c221d8ac2b07641cac1d9072fcbf2fcbf2fda38e8212fcbf08421441103b421749a2088210851008421440bf])) n56_cfg n56_l7 n56_len7 rfl (by decide +kernel)
def n56_d8 : List (List Nat) := (n56_d8_0 ++ (n56_d8_1 ++ n56_d8_2))
theorem n56_l8 : LevelN true n56_T 8 n56_d8 := (LevelN_append n56_l8_0 (LevelN_append n56_l8_1 n56_l8_2))
def n56_x8 := toC16 n56_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len8 : 180 = n56_d8.length := by decide +kernel
def n56_d9 := [[FG,FX,II,KC,LU,MJ,NY],[CJ,FX,II,KC,LU,MJ,NY],[FL,FX,II,KC,LU,MJ,NY],[BE,FX,II,KC,LU,MJ,NY],[FQ,FX,II,KC,MJ,NY],[BB,FX,II,KC,MJ,NY],[FT,FX,II,KC,LU,MJ,NY],[AA,FX,II,KC,LU,MJ,NY],[FX,GQ,II,KC,LU,MJ,NY],[FX,II,KC,LR,LU,MJ,NY],[BN,FX,II,KC,LU,MJ,NY],[CS,FX,II,KC,LU,MJ,NY],[FX,HK,II,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,NQ,NY],[AJ,FX,II,KC,LU,MJ,NY],[DJ,FX,II,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,NY,OR],[M,FX,II,KC,LU,MJ,NY],[FX,II,JU,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,NW,NY],[AN,FX,II,KC,LU,MJ,NY],[BT,FX,II,KC,LU,MJ,NY],[FX,II,KC,LU,MJ,NY,OZ],[O,FX,II,KC,LU,MJ,NY],[FX,II,KC,MJ,NY,PC],[R,FX,II,KC,MJ,NY],[FX,II,KC,LU,MJ,NY,PD],[S,FX,II,KC,LU,MJ,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l9 : LevelN true n56_T 9 n56_d9 :=
  levelStep_fast (nl := 180) (nx := n56_x8) (hintZip n56_h 2848 (hintWords 32 102 [0x3fdeb7fd6f1bc6b68da368da35ad697e5f9785f97a5695a5a15a5695a5697ad2f5a5695bd2ecbbe97e5eb7e5eb7e5eb7e5eb7a5eb7a5eb685fb7e5a37fd2ef65,0x3ff6259f67d346a5b46d3ec67ca92a4bb2ecac2b0bb2ecad2a4ad2b4bd617bf2b4addf4bb2ecbf4ecbf4ecbfdecbfdecbd66cbd66cb4decb4decbbd97bb2f3fc,0x21ff7fcf3bcef3bcef3bcf0a5214a529efffc77bce769e0769da7efcfdf50f43d3a73b4edfbe87fbe87fbe87fbe87ebe87ebe87a50f47ecfb7d0ffa1d3fe259d,0xe6398e6398f6fd2d4d6bed739a7318e7eb7e7b1da76f4fd71ffdeb69f3fcd439da76fcff37cff37cff37cff374ff374ff37fe6f9f66d9fe6a50f0ff210efbff,0x3fdff7fdff7fdff7ffefffffffffffffffffffffffffffffffffdfffbfff7ffefffdfffbfeffbffffbfffffdff7fdff7fdff7fdfffb6feaceeb7eeb39ae698e6,0x23fec63d6c7ad8b62d8b62dfc7adfc7adff63d8f5bd8f5b48fdbf8d1bf8edbb8f5bdec7fffffffffffffffffffffffffffffffdff7fdff7fdff7fdff7ffefffd,0x23fef5b16c5b16c5bfbf51fbf51fea3b8ea3b8ea28dfa3eda23fdda37dea3bd8c7f1ff7adff5bc8c5adfb7ed8c7ed6b5bfffffffc63ffb7bd6fdadfc5b16f63d,0xfff50fbd9e94a1fe781fe7f9fff3ffc739ce7d9e943f4ff3d0e8ba2f8eb7f8be108c5fedbb508d37186dfffbffe847fedc61bf6b7f1eb7f1bffb1ea3b1ec7b8,0xd4decad2a4ad2b4bf617fff9766d9ba5298cf294a587ff087fdffc3feffa0781e87a1fc7f1e1fa5370a6e9bfd3dfdfb67a529bdfe143fe143fe943fe943f7d4,0x35f3535f351df351dd36f66a52947fcd47fcc9fe92cfffec4b3ecfecdf4ecdf4ecdfdecdfdecdf66cdd61ac649a9af9b46619dba18a92a4bb2ecac2b37b2ecbb,0x37bd97acd97ecd969b3ef65e9765f9765b7f5677dbf759cd734d6358da368ce33ad4ddb7add36e7369bdecd4a3dafb3daf6bfee7fdaf319efdbdb4b7cd4b7cd4,0x29fdefffff7ffff7e9ffd2cffbec4b3ccf24f03d287fd0fe3b0e5fa7654ecbb2ff6561594def65d9cbf2a4bf2fcbf617fe29ca7294a5fa765fa765fff7bd97ff,0x3ffffffffffffffff4fd3ffa7ff4fd3f4dffffdff7bffffbdeffbfff74dfe9ffffffffffbdefbffffffefff4fd3fffffffa53fffffffffffffffffffffffd3ff,0x11f4a2e84efe867fff627ecda368eb18846134d269bda368a6f4846bec67ca92a77b2ecbb47f7b2b0ac2ecbb2f0a9f9768da3a52a1112fd85ffcba2d0a5297ff,0x118bd357fe91f46b58c52ffddffbded1ffef18e6f5ba4791bc7e847e31fe23fe4751a4771e7eff47eff46f68ee3e8fe3a8a6be8fea88ffffd8fd1f8f51b47d3b,0x294a7d8cf97e9d953fdef65decac2b365d969b2fca92fcbf2fd85ffcb42d0a5297e9d97e9d97fbdf59b2fd9b2d37b2d37b2ef65e9765f976545d17c7f9fc5f08,0x3ec4b3ecfd37b2ecb4da6944d294a7d8cfef65d9769fed3b2ecbfd958566cbb2d37f2ecbb2f4a5f9525f97e5fb0bff9685a14a52a7ff4b3fffb12cfb3e9a5134,0x3e9fa7ff4fd3ffa689fd13ffa7ffffffffffffa7ff4fa53fded3f4ffff4fffd4ffff4f7f44ffff4d29ffa7a9fffe9eff7f4ff7b2ecbfda7ff4fd9b2ecbd633ff,0xffa6bbea1ffea1e943c2948535aa7bfff1f5a3ecf4d6f5439fe781f47f9fff3ffc739cf43f4ff3d0e7a1e89ffd29fffff4fffffa69f4fe9fa7e9fa7f69da7e9,0xce33adfa5bffdd3e6d9bffffe9f423ff6b9cdfd0df351ed7dbeff9be6ebde8445ff73fed798cf7b5ed87f5087fdffc3feffa0781e9aa1ff4d78fe3fe143fe14,0x10889ff83ffc739ce7a1e9f8511f8511fa23b8a23f8a22943d29b46e94474f447cf447cdfb7cdfb22e8b528877dbf75beee9be6eb9c8460d635bff37cd447e9a,0x1cffb5e633ded7b7f6f9bf6f9a94d75df37ddd37fe6fff66dd3e6ebfe6fbfe645d1087fdfc43084620781ff4d51143f8f83c29485108a7b18f50faa68e7e1e07,0x3f48535afb5ce6c0c687dff37cdd7bdaf83daf6bfee7fdaf319ef6bdb6feacefb7eeb39ae69ac6b7e9af9a9a338ceb7e96a7f5affdae73686351ed7d9ed7b5ff,0xf43d3f487ed43fed43f6d43fed43d287a5b67dda87e9e87f9e87a521f87cdf37e10fea1f774df375cefb7ee839ae6ffe6f9a90fd20681a06719db87cdb37e10,0x3ffffffffffffffffffffffffffffffffffffffffffffffffc3ff843feffe1ff7fdfa4290a1ec7b1ec7b1e14a4294a53dfff8f6b1cff3c0ff3fcfff9ffe39ce7,0x23fc47fc8ea3c8f23cffffffffffffffffffffffffffffffff7fdff7fdff7fdff7fdfffffeffbfeffbfeffbfef7bfeffffffffffffffffffffffffffffffffff,0x2ffff6ffffefdffff7ffd1f47efffdff8ea3e8ee31fe7f17c2118fea88fa29abff57d211ad631cdffe8da3ffbfff7fa11fe631cfeb5ffc7a8fa3b18f2378a111,0x3ffbfeffbdfffffeffbdff7ffeffbdfffffff7ffeffbdffffffffffff7ffeffbdffffffffffffffffffffff7ffefdbffffbf7f4bffffbd3ffbeffb]) (hintWords 512 56 [0x94c42814118504614980525e140a0502414970504610168b45a2d168b4462396cb0282316040582c160b0582311cae54231184046239488c4728938524c12,0x1188c46231188c47409fcfa7a231188c473c9dcea73389bcda6a120904846129a04824129884824120904824129988c2412090482412090482412118404732,0xa9546a14f0908c46120a53a9a231188c46231188c474ca5d2a92231188c4748a3d1a8b44a1d0a8212090482412090482412118482412090482412090482423,0x9b0b02566b2d92c62d168b6c5611688ec15faf0405f58a7d045b3509040462311d76b95bad566b012094d0462309052af561188c202311d5446231188ea953,0xc4c8301894848318009062ff7ebedf2f77abcde12159a85127023bbddaeb74b98402572b8dc28737b78aadc2008048296db60b2d62c165a84769b4042cf42,0xca64f24188a647218f10e0b038e8a062f161118871b8cc5e2846210c04228108a06313881061f0d85c260e4982c0860421810862b75a0c54aa218a28603139,0xd2e9347a2d0c5b0581ae54e8f3b11e833e2308042dd9e91e0b0212096744724ce0b33610160b31c12a34e85821cd6644221cc0632f140c45031140c0872d95,0x76841db6f76eb84623093b424ed11eb7582311840462c118b0582c1608f1e121188c4623118b357aad48b3502c160b059a78b2c6bb54a44f05823d348c2012,0x168b56555a48b67a121188c46691188e1c69871a447b2d89a61ced11e9f4391c8438d379b108cd269119a44669119a4d2233488cd26911ec340edd7e35da10,0x1008040120a7138620a5cfc47c292840242ae0f0047bfdf04020201008369b1deef2ddbbdd6e771a2c9e4af56709050254a9f6df6db5168b45bb411ecc4010,0x150b45a231188c462d1188f9dcd0804b9820e072c46100808c462a150a8476fe508f2c120a0484623e4f238e20106cb4795ca53280231071854100849441c5,0x1188f8fc3df6d61c100843846231188f51a4cde5ef770b5d8c46101184021cf8708c20120904024120804820120804820120804820120808c4623118b45a2d,0x1188c4623e47137fb61188c4623d4e973998be5c6d9640904824120904824121184824120904824120904824120904a1c100843846231188e1c10084384623,0x119944623ea08c46101104044201175845d51163444121104845d41188c4623ea08c46100808c47d3e008fa5a0e8f404623d5666fb650904846231188c4623,0x221175046233288c470e3288c47c9db9961d0e3288c47abcd1961d0e32dfae56db308cca651199446653288cca65119944665])) n56_cfg n56_l8 n56_len8 rfl (by decide +kernel)
def n56_x9 := toC16 n56_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len9 : 28 = n56_d9.length := by decide +kernel
def n56_d10 := [[FX,II,KC,LU,MJ,NY]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_l10 : LevelN true n56_T 10 n56_d10 :=
  levelStep_fast (nl := 28) (nx := n56_x9) (hintWords 512 56 [0x8704a1c1287048473a9c88e71379b4d4250e8704847349988e6531984bc250e8704a5d2d964ac24230908c252a094a425280904a4e12094982525094902523,0x11cfa7a2311cf0253b]) n56_cfg n56_l9 n56_len9 rfl (by decide +kernel)
def n56_x10 := toC16 n56_d10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_len10 : 1 = n56_d10.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56_L : LowN true n56_R n56_T 11 :=
  lowSearch n56_B n56_l10 (by decide +kernel)

def raw : Nat := 14974192807666980159
def wit : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [14, 13]⟩, ⟨.not, [15]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [17, 16]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n56_T) (V := 13) (p0 := 0) (p1 := 9) (p2 := 25) (p3 := 29)
    (by decide +kernel) (by decide +kernel) n56_B n56_L h hlt
end PEqualNP.Outside.V_meta_127878__k13
theorem PEqualNP.Outside.V_meta_127878__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974192807666980159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974192807666980159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127878__k13.upper, PEqualNP.Outside.V_meta_127878__k13.lower⟩
