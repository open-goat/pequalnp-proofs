import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127993__k12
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

theorem levelZero {T : Nat} {l : List (List Nat)}
    (h : l.all (fun s => decide (W T ∉ (s.map W).toFinset)) = true) : LevelN true T 0 l := by
  intro s hs k hk run
  have eq : k = 0 := by omega
  subst k
  have hmem : W T ∈ (s.map W).toFinset := run.1.symm ▸ Finset.mem_singleton_self _
  have hnot : W T ∉ (s.map W).toFinset := of_decide_eq_true (List.all_eq_true.mp h s hs)
  exact hnot hmem


def w0 : Nat := 0x22aa000022aa

def w1 : Nat := 0x30f0000030f0

def w2 : Nat := 0x50dc000050dc

def w3 : Nat := 0x808000008080

def w4 : Nat := 0x880000008800

def w5 : Nat := 0x888800008888

def w6 : Nat := 0xa0a00000a0a0

def w7 : Nat := 0xaa000000aa00

def w8 : Nat := 0xaaaa0000aaaa

def w9 : Nat := 0xc0c00000c0c0

def w10 : Nat := 0xcccc0000cccc

def w11 : Nat := 0xc00cc000c00cc

def w12 : Nat := 0xf0000000f0000

def w13 : Nat := 0xf00a0000f00a0

def w14 : Nat := 0x3f0000003f0000

def w15 : Nat := 0x4c00cc004c00cc

def w16 : Nat := 0x88888800888888

def w17 : Nat := 0xa000a000a000a0

def w18 : Nat := 0xa0a0a000a0a0a0

def w19 : Nat := 0xaa00aa00aa00aa

def w20 : Nat := 0xaa88aa00aa88aa

def w21 : Nat := 0xaaa0aa00aaa0aa

def w22 : Nat := 0xaaaaaa00aaaaaa

def w23 : Nat := 0xaf00a000af00a0

def w24 : Nat := 0xbf00a000bf00a0

def w25 : Nat := 0xc0008000c00080

def w26 : Nat := 0xc000c000c000c0

def w27 : Nat := 0xc030f000c030f0

def w28 : Nat := 0xc0c0c000c0c0c0

def w29 : Nat := 0xcc000000cc0000

def w30 : Nat := 0xcc008000cc0080

def w31 : Nat := 0xcc00cc00cc00cc

def w32 : Nat := 0xcc4ccc00cc4ccc

def w33 : Nat := 0xcc88cc00cc88cc

def w34 : Nat := 0xccc0cc00ccc0cc

def w35 : Nat := 0xcccccc00cccccc

def w36 : Nat := 0xec00a000ec00a0

def w37 : Nat := 0xf000a000f000a0

def w38 : Nat := 0xf000f000f000f0

def w39 : Nat := 0xf050f000f050f0

def w40 : Nat := 0xf0a0f000f0a0f0

def w41 : Nat := 0xf0c0f000f0c0f0

def w42 : Nat := 0xf0f0f000f0f0f0

def w43 : Nat := 0xff000000ff0000

def w44 : Nat := 0xff008000ff0080

def w45 : Nat := 0xff00a000ff00a0

def w46 : Nat := 0xff00c000ff00c0

def w47 : Nat := 0x30f0000030f0000

def w48 : Nat := 0x808888808088888

def w49 : Nat := 0x888088808880888

def w50 : Nat := 0xa00aa000a00aa00

def w51 : Nat := 0xa0a0a0a0a0a0a0a

def w52 : Nat := 0xa0a8a8a0a0a8a8a

def w53 : Nat := 0xa0aaa0a0a0aaa0a

def w54 : Nat := 0xa0aaaaa0a0aaaaa

def w55 : Nat := 0xaaa00000aaa0000

def w56 : Nat := 0xaaa0aaa0aaa0aaa

def w57 : Nat := 0xaaaaaaa0aaaaaaa

def w58 : Nat := 0xc000c000c000c00

def w59 : Nat := 0xc008c000c008c00

def w60 : Nat := 0xc00cc000c00cc00

def w61 : Nat := 0xc0c00000c0c0000

def w62 : Nat := 0xc0c0c0c0c0c0c0c

def w63 : Nat := 0xc0c4c4c0c0c4c4c

def w64 : Nat := 0xc0c8c8c0c0c8c8c

def w65 : Nat := 0xc0ccc0c0c0ccc0c

def w66 : Nat := 0xc0ccccc0c0ccccc

def w67 : Nat := 0xcc0cc000cc0cc00

def w68 : Nat := 0xccc00000ccc0000

def w69 : Nat := 0xccc0c0c0ccc0c0c

def w70 : Nat := 0xccc0ccc0ccc0ccc

def w71 : Nat := 0xccc8ccc0ccc8ccc

def w72 : Nat := 0xccccccc0ccccccc

def w73 : Nat := 0xf000f000f000f00

def w74 : Nat := 0xf003f000f003f00

def w75 : Nat := 0xf005f000f005f00

def w76 : Nat := 0xf008f000f008f00

def w77 : Nat := 0xf00af000f00af00

def w78 : Nat := 0xf00cf000f00cf00

def w79 : Nat := 0xf00ff000f00ff00

def w80 : Nat := 0xf0f00000f0f0000

def w81 : Nat := 0xf0f08000f0f0800

def w82 : Nat := 0xf0f0c000f0f0c00

def w83 : Nat := 0xf0fa0a00f0fa0a0

def w84 : Nat := 0xfff00000fff0000

def w85 : Nat := 0xffff0000ffff000

def w86 : Nat := 0x131f0000131f0000

def w87 : Nat := 0x135f0000135f0000

def w88 : Nat := 0x1f1f00001f1f0000

def w89 : Nat := 0x1f1f0c001f1f0c00

def w90 : Nat := 0x1f1f4c001f1f4c00

def w91 : Nat := 0x2020202020202020

def w92 : Nat := 0x2020a0a02020a0a0

def w93 : Nat := 0x20a020a020a020a0

def w94 : Nat := 0x20a0a0a020a0a0a0

def w95 : Nat := 0x20a0aaaa20a0aaaa

def w96 : Nat := 0x20aa20aa20aa20aa

def w97 : Nat := 0x20aaa0aa20aaa0aa

def w98 : Nat := 0x20e020e020e020e0

def w99 : Nat := 0x20e0a0a020e0a0a0

def w100 : Nat := 0x20e0a0e020e0a0e0

def w101 : Nat := 0x20ec20a020ec20a0

def w102 : Nat := 0x20ec20ec20ec20ec

def w103 : Nat := 0x20f0a0f020f0a0f0

def w104 : Nat := 0x2222222222222222

def w105 : Nat := 0x2222aa222222aa22

def w106 : Nat := 0x2222aaaa2222aaaa

def w107 : Nat := 0x22a2a2a222a2a2a2

def w108 : Nat := 0x22aa000022aa0000

def w109 : Nat := 0x22aa22aa22aa22aa

def w110 : Nat := 0x22aa880022aa8800

def w111 : Nat := 0x22aaa2aa22aaa2aa

def w112 : Nat := 0x22aaaa0022aaaa00

def w113 : Nat := 0x22aaaaaa22aaaaaa

def w114 : Nat := 0x22ee22ee22ee22ee

def w115 : Nat := 0x2a002a002a002a00

def w116 : Nat := 0x2a22aa222a22aa22

def w117 : Nat := 0x2a2a00002a2a0000

def w118 : Nat := 0x2a2a2a2a2a2a2a2a

def w119 : Nat := 0x2a2aaa2a2a2aaa2a

def w120 : Nat := 0x2a2aaaaa2a2aaaaa

def w121 : Nat := 0x2aaa2aaa2aaa2aaa

def w122 : Nat := 0x2aaaaaaa2aaaaaaa

def w123 : Nat := 0x2f22af222f22af22

def w124 : Nat := 0x3030303030303030

def w125 : Nat := 0x30f0000030f00000

def w126 : Nat := 0x30f000c030f000c0

def w127 : Nat := 0x30f020a030f020a0

def w128 : Nat := 0x30f030f030f030f0

def w129 : Nat := 0x30f0b0f030f0b0f0

def w130 : Nat := 0x30f0c00030f0c000

def w131 : Nat := 0x30f0f00030f0f000

def w132 : Nat := 0x30f0f0f030f0f0f0

def w133 : Nat := 0x3232323232323232

def w134 : Nat := 0x3333000033330000

def w135 : Nat := 0x3333202033332020

def w136 : Nat := 0x3333cc003333cc00

def w137 : Nat := 0x333f0000333f0000

def w138 : Nat := 0x333f2020333f2020

def w139 : Nat := 0x33bf20a033bf20a0

def w140 : Nat := 0x33bf22aa33bf22aa

def w141 : Nat := 0x33ff000033ff0000

def w142 : Nat := 0x33ff00a033ff00a0

def w143 : Nat := 0x33ff00c033ff00c0

def w144 : Nat := 0x33ff20a033ff20a0

def w145 : Nat := 0x33ff22aa33ff22aa

def w146 : Nat := 0x33ffc00033ffc000

def w147 : Nat := 0x33ffcc0033ffcc00

def w148 : Nat := 0x33ffff0033ffff00

def w149 : Nat := 0x3f00ff003f00ff00

def w150 : Nat := 0x3f3f00003f3f0000

def w151 : Nat := 0x3f3f0c003f3f0c00

def w152 : Nat := 0x3f3f20203f3f2020

def w153 : Nat := 0x3f3f2c203f3f2c20

def w154 : Nat := 0x3f3fa0a03f3fa0a0

def w155 : Nat := 0x3f3fc0c03f3fc0c0

def w156 : Nat := 0x3fbf00a03fbf00a0

def w157 : Nat := 0x3fbf20a03fbf20a0

def w158 : Nat := 0x3fff00003fff0000

def w159 : Nat := 0x40c040c040c040c0

def w160 : Nat := 0x44cc000044cc0000

def w161 : Nat := 0x44cc444444cc4444

def w162 : Nat := 0x44cc44cc44cc44cc

def w163 : Nat := 0x44cccccc44cccccc

def w164 : Nat := 0x4c004c004c004c00

def w165 : Nat := 0x4c44cc444c44cc44

def w166 : Nat := 0x4c4c4c4c4c4c4c4c

def w167 : Nat := 0x4c4ccccc4c4ccccc

def w168 : Nat := 0x4ccc4ccc4ccc4ccc

def w169 : Nat := 0x4ccccccc4ccccccc

def w170 : Nat := 0x5050505050505050

def w171 : Nat := 0x5050f0f05050f0f0

def w172 : Nat := 0x50dc000050dc0000

def w173 : Nat := 0x50dc50dc50dc50dc

def w174 : Nat := 0x50f050f050f050f0

def w175 : Nat := 0x5555440055554400

def w176 : Nat := 0x55ff000055ff0000

def w177 : Nat := 0x55ffaa0055ffaa00

def w178 : Nat := 0x5f005f005f005f00

def w179 : Nat := 0x5f5f00005f5f0000

def w180 : Nat := 0x5f5f40405f5f4040

def w181 : Nat := 0x5f5f4c005f5f4c00

def w182 : Nat := 0x5f5f4c4c5f5f4c4c

def w183 : Nat := 0x5f5fa0a05f5fa0a0

def w184 : Nat := 0x5fff00005fff0000

def w185 : Nat := 0x6ca06ca06ca06ca0

def w186 : Nat := 0x70f070f070f070f0

def w187 : Nat := 0x7777000077770000

def w188 : Nat := 0x77ff000077ff0000

def w189 : Nat := 0x7f7f00007f7f0000

def w190 : Nat := 0x7fff00007fff0000

def w191 : Nat := 0x8000800080008000

def w192 : Nat := 0x8080000080800000

def w193 : Nat := 0x8080808080808080

def w194 : Nat := 0x8080aaaa8080aaaa

def w195 : Nat := 0x8080cccc8080cccc

def w196 : Nat := 0x8080f0f08080f0f0

def w197 : Nat := 0x80aa80aa80aa80aa

def w198 : Nat := 0x80cc00cc80cc00cc

def w199 : Nat := 0x80cc80cc80cc80cc

def w200 : Nat := 0x80f080f080f080f0

def w201 : Nat := 0x8800000088000000

def w202 : Nat := 0x8800880088008800

def w203 : Nat := 0x8800aaaa8800aaaa

def w204 : Nat := 0x8800cccc8800cccc

def w205 : Nat := 0x8800ff008800ff00

def w206 : Nat := 0x8888000088880000

def w207 : Nat := 0x8888008888880088

def w208 : Nat := 0x8888080888880808

def w209 : Nat := 0x8888888888888888

def w210 : Nat := 0x8888f8f88888f8f8

def w211 : Nat := 0x8888ff888888ff88

def w212 : Nat := 0x88aa00aa88aa00aa

def w213 : Nat := 0x88cc00cc88cc00cc

def w214 : Nat := 0x88ff000088ff0000

def w215 : Nat := 0x8a0a8a0a8a0a8a0a

def w216 : Nat := 0x8a8a0a0a8a8a0a0a

def w217 : Nat := 0x8c0080008c008000

def w218 : Nat := 0x8c0088008c008800

def w219 : Nat := 0x8c008c008c008c00

def w220 : Nat := 0x8c0c8c0c8c0c8c0c

def w221 : Nat := 0x8c8c0c0c8c8c0c0c

def w222 : Nat := 0x8f008f008f008f00

def w223 : Nat := 0x8f00ff008f00ff00

def w224 : Nat := 0x8f8f00008f8f0000

def w225 : Nat := 0x931f8000931f8000

def w226 : Nat := 0xa000a000a000a000

def w227 : Nat := 0xa020a020a020a020

def w228 : Nat := 0xa0a00000a0a00000

def w229 : Nat := 0xa0a000a0a0a000a0

def w230 : Nat := 0xa0a02020a0a02020

def w231 : Nat := 0xa0a08000a0a08000

def w232 : Nat := 0xa0a08080a0a08080

def w233 : Nat := 0xa0a0a000a0a0a000

def w234 : Nat := 0xa0a0a0a0a0a0a0a0

def w235 : Nat := 0xa0a0aaaaa0a0aaaa

def w236 : Nat := 0xa0a0b0b0a0a0b0b0

def w237 : Nat := 0xa0a0b0f0a0a0b0f0

def w238 : Nat := 0xa0a0ececa0a0ecec

def w239 : Nat := 0xa0a0ffa0a0a0ffa0

def w240 : Nat := 0xa0aa00aaa0aa00aa

def w241 : Nat := 0xa0e08000a0e08000

def w242 : Nat := 0xa0e0a0a0a0e0a0a0

def w243 : Nat := 0xa0e0a0e0a0e0a0e0

def w244 : Nat := 0xa0ec00cca0ec00cc

def w245 : Nat := 0xa0eca0a0a0eca0a0

def w246 : Nat := 0xa0eca0eca0eca0ec

def w247 : Nat := 0xa0f000f0a0f000f0

def w248 : Nat := 0xa0ff0000a0ff0000

def w249 : Nat := 0xa222a222a222a222

def w250 : Nat := 0xa2a22222a2a22222

def w251 : Nat := 0xa2aa8000a2aa8000

def w252 : Nat := 0xa2aaa000a2aaa000

def w253 : Nat := 0xa8a08800a8a08800

def w254 : Nat := 0xa8a0a8a0a8a0a8a0

def w255 : Nat := 0xa8a0aaaaa8a0aaaa

def w256 : Nat := 0xa8a8a8a8a8a8a8a8

def w257 : Nat := 0xaa000000aa000000

def w258 : Nat := 0xaa000a00aa000a00

def w259 : Nat := 0xaa00aa00aa00aa00

def w260 : Nat := 0xaa00eeccaa00eecc

def w261 : Nat := 0xaa0a0a0aaa0a0a0a

def w262 : Nat := 0xaa222222aa222222

def w263 : Nat := 0xaaaa0000aaaa0000

def w264 : Nat := 0xaaaa00aaaaaa00aa

def w265 : Nat := 0xaaaa0a0aaaaa0a0a

def w266 : Nat := 0xaaaa0aaaaaaa0aaa

def w267 : Nat := 0xaaaa2222aaaa2222

def w268 : Nat := 0xaaaa22aaaaaa22aa

def w269 : Nat := 0xaaaa2a2aaaaa2a2a

def w270 : Nat := 0xaaaa8000aaaa8000

def w271 : Nat := 0xaaaa8080aaaa8080

def w272 : Nat := 0xaaaa8800aaaa8800

def w273 : Nat := 0xaaaa8a0aaaaa8a0a

def w274 : Nat := 0xaaaaa000aaaaa000

def w275 : Nat := 0xaaaaa0a0aaaaa0a0

def w276 : Nat := 0xaaaaaaaaaaaaaaaa

def w277 : Nat := 0xaaee8800aaee8800

def w278 : Nat := 0xaaeeaaaaaaeeaaaa

def w279 : Nat := 0xaaeeaaeeaaeeaaee

def w280 : Nat := 0xaeeeaaaaaeeeaaaa

def w281 : Nat := 0xaeeeaeeeaeeeaeee

def w282 : Nat := 0xaf0f0000af0f0000

def w283 : Nat := 0xaf230000af230000

def w284 : Nat := 0xafaf8c00afaf8c00

def w285 : Nat := 0xb0b03030b0b03030

def w286 : Nat := 0xb0b0b0b0b0b0b0b0

def w287 : Nat := 0xb0f08000b0f08000

def w288 : Nat := 0xb0f0a000b0f0a000

def w289 : Nat := 0xb3b30000b3b30000

def w290 : Nat := 0xb3bfa0a0b3bfa0a0

def w291 : Nat := 0xb3ff0000b3ff0000

def w292 : Nat := 0xb3ff8000b3ff8000

def w293 : Nat := 0xb3ffa000b3ffa000

def w294 : Nat := 0xb3ffa0a0b3ffa0a0

def w295 : Nat := 0xbbbb8800bbbb8800

def w296 : Nat := 0xbbff8800bbff8800

def w297 : Nat := 0xbbffaa00bbffaa00

def w298 : Nat := 0xbf00a000bf00a000

def w299 : Nat := 0xbf3f0000bf3f0000

def w300 : Nat := 0xbf3f8000bf3f8000

def w301 : Nat := 0xbf3f8800bf3f8800

def w302 : Nat := 0xbf3fa000bf3fa000

def w303 : Nat := 0xbfbf8080bfbf8080

def w304 : Nat := 0xbfbfa0a0bfbfa0a0

def w305 : Nat := 0xbfbfaaaabfbfaaaa

def w306 : Nat := 0xc000c000c000c000

def w307 : Nat := 0xc000f0f0c000f0f0

def w308 : Nat := 0xc040c040c040c040

def w309 : Nat := 0xc0c00000c0c00000

def w310 : Nat := 0xc0c000c0c0c000c0

def w311 : Nat := 0xc0c04040c0c04040

def w312 : Nat := 0xc0c08080c0c08080

def w313 : Nat := 0xc0c0c000c0c0c000

def w314 : Nat := 0xc0c0c0c0c0c0c0c0

def w315 : Nat := 0xc0c0ccccc0c0cccc

def w316 : Nat := 0xc0c0d0d0c0c0d0d0

def w317 : Nat := 0xc0c0eaeac0c0eaea

def w318 : Nat := 0xc0c0f0f0c0c0f0f0

def w319 : Nat := 0xc0c0ffc0c0c0ffc0

def w320 : Nat := 0xc0cc00ccc0cc00cc

def w321 : Nat := 0xc0cc40ccc0cc40cc

def w322 : Nat := 0xc0f000f0c0f000f0

def w323 : Nat := 0xc0ff0000c0ff0000

def w324 : Nat := 0xc444c444c444c444

def w325 : Nat := 0xcc000000cc000000

def w326 : Nat := 0xcc000c00cc000c00

def w327 : Nat := 0xcc004400cc004400

def w328 : Nat := 0xcc008000cc008000

def w329 : Nat := 0xcc00cc00cc00cc00

def w330 : Nat := 0xcc00cc4ccc00cc4c

def w331 : Nat := 0xcc00cccccc00cccc

def w332 : Nat := 0xcc0c0c0ccc0c0c0c

def w333 : Nat := 0xcc40cc40cc40cc40

def w334 : Nat := 0xcc40cc4ccc40cc4c

def w335 : Nat := 0xcc444444cc444444

def w336 : Nat := 0xcc44cc44cc44cc44

def w337 : Nat := 0xcc4ccc4ccc4ccc4c

def w338 : Nat := 0xcc80cc00cc80cc00

def w339 : Nat := 0xcc80cc80cc80cc80

def w340 : Nat := 0xccc08000ccc08000

def w341 : Nat := 0xccc08800ccc08800

def w342 : Nat := 0xccc0cc00ccc0cc00

def w343 : Nat := 0xccc0cc40ccc0cc40

def w344 : Nat := 0xccc0ccc0ccc0ccc0

def w345 : Nat := 0xccc0ccccccc0cccc

def w346 : Nat := 0xccc0df00ccc0df00

def w347 : Nat := 0xccc0dff0ccc0dff0

def w348 : Nat := 0xcccc0000cccc0000

def w349 : Nat := 0xcccc00cccccc00cc

def w350 : Nat := 0xcccc0c0ccccc0c0c

def w351 : Nat := 0xcccc0ccccccc0ccc

def w352 : Nat := 0xcccc4444cccc4444

def w353 : Nat := 0xcccc44cccccc44cc

def w354 : Nat := 0xcccc4c4ccccc4c4c

def w355 : Nat := 0xcccc8000cccc8000

def w356 : Nat := 0xcccc8080cccc8080

def w357 : Nat := 0xcccc80cccccc80cc

def w358 : Nat := 0xcccc8800cccc8800

def w359 : Nat := 0xcccc8c00cccc8c00

def w360 : Nat := 0xccccc000ccccc000

def w361 : Nat := 0xcccccc00cccccc00

def w362 : Nat := 0xcccccccccccccccc

def w363 : Nat := 0xcf0f0000cf0f0000

def w364 : Nat := 0xcfc0ff00cfc0ff00

def w365 : Nat := 0xd050d050d050d050

def w366 : Nat := 0xd0d05050d0d05050

def w367 : Nat := 0xdf5f0000df5f0000

def w368 : Nat := 0xdf5fcc00df5fcc00

def w369 : Nat := 0xdfdf8080dfdf8080

def w370 : Nat := 0xe0e08000e0e08000

def w371 : Nat := 0xe0e0a0a0e0e0a0a0

def w372 : Nat := 0xe0e0a0e0e0e0a0e0

def w373 : Nat := 0xe0e0c000e0e0c000

def w374 : Nat := 0xe0e0c0c0e0e0c0c0

def w375 : Nat := 0xe0e0e0e0e0e0e0e0

def w376 : Nat := 0xeac0eac0eac0eac0

def w377 : Nat := 0xeaeaaaaaeaeaaaaa

def w378 : Nat := 0xeaeac0c0eaeac0c0

def w379 : Nat := 0xeaeaeaeaeaeaeaea

def w380 : Nat := 0xeaeeaaeeeaeeaaee

def w381 : Nat := 0xec00a000ec00a000

def w382 : Nat := 0xeca0a0a0eca0a0a0

def w383 : Nat := 0xeca0cc00eca0cc00

def w384 : Nat := 0xeca0eca0eca0eca0

def w385 : Nat := 0xece08000ece08000

def w386 : Nat := 0xece0a000ece0a000

def w387 : Nat := 0xece0cc00ece0cc00

def w388 : Nat := 0xece0ece0ece0ece0

def w389 : Nat := 0xececa0a0ececa0a0

def w390 : Nat := 0xececccccececcccc

def w391 : Nat := 0xecececececececec

def w392 : Nat := 0xeceecceeeceeccee

def w393 : Nat := 0xeeaaaaaaeeaaaaaa

def w394 : Nat := 0xeeaacc00eeaacc00

def w395 : Nat := 0xeeaaeeaaeeaaeeaa

def w396 : Nat := 0xeeccaa00eeccaa00

def w397 : Nat := 0xeeee22aaeeee22aa

def w398 : Nat := 0xeeee8800eeee8800

def w399 : Nat := 0xeeeea0a0eeeea0a0

def w400 : Nat := 0xeeeeaaaaeeeeaaaa

def w401 : Nat := 0xeeeecccceeeecccc

def w402 : Nat := 0xeeeeeeeeeeeeeeee

def w403 : Nat := 0xf0000000f0000000

def w404 : Nat := 0xf000f000f000f000

def w405 : Nat := 0xf0f00000f0f00000

def w406 : Nat := 0xf0f000f0f0f000f0

def w407 : Nat := 0xf0f03030f0f03030

def w408 : Nat := 0xf0f030f0f0f030f0

def w409 : Nat := 0xf0f05050f0f05050

def w410 : Nat := 0xf0f050f0f0f050f0

def w411 : Nat := 0xf0f07070f0f07070

def w412 : Nat := 0xf0f08000f0f08000

def w413 : Nat := 0xf0f08080f0f08080

def w414 : Nat := 0xf0f0a000f0f0a000

def w415 : Nat := 0xf0f0a0a0f0f0a0a0

def w416 : Nat := 0xf0f0c000f0f0c000

def w417 : Nat := 0xf0f0d050f0f0d050

def w418 : Nat := 0xf0f0f0f0f0f0f0f0

def w419 : Nat := 0xf0fc00ccf0fc00cc

def w420 : Nat := 0xf0fc50dcf0fc50dc

def w421 : Nat := 0xf2f2f2f2f2f2f2f2

def w422 : Nat := 0xf3f3f0f0f3f3f0f0

def w423 : Nat := 0xf3ff0000f3ff0000

def w424 : Nat := 0xf3ff8000f3ff8000

def w425 : Nat := 0xf3ffc000f3ffc000

def w426 : Nat := 0xf3fff000f3fff000

def w427 : Nat := 0xf888f888f888f888

def w428 : Nat := 0xf8f88888f8f88888

def w429 : Nat := 0xf8f8f0f0f8f8f0f0

def w430 : Nat := 0xfaaaf000faaaf000

def w431 : Nat := 0xfaf0aa00faf0aa00

def w432 : Nat := 0xfafaaaaafafaaaaa

def w433 : Nat := 0xfafafafafafafafa

def w434 : Nat := 0xfcf0cc00fcf0cc00

def w435 : Nat := 0xfcf0dc50fcf0dc50

def w436 : Nat := 0xfcf0f0f0fcf0f0f0

def w437 : Nat := 0xfcf0fcf0fcf0fcf0

def w438 : Nat := 0xfcfcccccfcfccccc

def w439 : Nat := 0xff000000ff000000

def w440 : Nat := 0xff000f00ff000f00

def w441 : Nat := 0xff003300ff003300

def w442 : Nat := 0xff005500ff005500

def w443 : Nat := 0xff005f00ff005f00

def w444 : Nat := 0xff008000ff008000

def w445 : Nat := 0xff008800ff008800

def w446 : Nat := 0xff00a000ff00a000

def w447 : Nat := 0xff00b300ff00b300

def w448 : Nat := 0xff00c000ff00c000

def w449 : Nat := 0xff00ff00ff00ff00

def w450 : Nat := 0xff33a020ff33a020

def w451 : Nat := 0xff3f0000ff3f0000

def w452 : Nat := 0xff3fc000ff3fc000

def w453 : Nat := 0xff3fcc00ff3fcc00

def w454 : Nat := 0xff3fff00ff3fff00

def w455 : Nat := 0xff70ff70ff70ff70

def w456 : Nat := 0xffa0a0a0ffa0a0a0

def w457 : Nat := 0xffa0ff00ffa0ff00

def w458 : Nat := 0xffa0ffa0ffa0ffa0

def w459 : Nat := 0xffaaffaaffaaffaa

def w460 : Nat := 0xffbfeca0ffbfeca0

def w461 : Nat := 0xffc0c0c0ffc0c0c0

def w462 : Nat := 0xffc0ff00ffc0ff00

def w463 : Nat := 0xffc0ffc0ffc0ffc0

def w464 : Nat := 0xfff0ff00fff0ff00

def w465 : Nat := 0xfff0ff30fff0ff30

def w466 : Nat := 0xfff0ff50fff0ff50

def w467 : Nat := 0xfff0fff0fff0fff0

def w468 : Nat := 0xffff0000ffff0000

def w469 : Nat := 0xffff20a0ffff20a0

def w470 : Nat := 0xffff22aaffff22aa

def w471 : Nat := 0xffff30f0ffff30f0

def w472 : Nat := 0xffff4c00ffff4c00

def w473 : Nat := 0xffff4c4cffff4c4c

def w474 : Nat := 0xffff50dcffff50dc

def w475 : Nat := 0xffff5f00ffff5f00

def w476 : Nat := 0xffff8000ffff8000

def w477 : Nat := 0xffff8080ffff8080

def w478 : Nat := 0xffff8800ffff8800

def w479 : Nat := 0xffff8888ffff8888

def w480 : Nat := 0xffffa000ffffa000

def w481 : Nat := 0xffffa0a0ffffa0a0

def w482 : Nat := 0xffffaa00ffffaa00

def w483 : Nat := 0xffffaaaaffffaaaa

def w484 : Nat := 0xffffc000ffffc000

def w485 : Nat := 0xffffc0c0ffffc0c0

def w486 : Nat := 0xffffcc00ffffcc00

def w487 : Nat := 0xffffeca0ffffeca0

def w488 : Nat := 0xffffececffffecec

def w489 : Nat := 0xffffeeaaffffeeaa

def w490 : Nat := 0xfffff000fffff000

def w491 : Nat := 0xffffff00ffffff00

def w492 : Nat := 0xffffffff00000000

def n22_T : Nat := 0x1818181818181818
def n22_R : List Nat := [0,1,2]
def n22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := []
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by simp [n22_Z]
def n22_C : List (Nat × List (Nat × Nat × Nat)) := []
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t :=
  mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [8,16]
def n22_QM : List Nat := [1,2,4,32,64,0x80]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 0 0 63 2 6 64 65 0xfff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_d2_0 : List (List Nat) := [[w209,w402,w418],[w276,w362,w421],[w276,w286,w362],[w276,w391,w418],[w118,w362,w418],[w256,w362,w418],[w133,w276,w418],[w51,w170,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l2_0 : LevelN true n22_T 2 n22_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n22_cfg (LevelN_nil true n22_T 1) rfl rfl (by decide +kernel)
def n22_d2 : List (List Nat) := n22_d2_0
theorem n22_l2 : LevelN true n22_T 2 n22_d2 := n22_l2_0
def n22_x2 := toC16 n22_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len2 : 8 = n22_d2.length := by decide +kernel
def n22_d3_0 : List (List Nat) := [[w209,w276,w362,w418],[w276,w362,w402,w418],[w104,w276,w362,w418],[w234,w276,w362,w418],[w276,w362,w418,w433],[w51,w276,w362,w418],[w124,w276,w362,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 :=
  levelStep_fast (nl := 8) (nx := n22_x2) (hintWords 16 16 [0xf76dc3a100]) n22_cfg n22_l2 n22_len2 rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
def n22_x3 := toC16 n22_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len3 : 7 = n22_d3.length := by decide +kernel
def n22_d4_0 : List (List Nat) := [[w276,w362,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l4_0 : LevelN true n22_T 4 n22_d4_0 :=
  levelStep_fast (nl := 7) (nx := n22_x3) (hintWords 16 16 [0x6cbad5439210]) n22_cfg n22_l3 n22_len3 rfl (by decide +kernel)
def n22_d4 : List (List Nat) := n22_d4_0
theorem n22_l4 : LevelN true n22_T 4 n22_d4 := n22_l4_0
def n22_x4 := toC16 n22_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_len4 : 1 = n22_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 5 :=
  lowSearch n22_B n22_l4 (by decide +kernel)

def n28_T : Nat := 0x1380138013801380
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_s0 : SliceProp true n28_R n28_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n28_B n22_B n22_L (by decide +kernel)
def n28_Z : List SliceD := [(0xaaaa,5,[1,2,3],false)]
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by
  simp only [n28_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n28_s0
def n28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[],[7,8,9,12],[0,1,2,3,4,5,6,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t :=
  mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [0x80,0x100,0x200,0x1000]
def n28_QM : List Nat := [1,2,4,8,16,32,64,0x400,0x800,0x2000,0x4000,0x8000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 13 13 4095 4 12 4096 0x1001001001 0xffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_d5_0 : List (List Nat) := [[w276,w362,w418,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l5_0 : LevelN true n28_T 5 n28_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0,0xcba9876543210]) n28_cfg (LevelN_nil true n28_T 4) rfl rfl (by decide +kernel)
def n28_d5 : List (List Nat) := n28_d5_0
theorem n28_l5 : LevelN true n28_T 5 n28_d5 := n28_l5_0
def n28_x5 := toC16 n28_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_len5 : 1 = n28_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 6 :=
  lowSearch n28_B n28_l5 (by decide +kernel)

def n38_T : Nat := 0x380038003800380
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_s0 : SliceProp true n38_R n38_T (0xaaaa,5,[1,2,3],false) :=
  mkSlice (w := 1) n38_B n22_B n22_L (by decide +kernel)
def n38_Z : List SliceD := [(0xaaaa,5,[1,2,3],false)]
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n38_s0
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[],[7,8,9],[0,1,2,3,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [0x80,0x100,0x200]
def n38_QM : List Nat := [1,2,4,8,16,32,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 13 13 8191 3 13 8192 0x4002001 0x7fffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d5_0 : List (List Nat) := [[w276,w362,w418,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l5_0 : LevelN true n38_T 5 n38_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0,0xcba98765432100]) n38_cfg (LevelN_nil true n38_T 4) rfl rfl (by decide +kernel)
def n38_d5 : List (List Nat) := n38_d5_0
theorem n38_l5 : LevelN true n38_T 5 n38_d5 := n38_l5_0
def n38_x5 := toC16 n38_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len5 : 1 = n38_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 6 :=
  lowSearch n38_B n38_l5 (by decide +kernel)

def n42_T : Nat := 0x1180118011801180
def n42_R : List Nat := [0,1,2,3]
def n42_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_B : baseOK n42_T n42_R n42_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_s0 : SliceProp true n42_R n42_T (0xf0f0,5,[0,1,3],false) :=
  mkSlice (w := 4) n42_B n22_B n22_L (by decide +kernel)
def n42_Z : List SliceD := [(0xf0f0,5,[0,1,3],false)]
theorem n42_Z_ok : ∀ s ∈ n42_Z, SliceProp true n42_R n42_T s := by
  simp only [n42_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n42_s0
def n42_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)])]
def n42_t : Tabs := (n42_C.map (mkCut true n42_Z),[],[],[7,8,12],[0,1,2,3,4,5,6,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_tp : TabsP true n42_R n42_T n42_t :=
  mkTabsP (cutsGood n42_Z_ok (by decide +kernel)) (by decide +kernel)
def n42_PM : List Nat := [0x80,0x100,0x1000]
def n42_QM : List Nat := [1,2,4,8,16,32,64,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n42_C16 := toC16 n42_t.cuts
def n42_K16 := toC16 (n42_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_cfg : DagCfg true n42_R n42_T n42_E n42_t 13 13 8191 3 13 8192 0x4002001 0x7fffffffff n42_PM n42_QM n42_C16 n42_K16 := mkDagCfg n42_B n42_tp (by decide +kernel)
def n42_d5_0 : List (List Nat) := [[w276,w362,w418,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_l5_0 : LevelN true n42_T 5 n42_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x87650000004321,0xcba90000]) n42_cfg (LevelN_nil true n42_T 4) rfl rfl (by decide +kernel)
def n42_d5 : List (List Nat) := n42_d5_0
theorem n42_l5 : LevelN true n42_T 5 n42_d5 := n42_l5_0
def n42_x5 := toC16 n42_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_len5 : 1 = n42_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42_L : LowN true n42_R n42_T 6 :=
  lowSearch n42_B n42_l5 (by decide +kernel)

def n53_T : Nat := 0xece0ece0ece0ece0
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
def n53_Z : List SliceD := []
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by simp [n53_Z]
def n53_C : List (Nat × List (Nat × Nat × Nat)) := []
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[5,6,7,10,11,13,14,15],[0,1,2,3,4,8,9,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [32,64,0x80,0x400,0x800,0x2000,0x4000,0x8000]
def n53_QM : List Nat := [1,2,4,8,16,0x100,0x200,0x1000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 0 0 255 8 8 256 0x101010101010101 0xffffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d3_0 : List (List Nat) := [[w276,w362,w418,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l3_0 : LevelN true n53_T 3 n53_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n53_cfg (LevelN_nil true n53_T 2) rfl rfl (by decide +kernel)
def n53_d3 : List (List Nat) := n53_d3_0
theorem n53_l3 : LevelN true n53_T 3 n53_d3 := n53_l3_0
def n53_x3 := toC16 n53_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len3 : 1 = n53_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 4 :=
  lowSearch n53_B n53_l3 (by decide +kernel)

def n54_T : Nat := 0x131f8000131f8000
def n54_R : List Nat := [0,1,2,3,4]
def n54_E : List (Nat × Nat × Nat) := [(0,14,15),(1,13,15),(2,11,15),(3,7,15),(4,0,16)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_B : baseOK n54_T n54_R n54_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s0 : SliceProp true n54_R n54_T (0xaaaaaaaa,6,[1,2,3,4],false) :=
  mkSlice (w := 1) n54_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s1 : SliceProp true n54_R n54_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n54_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s2 : SliceProp true n54_R n54_T (0xf0f0f0f0,6,[0,1,3,4],false) :=
  mkSlice (w := 4) n54_B n42_B n42_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s3 : SliceProp true n54_R n54_T (0xff00ff00,6,[0,1,2,4],false) :=
  mkSlice (w := 8) n54_B n28_B n28_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_s4 : SliceProp true n54_R n54_T (0xffff0000,4,[0,1,2,3],true) :=
  mkSlice (w := 16) n54_B n53_B n53_L (by decide +kernel)
def n54_Z : List SliceD := [(0xaaaaaaaa,6,[1,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],true)]
theorem n54_Z_ok : ∀ s ∈ n54_Z, SliceProp true n54_R n54_T s := by
  simp only [n54_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact n54_s0
  · exact n54_s1
  · exact n54_s2
  · exact n54_s3
  · exact n54_s4
def n54_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(1,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(2,[]),(1,[]),(3,[]),(1,[(2,0,1)]),(1,[(0,0,1),(1,3,4)]),(0,[(0,1,2),(1,3,4)]),(0,[(0,1,2),(2,3,4)]),(1,[(0,0,1)]),(2,[(0,0,1)]),(2,[(2,1,2),(3,1,2)]),(2,[(2,0,1),(3,0,1)]),(1,[(2,0,1),(3,0,1)]),(4,[]),(1,[(0,1,3),(2,0,4)]),(0,[(0,1,3),(2,0,4)]),(0,[(0,0,3),(2,1,4)]),(0,[(0,0,1),(2,3,4)]),(0,[(0,0,1),(1,3,4)]),(2,[(0,0,1),(1,3,4)]),(1,[(0,1,2),(1,3,4)]),(2,[(0,1,2),(2,3,4)]),(1,[(0,1,2),(2,3,4)]),(1,[(1,1,3),(0,0,4)]),(0,[(1,1,3),(0,0,4)]),(0,[(1,0,3),(0,1,4)]),(1,[(3,0,1),(2,2,4)]),(1,[(0,1,2)]),(0,[(0,0,2),(0,1,2)]),(1,[(0,1,2),(3,2,3)]),(2,[(2,1,2)]),(2,[(1,2,3)]),(1,[(0,0,1),(0,2,4)]),(0,[(2,0,2),(2,1,4)]),(3,[(2,1,2),(0,0,2)]),(2,[(2,1,2),(2,0,4)]),(0,[(3,0,1),(2,2,4)]),(2,[(0,0,1),(0,2,4)]),(1,[(2,1,2)]),(1,[(3,1,2)]),(1,[(2,0,3)]),(3,[(2,1,2)]),(0,[(2,0,2),(0,0,2)]),(2,[(2,1,2),(0,1,2)]),(0,[(0,0,2),(1,3,4)]),(0,[(0,0,2),(2,3,4)]),(2,[(0,2,3),(2,1,4)]),(1,[(1,1,3),(0,2,4)]),(1,[(2,0,2)]),(1,[(0,0,2),(1,3,4)]),(1,[(0,0,2)]),(3,[(0,0,1)]),(1,[(0,2,3),(2,0,4)]),(3,[(0,0,1),(1,3,4)]),(2,[(0,0,2),(2,3,4)]),(3,[(0,0,2),(2,3,4)]),(1,[(1,1,2),(0,0,4)]),(1,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(0,0,4)]),(0,[(1,0,3),(0,2,4)]),(3,[(2,0,2)]),(2,[(2,0,2)]),(3,[(0,0,2),(0,1,4)]),(0,[(0,0,2),(0,1,4)]),(1,[(1,0,3),(2,0,3)]),(1,[(0,1,3),(2,2,4)]),(3,[(0,2,3),(2,1,4)]),(1,[(0,0,1),(3,3,4)]),(1,[(0,0,3)]),(1,[(1,0,3)]),(1,[(1,0,3),(0,1,4)]),(1,[(1,0,3),(0,2,4)]),(3,[(3,1,3)]),(3,[(0,0,2)]),(3,[(1,2,3),(0,1,4)]),(2,[(1,2,3),(0,1,4)]),(2,[(1,2,3),(0,0,4)]),(3,[(1,2,3),(0,0,4)]),(1,[(3,1,3),(2,0,4)]),(2,[(3,2,3)]),(2,[(1,2,3),(3,2,3)]),(3,[(3,2,3)]),(2,[(0,2,3),(1,2,3)]),(2,[(0,2,3)]),(1,[(0,1,2),(1,1,2)]),(2,[(0,1,2),(1,2,3)]),(1,[(3,2,3),(0,1,2)]),(1,[(3,2,3)]),(3,[(3,1,3),(0,1,2)]),(1,[(3,2,3),(2,1,2)]),(3,[(0,0,1),(0,0,2)]),(3,[(0,2,3)]),(1,[(0,0,2),(3,3,4)]),(2,[(2,0,1)]),(3,[(0,1,2),(2,3,4)]),(2,[(1,0,3),(2,0,1)]),(1,[(0,0,1),(2,3,4)]),(2,[(0,1,2),(1,3,4)]),(1,[(1,1,2)]),(1,[(0,0,1),(1,1,2)]),(1,[(0,0,1),(2,1,2)]),(3,[(3,1,2),(0,0,2)]),(2,[(0,1,2)]),(1,[(1,2,3),(1,1,2)]),(1,[(1,2,3)]),(3,[(3,1,2),(3,1,3)]),(3,[(3,1,2)]),(0,[(2,1,2),(2,0,4)]),(0,[(0,1,3),(1,2,4)]),(1,[(2,1,2),(0,0,1)]),(2,[(0,1,2),(3,3,4)]),(3,[(3,0,1)]),(1,[(3,0,2)]),(3,[(0,0,2),(1,3,4)]),(2,[(0,0,2),(1,3,4)]),(3,[(3,1,3),(0,0,1)]),(3,[(2,0,1),(3,1,3)]),(3,[(2,0,1)]),(0,[(3,2,3),(2,0,4)]),(0,[(3,0,3),(2,2,4)]),(0,[(0,1,3),(2,2,4)]),(1,[(3,1,2),(2,0,4)]),(2,[(0,1,2),(2,0,4)]),(0,[(0,0,3),(0,0,2)]),(0,[(0,2,3),(0,0,2)]),(2,[(2,0,3)]),(3,[(0,1,3),(2,2,4)]),(3,[(0,1,3),(2,0,4)]),(3,[(3,1,3),(2,1,3)]),(1,[(3,2,3),(2,2,3)]),(2,[(2,0,3),(3,0,3)]),(1,[(0,2,3),(1,1,4)]),(1,[(0,2,3),(2,1,4)]),(3,[(2,1,3),(3,1,3)]),(2,[(0,0,3)]),(0,[(0,0,1),(3,1,3)]),(0,[(0,0,2),(3,1,3)]),(0,[(0,1,3),(0,0,2)]),(0,[(2,0,2),(3,1,3)]),(1,[(1,2,3),(3,2,3)]),(3,[(3,1,3),(1,1,3)]),(1,[(3,2,3),(1,2,3)]),(2,[(1,0,3)]),(0,[(1,1,3),(0,2,4)]),(2,[(0,0,2),(1,0,3)]),(1,[(0,0,1),(3,1,3)]),(0,[(0,0,2),(1,1,3)]),(0,[(2,0,2),(1,1,3)]),(3,[(1,1,3),(3,2,4)]),(1,[(1,2,3),(3,1,4)]),(0,[(1,1,3),(3,2,4)]),(1,[(0,0,1),(1,2,3)]),(3,[(0,0,2),(1,1,3)]),(2,[(2,1,2),(1,0,3)]),(2,[(1,0,3),(0,1,4)]),(3,[(1,1,3),(0,0,4)]),(3,[(1,1,3)]),(3,[(1,1,3),(0,0,2)]),(0,[(1,1,3),(2,0,2)]),(0,[(1,1,3),(0,0,2)]),(0,[(1,1,3),(3,0,4)]),(1,[(1,2,3),(0,1,4)]),(2,[(1,0,3),(3,2,4)]),(0,[(2,1,3),(3,1,3)]),(0,[(2,1,3),(0,0,2)]),(2,[(3,0,3),(2,0,3)]),(2,[(0,1,2),(3,1,3)]),(3,[(3,1,3),(0,0,2)]),(1,[(0,2,3)]),(1,[(3,2,3),(0,0,2)]),(1,[(3,1,2),(2,3,4)]),(2,[(1,0,3),(3,1,4)]),(3,[(0,0,2),(3,1,3)]),(1,[(0,0,1),(3,2,3)]),(1,[(3,2,3),(0,0,1)]),(2,[(1,1,3)]),(2,[(3,1,3)]),(0,[(3,1,3),(2,0,2)]),(0,[(3,1,3),(0,0,2)]),(2,[(2,1,2),(3,0,3)]),(1,[(0,0,2),(3,2,3)]),(3,[(0,1,2),(3,1,3)]),(2,[(0,0,2)]),(2,[(0,0,2),(2,1,4)]),(0,[(0,0,2),(1,0,2)]),(0,[(0,0,2),(2,0,2)]),(2,[(0,0,2),(3,3,4)]),(0,[(1,1,2),(0,0,4)]),(1,[(2,1,2),(2,3,4)]),(0,[(0,0,2),(0,3,4)]),(3,[(0,0,2),(0,0,3)]),(3,[(2,0,3),(0,0,2)]),(3,[(0,0,2),(3,3,4)]),(3,[(0,0,2),(2,0,3)]),(3,[(0,0,2),(0,1,2)]),(1,[(1,1,3)]),(1,[(3,1,3),(0,0,1)]),(1,[(3,1,3)]),(2,[(3,1,3),(0,1,2)]),(1,[(3,1,3),(2,0,1)]),(0,[(0,0,1),(0,0,2)]),(0,[(0,0,2),(0,0,1)]),(0,[(1,0,1),(0,2,4)]),(3,[(0,0,2),(1,1,4)]),(0,[(0,0,2),(1,0,1)]),(0,[(0,0,2),(2,1,4)]),(2,[(2,0,2),(2,1,4)]),(1,[(0,0,1),(2,2,4)]),(0,[(0,0,2),(0,0,3)]),(0,[(0,0,2),(0,1,3)]),(0,[(0,0,3),(1,1,4)]),(0,[(3,0,1),(1,3,4)]),(1,[(0,0,1),(0,1,3)]),(3,[(0,0,2),(0,2,3)]),(2,[(3,0,3)]),(3,[(0,0,2),(0,3,4)]),(3,[(1,0,3),(0,2,4)]),(0,[(2,1,2),(2,3,4)]),(0,[(2,1,2),(1,3,4)]),(2,[(2,2,3),(2,0,4)]),(3,[(2,0,3)]),(2,[(0,0,3),(2,1,4)]),(0,[(0,0,2),(3,0,3)]),(0,[(0,0,2),(3,0,1)]),(1,[(0,1,3),(1,2,4)]),(2,[(3,0,1),(1,3,4)]),(0,[(0,0,2),(2,1,3)]),(2,[(3,0,1),(2,3,4)]),(3,[(0,0,2),(3,1,2)]),(1,[(2,1,2),(3,2,3)]),(1,[(1,1,3),(3,2,4)]),(3,[(3,1,3),(3,1,2)]),(0,[(3,1,3),(2,0,1)]),(2,[(0,1,2),(1,1,3)]),(2,[(1,0,3),(0,2,4)]),(0,[(0,0,2),(3,3,4)]),(2,[(0,0,2),(3,0,3)]),(3,[(0,0,1),(3,1,3)]),(2,[(3,0,2),(2,1,4)]),(0,[(0,0,2),(1,0,3)]),(2,[(1,2,3),(3,0,4)]),(2,[(0,0,3),(2,2,4)]),(1,[(2,0,2),(3,2,3)]),(1,[(3,2,3),(2,0,2)]),(0,[(0,0,2),(3,1,4)]),(2,[(1,0,3),(3,0,3)]),(3,[(1,1,3),(3,1,3)]),(0,[(1,1,3),(3,1,3)]),(2,[(0,1,2),(1,0,3)]),(3,[(1,1,3),(0,2,4)]),(2,[(1,0,3),(1,2,3)]),(1,[(0,0,1),(1,1,3)]),(2,[(1,0,3),(0,1,2)]),(2,[(1,0,3),(2,1,2)]),(0,[(2,0,1),(3,1,3)]),(2,[(3,0,3),(1,0,3)]),(1,[(1,1,2),(2,3,4)]),(2,[(3,0,3),(1,2,3)]),(2,[(3,0,3),(2,1,2)]),(3,[(0,1,2),(0,0,2)]),(1,[(3,0,1)]),(2,[(2,1,3)]),(2,[(3,1,3),(2,1,3)]),(2,[(2,1,3),(3,1,3)]),(1,[(1,1,3),(0,0,1)]),(2,[(1,1,3),(0,1,2)]),(2,[(0,1,3)]),(2,[(2,1,2),(2,3,4)]),(2,[(3,1,3),(0,0,1)]),(0,[(0,0,2),(1,1,4)]),(2,[(2,1,2),(3,3,4)]),(2,[(0,1,3),(0,1,2)]),(3,[(0,0,2),(0,1,3)]),(2,[(0,1,2),(0,1,3)]),(3,[(0,2,3),(0,0,2)]),(2,[(2,1,2),(1,3,4)]),(3,[(2,1,3),(0,0,2)]),(1,[(0,1,3),(0,0,1)]),(3,[(0,0,2),(2,1,3)]),(2,[(1,2,3),(1,0,3)]),(2,[(1,2,3),(3,1,3)]),(2,[(2,2,3),(3,1,3)]),(1,[(3,0,3)]),(2,[(2,2,3)]),(2,[(2,0,2),(2,3,4)]),(3,[(2,2,3),(0,0,2)]),(2,[(2,0,2),(1,3,4)]),(2,[(2,2,3),(2,1,4)]),(3,[(3,0,2)]),(3,[(0,0,3)]),(1,[(0,1,3)]),(2,[(2,1,3),(2,1,2)]),(2,[(2,1,2),(2,1,3)]),(1,[(2,1,3)]),(1,[(2,1,2),(2,0,4)]),(3,[(3,0,2),(2,1,4)]),(1,[(3,2,3),(2,0,4)]),(1,[(0,2,3),(0,0,2)]),(3,[(1,0,3)]),(3,[(1,0,3),(0,1,4)]),(3,[(3,0,3)]),(1,[(0,0,2),(2,3,4)]),(2,[(0,0,2),(0,0,3)]),(3,[(2,2,3)]),(1,[(2,2,3)]),(3,[(2,1,3)]),(1,[(2,1,2),(1,3,4)]),(1,[(2,0,3),(2,1,4)]),(3,[(0,1,3)]),(2,[(3,0,1)]),(3,[(0,1,2)]),(3,[(0,1,2),(1,3,4)]),(1,[(3,1,3),(2,1,3)]),(1,[(1,1,3),(3,1,3)]),(2,[(1,1,3),(0,0,4)]),(1,[(1,1,3),(3,0,1)]),(2,[(1,1,3),(3,2,4)]),(2,[(1,2,3),(3,0,3)]),(0,[(3,0,1),(2,3,4)]),(2,[(2,2,3),(3,0,3)])]
def n54_t : Tabs := (n54_C.map (mkCut true n54_Z),[],[[],[2,1,0,2,1,2]],[15,16,17,18,19,20,24,25,28],[0,1,2,3,4,7,8,9,11,13,14,21,22,26,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_tp : TabsP true n54_R n54_T n54_t :=
  mkTabsP (cutsGood n54_Z_ok (by decide +kernel)) (by decide +kernel)
def n54_PM : List Nat := [0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x1000000,0x2000000,0x10000000]
def n54_QM : List Nat := [1,2,4,8,16,0x80,0x100,0x200,0x800,0x2000,0x4000,0x200000,0x400000,0x4000000,0x8000000,0x20000000]
def n54_C16 := toC16 n54_t.cuts
def n54_K16 := toC16 (n54_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_cfg : DagCfg true n54_R n54_T n54_E n54_t 344 344 65535 9 16 65536 0x100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffff n54_PM n54_QM n54_C16 n54_K16 := mkDagCfg n54_B n54_tp (by decide +kernel)
def n54_d0_0 : List (List Nat) := [[w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l0_0 : LevelN true n54_T 0 n54_d0_0 :=
  levelZero (by decide +kernel)
def n54_d0 : List (List Nat) := n54_d0_0
theorem n54_l0 : LevelN true n54_T 0 n54_d0 := n54_l0_0
def n54_x0 := toC16 n54_d0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len0 : 1 = n54_d0.length := by decide +kernel
def n54_d1_0 : List (List Nat) := [[w141,w241],[w139,w234],[w88,w328],[w144,w371],[w144,w243],[w144,w242],[w86,w191],[w98,w294],[w141,w370],[w90,w329],[w93,w290],[w88,w217]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l1_0 : LevelN true n54_T 1 n54_d1_0 :=
  levelStep_fast (nl := 1) (nx := n54_x0) (hintWords 512 7 [0x562b158]) n54_cfg n54_l0 n54_len0 rfl (by decide +kernel)
def n54_d1_1 : List (List Nat) := [[w385,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l1_1 : LevelN true n54_T 1 n54_d1_1 :=
  levelStep_fast (nl := 1) (nx := n54_x0) (hintWords 2 64 []) n54_cfg n54_l0 n54_len0 rfl (by decide +kernel)
def n54_d1 : List (List Nat) := (n54_d1_0 ++ n54_d1_1)
theorem n54_l1 : LevelN true n54_T 1 n54_d1 := (LevelN_append n54_l1_0 n54_l1_1)
def n54_x1 := toC16 n54_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len1 : 13 = n54_d1.length := by decide +kernel
def n54_d2_0 : List (List Nat) := [[w234,w344,w478],[w141,w279,w416],[w144,w276,w375],[w26,w181,w329],[w144,w234,w375],[w23,w135,w234],[w231,w344,w468],[w144,w400,w418],[w231,w342,w468],[w144,w279,w418],[w231,w344,w486],[w144,w375,w481]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_0 : LevelN true n54_T 2 n54_d2_0 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 512 7 [0x572cf5bb3d66cd58,0x2b767]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_1 : List (List Nat) := [[w144,w399,w418],[w144,w402,w415],[w144,w278,w418],[w144,w234,w314],[w231,w342,w486],[w237,w344,w486],[w141,w233,w314],[w141,w234,w313],[w87,w259,w314],[w141,w234,w308],[w87,w202,w314],[w234,w293,w314]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_1 : LevelN true n54_T 2 n54_d2_1 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 512 7 [0x167b4576b75b]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_2 : List (List Nat) := [[w142,w234,w314],[w143,w234,w314],[w141,w227,w314],[w234,w299,w329],[w234,w341,w468],[w234,w333,w485],[w234,w303,w329],[w150,w234,w333],[w150,w219,w234],[w150,w233,w329],[w145,w150,w234],[w150,w218,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_2 : LevelN true n54_T 2 n54_d2_2 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 2 64 []) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_3 : List (List Nat) := [[w140,w150,w234],[w234,w301,w329],[w88,w226,w329],[w88,w178,w329],[w156,w234,w329],[w314,w384,w478],[w26,w144,w234],[w234,w344,w476],[w141,w191,w375],[w234,w344,w469],[w128,w294,w402],[w98,w141,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_3 : LevelN true n54_T 2 n54_d2_3 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 512 7 [0xafd7ebd5c]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_4 : List (List Nat) := [[w144,w246,w418],[w144,w234,w344],[w114,w294,w418],[w234,w344,w368],[w234,w387,w468],[w99,w329,w468],[w234,w333,w477],[w158,w243,w329],[w141,w243,w306],[w234,w342,w477],[w158,w329,w371],[w158,w242,w329]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_4 : LevelN true n54_T 2 n54_d2_4 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 512 7 [0x5b2bf5c]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_5 : List (List Nat) := [[w141,w306,w371],[w141,w215,w375],[w27,w141,w234],[w88,w166,w329],[w128,w141,w243],[w128,w294,w391],[w128,w141,w245],[w128,w141,w371],[w141,w186,w375],[w141,w375,w478],[w141,w398,w418],[w141,w402,w412]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_5 : LevelN true n54_T 2 n54_d2_5 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 512 7 [0xb0582c15f]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_6 : List (List Nat) := [[w234,w340,w468],[w234,w340,w480],[w234,w347,w480],[w4,w141,w375],[w141,w277,w418],[w141,w287,w402],[w141,w296,w375],[w94,w150,w329],[w94,w329,w451],[w150,w234,w338],[w150,w234,w383],[w141,w371,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_6 : LevelN true n54_T 2 n54_d2_6 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 512 7 [0x2c158ac562db6d]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_7 : List (List Nat) := [[w141,w400,w416],[w141,w231,w314],[w88,w329,w481],[w141,w272,w375],[w141,w272,w374],[w88,w362,w446],[w88,w356,w449],[w141,w278,w416],[w141,w276,w373],[w141,w231,w313],[w154,w234,w329],[w144,w234,w309]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_7 : LevelN true n54_T 2 n54_d2_7 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 512 7 [0x59eb15aad56acf60,0x56edd6e]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_8 : List (List Nat) := [[w150,w231,w329],[w144,w150,w234],[w150,w234,w330],[w144,w389,w418],[w144,w234,w318],[w144,w234,w315],[w234,w340,w481],[w13,w135,w234],[w234,w346,w481],[w90,w329,w348],[w151,w234,w329],[w144,w234,w312]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_8 : LevelN true n54_T 2 n54_d2_8 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 512 7 [0x56edd6eb75b6b767]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_9 : List (List Nat) := [[w151,w231,w329],[w144,w152,w234],[w151,w237,w329],[w234,w292,w314],[w153,w234,w329],[w89,w234,w329],[w25,w144,w234],[w89,w181,w329],[w144,w391,w415],[w144,w234,w316],[w144,w245,w418],[w144,w234,w345]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_9 : LevelN true n54_T 2 n54_d2_9 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 512 7 [0xaed6ebb67]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_10 : List (List Nat) := [[w45,w138,w234],[w6,w179,w343],[w6,w179,w342],[w6,w88,w329],[w141,w234,w453],[w141,w253,w314],[w141,w361,w371],[w102,w294,w418],[w87,w191,w314],[w86,w234,w329],[w88,w191,w329],[w88,w164,w329]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_10 : LevelN true n54_T 2 n54_d2_10 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 512 7 [0x2df66af57abd5f]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_11 : List (List Nat) := [[w60,w150,w234],[w234,w342,w485],[w155,w234,w329],[w150,w234,w342],[w342,w371,w468],[w60,w371,w468],[w143,w235,w314],[w143,w254,w314],[w143,w232,w314],[w143,w180,w314],[w143,w236,w314],[w143,w255,w314]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_11 : LevelN true n54_T 2 n54_d2_11 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 2 64 []) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_12 : List (List Nat) := [[w139,w234,w314],[w88,w298,w362],[w150,w217,w234],[w150,w234,w334],[w88,w304,w329],[w139,w150,w234],[w234,w300,w329],[w150,w191,w384],[w234,w329,w460],[w157,w234,w329],[w314,w384,w476],[w185,w314,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_12 : LevelN true n54_T 2 n54_d2_12 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 512 7 [0x566b366af58ec763]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_13 : List (List Nat) := [[w191,w388,w468],[w88,w329,w389],[w389,w434,w468],[w88,w362,w381],[w237,w342,w468],[w362,w386,w468],[w60,w372,w468],[w67,w234,w468],[w232,w342,w468],[w60,w137,w234],[w144,w348,w371],[w100,w329,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_13 : LevelN true n54_T 2 n54_d2_13 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 512 7 [0xad592b55e]) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2_14 : List (List Nat) := [[w59,w375,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l2_14 : LevelN true n54_T 2 n54_d2_14 :=
  levelStep_fast (nl := 13) (nx := n54_x1) (hintWords 2 64 []) n54_cfg n54_l1 n54_len1 rfl (by decide +kernel)
def n54_d2 : List (List Nat) := (((n54_d2_0 ++ (n54_d2_1 ++ n54_d2_2)) ++ ((n54_d2_3 ++ n54_d2_4) ++ (n54_d2_5 ++ n54_d2_6))) ++ (((n54_d2_7 ++ n54_d2_8) ++ (n54_d2_9 ++ n54_d2_10)) ++ ((n54_d2_11 ++ n54_d2_12) ++ (n54_d2_13 ++ n54_d2_14))))
theorem n54_l2 : LevelN true n54_T 2 n54_d2 := (LevelN_append (LevelN_append (LevelN_append n54_l2_0 (LevelN_append n54_l2_1 n54_l2_2)) (LevelN_append (LevelN_append n54_l2_3 n54_l2_4) (LevelN_append n54_l2_5 n54_l2_6))) (LevelN_append (LevelN_append (LevelN_append n54_l2_7 n54_l2_8) (LevelN_append n54_l2_9 n54_l2_10)) (LevelN_append (LevelN_append n54_l2_11 n54_l2_12) (LevelN_append n54_l2_13 n54_l2_14))))
def n54_x2 := toC16 n54_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len2 : 169 = n54_d2.length := by decide +kernel
def n54_d3_0 : List (List Nat) := [[w234,w362,w455,w479],[w70,w276,w434,w468],[w234,w362,w467,w478],[w276,w293,w362,w418],[w141,w276,w324,w418],[w141,w274,w362,w418],[w141,w276,w360,w418],[w141,w252,w362,w418],[w128,w181,w362,w449],[w31,w128,w141,w234],[w128,w389,w449,w468],[w276,w314,w383,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_0 : LevelN true n54_T 3 n54_d3_0 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 512 7 [0x158]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_1 : List (List Nat) := [[w38,w362,w382,w468],[w31,w141,w272,w418],[w31,w141,w276,w416],[w144,w234,w276,w314],[w144,w276,w391,w418],[w144,w234,w402,w418],[w38,w181,w329,w362],[w31,w181,w329,w418],[w31,w82,w175,w329],[w231,w362,w467,w468],[w144,w276,w348,w418],[w80,w181,w362,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_1 : LevelN true n54_T 3 n54_d3_1 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x56d5c56a0456959,0x57d5e8195b]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_2 : List (List Nat) := [[w80,w276,w362,w450],[w231,w362,w464,w468],[w31,w144,w276,w418],[w144,w276,w362,w418],[w231,w362,w467,w486],[w144,w402,w418,w481],[w144,w275,w362,w418],[w144,w276,w356,w418],[w82,w181,w362,w449],[w144,w276,w362,w415],[w30,w144,w276,w418],[w144,w276,w402,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_2 : LevelN true n54_T 3 n54_d3_2 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 512 7 [0x57ecb64b1d8ac360,0x56acd65]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_3 : List (List Nat) := [[w38,w181,w362,w449],[w144,w234,w362,w418],[w31,w181,w362,w418],[w144,w276,w314,w418],[w62,w181,w362,w449],[w276,w356,w418,w450],[w231,w362,w464,w486],[w30,w135,w276,w418],[w45,w135,w234,w418],[w31,w82,w175,w362],[w237,w362,w467,w486],[w141,w234,w314,w491]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_3 : LevelN true n54_T 3 n54_d3_3 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x5a9695a20859d67,0x16b]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_4 : List (List Nat) := [[w8,w179,w314,w329],[w141,w234,w362,w406],[w141,w276,w358,w418],[w141,w276,w362,w414],[w141,w276,w314,w406],[w112,w141,w362,w418],[w131,w141,w276,w362],[w40,w179,w362,w449],[w87,w259,w362,w418],[w87,w276,w314,w449],[w141,w174,w234,w362],[w141,w234,w259,w314]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_4 : LevelN true n54_T 3 n54_d3_4 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 512 7 [0x5b2d96c]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_5 : List (List Nat) := [[w19,w141,w234,w314],[w234,w294,w314,w449],[w38,w234,w294,w362],[w87,w202,w362,w418],[w87,w234,w314,w449],[w38,w87,w234,w362],[w234,w293,w362,w418],[w141,w226,w234,w314],[w17,w141,w234,w314],[w26,w141,w234,w314],[w141,w276,w288,w362],[w234,w299,w362,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_5 : LevelN true n54_T 3 n54_d3_5 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x5bd6f85d6e30d6d,0x5cd725c56d5c217]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_6 : List (List Nat) := [[w159,w234,w329,w468],[w31,w220,w234,w468],[w234,w358,w467,w468],[w150,w234,w259,w329],[w259,w314,w384,w468],[w28,w234,w329,w468],[w150,w234,w263,w329],[w234,w310,w329,w468],[w31,w64,w234,w468],[w234,w362,w435,w468],[w234,w343,w409,w468],[w234,w317,w329,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_6 : LevelN true n54_T 3 n54_d3_6 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 512 7 [0x2a4020130db2e973,0x15261]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_7 : List (List Nat) := [[w8,w150,w234,w329],[w118,w150,w234,w329],[w143,w234,w314,w449],[w26,w234,w329,w485],[w143,w234,w276,w314],[w150,w234,w329,w379],[w26,w150,w234,w329],[w150,w234,w329,w483],[w43,w150,w234,w329],[w117,w150,w234,w329],[w150,w194,w234,w329],[w150,w234,w336,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_7 : LevelN true n54_T 3 n54_d3_7 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x5ea228862087e1e,0xdc]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_8 : List (List Nat) := [[w19,w150,w234,w329],[w150,w234,w329,w459],[w150,w234,w305,w329],[w14,w150,w234,w329],[w150,w202,w234,w329],[w150,w234,w329,w395],[w109,w150,w234,w329],[w17,w150,w234,w329],[w202,w314,w384,w468],[w276,w314,w384,w486],[w234,w291,w314,w449],[w93,w141,w276,w314]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_8 : LevelN true n54_T 3 n54_d3_8 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x8a2272f97d5f17b,0x5b9812a580]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_9 : List (List Nat) := [[w234,w314,w329,w478],[w184,w234,w314,w329],[w141,w202,w234,w314],[w109,w141,w234,w314],[w144,w234,w314,w449],[w234,w362,w467,w476],[w276,w292,w362,w418],[w141,w191,w402,w418],[w362,w384,w418,w478],[w38,w234,w291,w362],[w234,w362,w467,w469],[w141,w186,w234,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_9 : LevelN true n54_T 3 n54_d3_9 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x5b8a92f95860444,0x608c38a16d11627,0x6158161183]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_10 : List (List Nat) := [[w234,w362,w437,w478],[w141,w234,w362,w365],[w128,w276,w294,w362],[w128,w141,w234,w402],[w38,w166,w179,w329],[w31,w144,w234,w418],[w144,w234,w362,w467],[w38,w144,w234,w362],[w234,w362,w368,w467],[w234,w402,w434,w468],[w132,w329,w400,w468],[w54,w234,w342,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_10 : LevelN true n54_T 3 n54_d3_10 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x6218661d865b558,0x62e338bd8262582,0x6358c]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_11 : List (List Nat) := [[w234,w342,w432,w468],[w29,w329,w371,w468],[w234,w362,w455,w477],[w158,w281,w329,w418],[w141,w281,w306,w418],[w146,w276,w362,w418],[w141,w270,w362,w418],[w141,w276,w362,w416],[w234,w362,w464,w477],[w270,w362,w437,w468],[w158,w329,w400,w418],[w158,w280,w329,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_11 : LevelN true n54_T 3 n54_d3_11 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 512 7 [0x32792c8e431f8e]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_12 : List (List Nat) := [[w141,w306,w400,w418],[w80,w362,w369,w449],[w141,w251,w362,w418],[w141,w215,w402,w418],[w141,w215,w276,w314],[w141,w273,w362,w418],[w95,w314,w329,w468],[w80,w234,w289,w329],[w128,w166,w384,w468],[w87,w128,w234,w362],[w128,w234,w291,w362],[w128,w141,w166,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_12 : LevelN true n54_T 3 n54_d3_12 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 512 7 [0x72b94]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_13 : List (List Nat) := [[w128,w144,w234,w362],[w128,w362,w382,w468],[w128,w181,w329,w362],[w128,w141,w234,w348],[w80,w166,w179,w329],[w26,w128,w141,w234],[w128,w234,w294,w362],[w29,w128,w141,w234],[w128,w141,w234,w391],[w128,w329,w389,w468],[w128,w141,w400,w418],[w66,w166,w179,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_13 : LevelN true n54_T 3 n54_d3_13 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x665989023f56d82,0x66d9961d9a]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_14 : List (List Nat) := [[w128,w141,w276,w286],[w128,w143,w276,w314],[w141,w186,w402,w418],[w141,w186,w276,w314],[w141,w402,w418,w478],[w141,w272,w362,w418],[w141,w276,w362,w412],[w234,w355,w467,w468],[w276,w362,w418,w424],[w234,w355,w467,w480],[w81,w329,w402,w478],[w4,w141,w402,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_14 : LevelN true n54_T 3 n54_d3_14 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x9219f67d9e6759c,0x1a392da1921a0]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_15 : List (List Nat) := [[w141,w296,w402,w418],[w141,w276,w287,w362],[w234,w302,w362,w449],[w62,w179,w199,w449],[w141,w276,w362,w417],[w141,w276,w397,w418],[w94,w314,w329,w468],[w132,w150,w276,w329],[w28,w94,w329,w468],[w113,w150,w329,w418],[w272,w362,w436,w468],[w150,w234,w362,w457]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_15 : LevelN true n54_T 3 n54_d3_15 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x69e26695a6695a4,0x6a5a76a1a7]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_16 : List (List Nat) := [[w150,w228,w234,w329],[w234,w314,w383,w468],[w141,w272,w348,w418],[w80,w179,w362,w446],[w141,w400,w418,w486],[w141,w276,w348,w416],[w80,w179,w356,w449],[w141,w276,w295,w418],[w38,w179,w356,w449],[w38,w179,w362,w446],[w141,w231,w362,w418],[w141,w234,w314,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_16 : LevelN true n54_T 3 n54_d3_16 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x679aa941aa2a401,0x95dad6b1ac679ab,0x5adad]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_17 : List (List Nat) := [[w141,w234,w362,w416],[w141,w284,w362,w418],[w31,w179,w356,w418],[w141,w272,w402,w418],[w141,w272,w361,w418],[w141,w272,w362,w416],[w82,w141,w272,w362],[w29,w141,w272,w418],[w141,w272,w401,w418],[w39,w179,w362,w446],[w32,w179,w362,w418],[w141,w272,w314,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_17 : LevelN true n54_T 3 n54_d3_17 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x6b65a6c1a46bd6b]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_18 : List (List Nat) := [[w62,w179,w362,w446],[w45,w179,w356,w418],[w45,w179,w362,w415],[w141,w276,w314,w416],[w141,w276,w361,w416],[w82,w141,w276,w361],[w62,w179,w356,w449],[w29,w141,w276,w416],[w141,w276,w402,w416],[w141,w231,w362,w416],[w30,w179,w356,w418],[w141,w276,w313,w416]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_18 : LevelN true n54_T 3 n54_d3_18 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x96db56d1b36b65b,0x1b5]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_19 : List (List Nat) := [[w61,w179,w356,w449],[w154,w234,w362,w449],[w234,w309,w329,w481],[w150,w234,w329,w481],[w150,w234,w356,w449],[w150,w234,w362,w446],[w45,w150,w234,w362],[w231,w314,w329,w468],[w144,w234,w314,w468],[w231,w362,w437,w468],[w144,w234,w348,w418],[w80,w181,w329,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_19 : LevelN true n54_T 3 n54_d3_19 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x6b9b76d8892a9b6,0x985b1985b26e661,0x6e5b76b5b8579ba,0x995b76ed5e]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_20 : List (List Nat) := [[w144,w234,w362,w405],[w80,w144,w234,w362],[w234,w362,w434,w481],[w80,w234,w362,w450],[w31,w66,w234,w481],[w234,w356,w464,w481],[w231,w362,w434,w468],[w231,w313,w329,w468],[w234,w356,w464,w468],[w80,w135,w234,w446],[w45,w135,w234,w405],[w45,w80,w135,w234]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_20 : LevelN true n54_T 3 n54_d3_20 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x581be954896f5b7,0x6fda0955b56e160]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_21 : List (List Nat) := [[w82,w329,w400,w486],[w82,w136,w276,w329],[w234,w342,w405,w481],[w272,w362,w418,w423],[w234,w312,w329,w481],[w151,w234,w329,w486],[w151,w272,w329,w418],[w45,w152,w234,w362],[w151,w276,w329,w416],[w234,w314,w384,w486],[w93,w314,w329,w481],[w231,w314,w329,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_21 : LevelN true n54_T 3 n54_d3_21 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x850aa9aa689a269,0x96a6e7125770e6b,0x9c01d7125b9bdc4,0x6b5c458a10]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_22 : List (List Nat) := [[w234,w314,w329,w487],[w144,w234,w314,w329],[w144,w234,w314,w481],[w144,w234,w314],[w234,w314,w330,w481],[w45,w135,w234,w314],[w234,w292,w362,w418],[w231,w362,w437,w486],[w144,w234,w362,w437],[w144,w391,w418,w481],[w144,w234,w356,w418],[w82,w181,w329,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_22 : LevelN true n54_T 3 n54_d3_22 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x609899c96772210,0x57274729c570d63,0x71d6759e6f84a04,0x6edcc6ed6362562,0x9d9c3]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_23 : List (List Nat) := [[w144,w234,w362,w415],[w30,w144,w234,w418],[w127,w144,w234,w362],[w47,w144,w234,w362],[w144,w234,w391,w418],[w144,w234,w314,w362],[w144,w234,w314,w418],[w62,w144,w234,w362],[w62,w181,w329,w362],[w234,w361,w437,w486],[w234,w356,w418,w450],[w231,w362,w434,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_23 : LevelN true n54_T 3 n54_d3_23 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x73dca729ce70dcc,0x990b09d61059d5c,0x168]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_24 : List (List Nat) := [[w231,w313,w329,w486],[w30,w135,w234,w418],[w82,w276,w295,w329],[w38,w45,w135,w234],[w82,w145,w276,w362],[w45,w135,w234,w467],[w45,w135,w234,w415],[w37,w45,w135,w234],[w12,w45,w135,w234],[w45,w135,w234,w422],[w45,w135,w234,w316],[w276,w361,w418,w425]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_24 : LevelN true n54_T 3 n54_d3_24 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x735d06d5c45a26c]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_25 : List (List Nat) := [[w272,w362,w418,w425],[w237,w362,w437,w486],[w45,w362,w369,w418],[w45,w182,w362,w418],[w45,w62,w135,w234],[w141,w234,w362,w408],[w141,w276,w314,w408],[w6,w179,w362,w466],[w6,w179,w362,w464],[w110,w141,w362,w418],[w130,w141,w276,w362],[w6,w179,w314,w329]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_25 : LevelN true n54_T 3 n54_d3_25 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 512 7 [0xe9f4ba369]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_26 : List (List Nat) := [[w6,w150,w234,w329],[w141,w234,w309,w329],[w141,w150,w234,w329],[w141,w329,w389,w418],[w141,w234,w362,w434],[w31,w66,w179,w234],[w38,w179,w362,w456],[w141,w276,w314,w434],[w141,w361,w400,w418],[w141,w329,w348,w371],[w79,w179,w362,w415],[w141,w253,w362,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_26 : LevelN true n54_T 3 n54_d3_26 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x2f8bf114c474db6,0x5d6754bf115d4,0x1d59edd6]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_27 : List (List Nat) := [[w234,w362,w368,w437],[w234,w294,w314,w329],[w87,w191,w362,w418],[w87,w234,w314,w329],[w141,w191,w391,w418],[w141,w191,w234,w314],[w93,w141,w234,w314],[w234,w362,w463,w484],[w234,w362,w449,w452],[w120,w150,w329,w418],[w234,w362,w462,w485],[w155,w234,w362,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_27 : LevelN true n54_T 3 n54_d3_27 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x59e728d18ba0242,0x761c7611d8765d8,0x1e6845b56761283,0x779dda161f]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_28 : List (List Nat) := [[w234,w309,w329,w485],[w60,w150,w276,w418],[w150,w234,w362,w462],[w150,w234,w309,w329],[w342,w377,w418,w468],[w120,w342,w418,w468],[w234,w309,w342,w468],[w60,w377,w418,w468],[w60,w234,w309,w468],[w143,w234,w314,w468],[w143,w276,w314,w405],[w80,w143,w276,w314]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_28 : LevelN true n54_T 3 n54_d3_28 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0xa21df771de77686,0x7828a781dc77e85,0x771e118de177e8a,0x1e2]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_29 : List (List Nat) := [[w150,w234,w329,w485],[w150,w234,w362,w448],[w46,w150,w234,w362],[w143,w234,w314,w329],[w143,w276,w314,w437],[w143,w234,w314,w485],[w143,w271,w314,w418],[w46,w180,w314,w362],[w126,w143,w276,w314],[w47,w143,w276,w314],[w143,w234,w314,w418],[w143,w234,w314]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_29 : LevelN true n54_T 3 n54_d3_29 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x2fcbe378de378dc,0x79e8f791e5791e3]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_30 : List (List Nat) := [[w51,w143,w276,w314],[w31,w180,w314,w362],[w46,w134,w234,w314],[w9,w150,w234,w329],[w234,w304,w314,w329],[w150,w219,w276,w418],[w150,w233,w362,w449],[w145,w150,w276,w418],[w150,w234,w361,w449],[w150,w234,w331,w449],[w150,w234,w298,w362],[w24,w150,w234,w362]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_30 : LevelN true n54_T 3 n54_d3_30 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x2a4b77797186971,0x370dc5e9795e1e8,0x1eb7a9e9]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_31 : List (List Nat) := [[w150,w234,w304,w329],[w150,w218,w276,w418],[w140,w150,w276,w418],[w150,w234,w339,w449],[w156,w234,w362,w449],[w150,w234,w337,w449],[w150,w191,w234,w329],[w150,w234,w329,w384],[w93,w150,w234,w329],[w234,w314,w329,w476],[w190,w234,w314,w329],[w191,w314,w384,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_31 : LevelN true n54_T 3 n54_d3_31 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x3717c5eded7a9ec,0x7be83769ee37180,0xa10a97c5ef765f0,0x7cca92a5837ca2c,0x761ef7d1f2]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_32 : List (List Nat) := [[w234,w314,w329,w469],[w234,w291,w314,w329],[w93,w164,w314,w468],[w234,w314,w381,w468],[w362,w384,w418,w476],[w234,w362,w437,w476],[w185,w362,w418,w468],[w234,w362,w437,w469],[w61,w329,w389,w468],[w234,w391,w434,w468],[w101,w389,w418,w468],[w234,w342,w434,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_32 : LevelN true n54_T 3 n54_d3_32 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x9f9f32f9672a585,0x63001615f360df2,0xb0a7960]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_33 : List (List Nat) := [[w234,w348,w434,w468],[w80,w329,w389,w468],[w31,w66,w246,w468],[w31,w66,w227,w468],[w362,w389,w462,w468],[w66,w389,w449,w468],[w150,w276,w418,w434],[w276,w350,w434,w468],[w276,w286,w434,w468],[w253,w342,w418,w468],[w237,w362,w434,w468],[w36,w362,w371,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_33 : LevelN true n54_T 3 n54_d3_33 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0xa85f8a8160005f6]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_34 : List (List Nat) := [[w88,w362,w389,w449],[w362,w389,w464,w468],[w60,w380,w418,w468],[w60,w400,w418,w468],[w234,w342,w407,w468],[w234,w342,w415,w468],[w234,w362,w364,w468],[w66,w234,w342,w468],[w66,w234,w320,w468],[w66,w246,w449,w468],[w72,w234,w464,w468],[w232,w362,w464,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_34 : LevelN true n54_T 3 n54_d3_34 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x785fa7e5f77d5b2,0x1fc7ec632267f]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_35 : List (List Nat) := [[w234,w342,w438,w468],[w61,w329,w371,w468],[w60,w234,w342,w468],[w234,w342,w405,w486],[w88,w329,w348,w371],[w129,w329,w402,w468],[w31,w65,w234,w468],[w59,w402,w418,w468],[w172,w362,w418,w474],[w173,w359,w418,w468],[w77,w390,w418,w468],[w77,w179,w362,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_35 : LevelN true n54_T 3 n54_d3_35 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 1024 6 [0x17aa77f4632c1fc,0x801ffa99f5]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3_36 : List (List Nat) := [[w77,w392,w418,w468],[w123,w362,w418,w468],[w99,w362,w449,w468],[w60,w137,w276,w418],[w88,w312,w348,w449],[w320,w362,w372,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l3_36 : LevelN true n54_T 3 n54_d3_36 :=
  levelStep_fast (nl := 169) (nx := n54_x2) (hintWords 512 7 [0xfd6cbfb8d]) n54_cfg n54_l2 n54_len2 rfl (by decide +kernel)
def n54_d3 : List (List Nat) := (((((n54_d3_0 ++ n54_d3_1) ++ (n54_d3_2 ++ n54_d3_3)) ++ ((n54_d3_4 ++ n54_d3_5) ++ (n54_d3_6 ++ (n54_d3_7 ++ n54_d3_8)))) ++ (((n54_d3_9 ++ n54_d3_10) ++ (n54_d3_11 ++ n54_d3_12)) ++ ((n54_d3_13 ++ n54_d3_14) ++ (n54_d3_15 ++ (n54_d3_16 ++ n54_d3_17))))) ++ ((((n54_d3_18 ++ n54_d3_19) ++ (n54_d3_20 ++ n54_d3_21)) ++ ((n54_d3_22 ++ n54_d3_23) ++ (n54_d3_24 ++ (n54_d3_25 ++ n54_d3_26)))) ++ (((n54_d3_27 ++ n54_d3_28) ++ (n54_d3_29 ++ (n54_d3_30 ++ n54_d3_31))) ++ ((n54_d3_32 ++ n54_d3_33) ++ (n54_d3_34 ++ (n54_d3_35 ++ n54_d3_36))))))
theorem n54_l3 : LevelN true n54_T 3 n54_d3 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n54_l3_0 n54_l3_1) (LevelN_append n54_l3_2 n54_l3_3)) (LevelN_append (LevelN_append n54_l3_4 n54_l3_5) (LevelN_append n54_l3_6 (LevelN_append n54_l3_7 n54_l3_8)))) (LevelN_append (LevelN_append (LevelN_append n54_l3_9 n54_l3_10) (LevelN_append n54_l3_11 n54_l3_12)) (LevelN_append (LevelN_append n54_l3_13 n54_l3_14) (LevelN_append n54_l3_15 (LevelN_append n54_l3_16 n54_l3_17))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n54_l3_18 n54_l3_19) (LevelN_append n54_l3_20 n54_l3_21)) (LevelN_append (LevelN_append n54_l3_22 n54_l3_23) (LevelN_append n54_l3_24 (LevelN_append n54_l3_25 n54_l3_26)))) (LevelN_append (LevelN_append (LevelN_append n54_l3_27 n54_l3_28) (LevelN_append n54_l3_29 (LevelN_append n54_l3_30 n54_l3_31))) (LevelN_append (LevelN_append n54_l3_32 n54_l3_33) (LevelN_append n54_l3_34 (LevelN_append n54_l3_35 n54_l3_36))))))
def n54_x3 := toC16 n54_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len3 : 438 = n54_d3.length := by decide +kernel
def n54_d4_0 : List (List Nat) := [[w118,w362,w418,w449,w477],[w190,w276,w362,w418,w449],[w122,w362,w418,w449,w468],[w70,w276,w329,w418,w490],[w222,w276,w362,w418,w479],[w84,w249,w362,w418,w449],[w70,w281,w329,w418,w468],[w70,w249,w329,w418,w468],[w96,w222,w362,w418,w468],[w222,w263,w362,w418,w468],[w222,w276,w348,w418,w468],[w223,w276,w362,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_0 : LevelN true n54_T 4 n54_d4_0 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x320043a0d70e]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_1 : List (List Nat) := [[w68,w276,w329,w418,w468],[w224,w234,w362,w449,w468],[w70,w128,w276,w329,w468],[w70,w276,w329,w418,w486],[w70,w141,w276,w329,w418],[w70,w276,w329,w405,w468],[w70,w276,w418,w441,w468],[w35,w70,w276,w418,w468],[w109,w362,w418,w449,w478],[w168,w276,w329,w418,w468],[w169,w276,w418,w449,w468],[w234,w362,w418,w449,w478]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_1 : LevelN true n54_T 4 n54_d4_1 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 512 7 [0x15aac9148801]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_2 : List (List Nat) := [[w73,w276,w362,w418,w478],[w184,w276,w329,w362,w418],[w141,w226,w276,w362,w418],[w56,w141,w276,w362,w418],[w72,w276,w418,w449,w490],[w72,w84,w276,w418,w449],[w85,w276,w362,w418,w449],[w72,w79,w276,w418,w468],[w72,w276,w329,w418,w468],[w60,w72,w276,w418,w468],[w141,w276,w362,w418,w490],[w234,w362,w413,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_2 : LevelN true n54_T 4 n54_d4_2 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x178605795d5715b,0x314]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_3 : List (List Nat) := [[w234,w362,w418,w445,w468],[w232,w362,w413,w449,w468],[w76,w276,w362,w418,w468],[w234,w362,w411,w449,w468],[w5,w179,w362,w418,w449],[w84,w274,w362,w418,w449],[w84,w276,w360,w418,w449],[w79,w187,w276,w362,w418],[w128,w141,w276,w362,w404],[w141,w276,w362,w404,w405],[w141,w276,w362,w418,w426],[w125,w141,w276,w362,w404]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_3 : LevelN true n54_T 4 n54_d4_3 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x18061c505ec4c5f,0x601807057c37]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_4 : List (List Nat) := [[w209,w389,w418,w449,w468],[w35,w276,w362,w418,w490],[w71,w276,w418,w449,w468],[w128,w234,w362,w449,w486],[w128,w141,w234,w362,w449],[w128,w141,w276,w314,w449],[w276,w291,w362,w418,w449],[w125,w234,w362,w449,w468],[w95,w362,w418,w449,w468],[w234,w362,w363,w449,w468],[w128,w166,w234,w449,w468],[w109,w166,w329,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_4 : LevelN true n54_T 4 n54_d4_4 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x211610b5601e70f,87]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_5 : List (List Nat) := [[w128,w234,w362,w449,w481],[w128,w179,w234,w362,w449],[w128,w234,w348,w449,w468],[w128,w234,w362,w439,w468],[w128,w276,w362,w440,w468],[w109,w162,w329,w418,w468],[w109,w141,w259,w362,w418],[w199,w276,w329,w418,w468],[w109,w166,w418,w449,w468],[w109,w178,w362,w418,w468],[w109,w362,w418,w449,w481],[w109,w352,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_5 : LevelN true n54_T 4 n54_d4_5 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 512 7 [0x100a1ac414]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_6 : List (List Nat) := [[w109,w362,w418,w442,w468],[w132,w276,w362,w449,w486],[w132,w141,w276,w362,w449],[w113,w362,w418,w449,w486],[w113,w141,w362,w418,w449],[w147,w276,w362,w418,w449],[w276,w390,w418,w457,w468],[w113,w362,w436,w449,w468],[w132,w362,w393,w449,w468],[w113,w132,w362,w449,w468],[w94,w362,w418,w449,w468],[w132,w234,w362,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_6 : LevelN true n54_T 4 n54_d4_6 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2 64 []) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_7 : List (List Nat) := [[w31,w167,w276,w418,w468],[w94,w132,w362,w449,w468],[w15,w167,w276,w418,w468],[w198,w276,w362,w418,w468],[w228,w276,w314,w329,w468],[w276,w362,w383,w418,w468],[w244,w276,w362,w418,w468],[w141,w272,w362,w418,w449],[w141,w276,w362,w416,w449],[w35,w276,w329,w418,w486],[w234,w362,w409,w449,w481],[w162,w276,w329,w418,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_7 : LevelN true n54_T 4 n54_d4_7 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x59563c687858c1a,0x22566]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_8 : List (List Nat) := [[w234,w276,w314,w329,w481],[w144,w234,w276,w362,w418],[w45,w135,w234,w276,w418],[w231,w362,w418,w449,w468],[w144,w276,w362,w418,w468],[w234,w362,w405,w449,w486],[w234,w362,w416,w449,w468],[w276,w362,w418,w450,w468],[w31,w276,w356,w418,w468],[w79,w276,w362,w418,w486],[w74,w276,w362,w416,w468],[w231,w362,w416,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_8 : LevelN true n54_T 4 n54_d4_8 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x5a1672a4aa1e0aa,0xc8967c87205a716,0x210b0c93255b96d,0x5c570]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_9 : List (List Nat) := [[w30,w276,w356,w418,w468],[w32,w276,w362,w418,w468],[w73,w272,w362,w418,w468],[w144,w276,w362,w418,w449],[w109,w329,w362,w418,w481],[w231,w362,w418,w449,w486],[w234,w362,w418,w449,w487],[w144,w276,w329,w362,w418],[w144,w276,w362,w418,w481],[w144,w276,w362,w418],[w234,w362,w416,w449,w486],[w276,w362,w418,w450,w481]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_9 : LevelN true n54_T 4 n54_d4_9 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x5cb295d3292a972,0x5e979cb9775d975,0x5ff345f7325ef2e,0x170604b0cb736]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_10 : List (List Nat) := [[w31,w276,w356,w418,w481],[w74,w276,w362,w416,w486],[w231,w362,w416,w449,w486],[w30,w276,w356,w418,w481],[w45,w135,w276,w418,w449],[w45,w135,w276,w418],[w32,w276,w362,w418,w481],[w73,w272,w362,w418,w486],[w237,w362,w418,w449,w486],[w45,w104,w362,w418,w481],[w45,w135,w276,w362,w418],[w234,w362,w408,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_10 : LevelN true n54_T 4 n54_d4_10 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0xcb98360582cb581,0x5cd86ca73b61183,0x183]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_11 : List (List Nat) := [[w35,w141,w276,w329,w418],[w141,w276,w329,w349,w418],[w141,w234,w314,w329,w449],[w141,w162,w276,w329,w418],[w141,w234,w314,w449,w468],[w141,w234,w362,w405,w449],[w8,w179,w329,w362,w418],[w8,w31,w179,w362,w418],[w141,w276,w362,w418,w482],[w7,w141,w276,w362,w418],[w141,w259,w263,w362,w418],[w42,w179,w276,w362,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_11 : LevelN true n54_T 4 n54_d4_11 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x61c202fc2d2f845,0x628606233f2ff3e,0xc11818b]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_12 : List (List Nat) := [[w22,w179,w362,w418,w449],[w141,w276,w314,w405,w449],[w8,w179,w314,w362,w449],[w79,w141,w276,w362,w418],[w141,w148,w276,w362,w418],[w141,w276,w362,w406,w418],[w141,w264,w276,w362,w418],[w108,w141,w259,w362,w418],[w125,w141,w234,w362,w449],[w125,w141,w276,w314,w449],[w276,w294,w362,w418,w449],[w87,w276,w362,w418,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_12 : LevelN true n54_T 4 n54_d4_12 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x6258e2618d62342,0x640bf30460d158c,0x191]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_13 : List (List Nat) := [[w141,w234,w259,w362,w418],[w141,w234,w276,w314,w449],[w234,w294,w362,w418,w449],[w87,w234,w362,w418,w449],[w141,w226,w234,w362,w418],[w141,w234,w314,w449],[w141,w276,w297,w362,w418],[w141,w174,w276,w362,w418],[w141,w259,w276,w314,w418],[w159,w234,w362,w449,w468],[w162,w234,w329,w418,w468],[w220,w234,w362,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_13 : LevelN true n54_T 4 n54_d4_13 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x651936459364990,0x669996634d65995,0x31d986559b64b4d,0xb59c66cc561cc8,0x64d926788b1819d,0x1a1d21a06819f]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_14 : List (List Nat) := [[w160,w276,w329,w418,w468],[w234,w282,w362,w449,w468],[w162,w263,w329,w418,w468],[w163,w276,w329,w418,w468],[w234,w358,w418,w449,w468],[w234,w362,w414,w449,w468],[w234,w362,w410,w449,w468],[w234,w362,w376,w449,w468],[w150,w234,w259,w362,w449],[w234,w259,w314,w329,w468],[w259,w362,w384,w418,w468],[w234,w362,w431,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_14 : LevelN true n54_T 4 n54_d4_14 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x2134068b411d001,0x34da0d25a4005a3,0x84641a464da3]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_15 : List (List Nat) := [[w28,w276,w329,w418,w468],[w42,w234,w329,w362,w468],[w221,w234,w362,w449,w468],[w35,w234,w329,w418,w468],[w31,w171,w234,w362,w468],[w150,w234,w263,w362,w449],[w234,w263,w314,w329,w468],[w234,w311,w362,w449,w468],[w234,w314,w352,w449,w468],[w234,w329,w352,w418,w468],[w64,w234,w362,w449,w468],[w234,w329,w349,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_15 : LevelN true n54_T 4 n54_d4_15 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x69800695a5694d4,0xd0b5d0a46169b5b,0x69f5f6a061d773f]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_16 : List (List Nat) := [[w31,w234,w362,w409,w468],[w234,w362,w409,w466,w468],[w77,w234,w362,w409,w468],[w234,w317,w362,w449,w468],[w8,w150,w234,w362,w449],[w8,w234,w314,w329,w468],[w118,w150,w234,w362,w449],[w118,w234,w314,w329,w468],[w234,w276,w309,w329,w468],[w234,w276,w314,w329,w485],[w150,w234,w276,w314,w329],[w150,w234,w276,w329,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_16 : LevelN true n54_T 4 n54_d4_16 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x6ac29211aa6a061,0x62001d75ab199ac,0x18c01005ad6b5ac,0x6c0a9d976436ca9,0xda1ad6c4dc374dd,0x36a6b1b369801]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_17 : List (List Nat) := [[w117,w150,w234,w362,w449],[w150,w194,w234,w362,w449],[w19,w150,w234,w362,w449],[w150,w234,w276,w329,w449],[w150,w234,w276,w329],[w276,w314,w384,w449,w468],[w234,w314,w384,w449,w468],[w93,w276,w314,w329,w468],[w202,w234,w314,w329,w468],[w109,w234,w314,w329,w468],[w234,w276,w314,w329,w486],[w141,w234,w276,w314,w329]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_17 : LevelN true n54_T 4 n54_d4_17 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x68db86dcdc6d9b5,0x6d4a02ab6e6e1b9,0x378de2c1b6dc5ba,0x693756f9bd6f0df,0x59808377dd991,0x711a01f85070f78,0x6f03dd45c00077b,0x111c76f89215dc6,0xd38be1e444df9c1,0x71dc6115c3114be]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_18 : List (List Nat) := [[w234,w362,w418,w449,w476],[w190,w234,w362,w418,w449],[w141,w191,w276,w362,w418],[w202,w362,w384,w418,w468],[w276,w362,w384,w418,w486],[w234,w362,w418,w449,w472],[w234,w291,w362,w418,w449],[w93,w141,w276,w362,w418],[w234,w362,w418,w449,w469],[w234,w362,w367,w418,w449],[w93,w166,w418,w449,w468],[w93,w178,w362,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_18 : LevelN true n54_T 4 n54_d4_18 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x65dc0731cb729c9,0x18173735c2ca5c1,0x38739c3]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_19 : List (List Nat) := [[w93,w362,w418,w449,w481],[w168,w234,w329,w418,w468],[w234,w329,w362,w418,w478],[w184,w234,w329,w362,w418],[w141,w202,w234,w362,w418],[w199,w234,w329,w418,w468],[w109,w141,w234,w362,w418],[w128,w141,w234,w276,w362],[w144,w234,w362,w418,w449],[w234,w362,w368,w418,w449],[w234,w362,w434,w449,w468],[w234,w276,w362,w434,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_19 : LevelN true n54_T 4 n54_d4_19 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x740497338568380,0x718c173d97715c4,0x71dd111787384e7,0x759d57238a74dd2,0x2106376329e21d7,0x6376718]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_20 : List (List Nat) := [[w31,w66,w234,w276,w468],[w253,w362,w418,w449,w468],[w234,w362,w366,w449,w468],[w111,w362,w418,w449,w468],[w34,w276,w329,w418,w468],[w132,w276,w329,w348,w468],[w113,w329,w348,w418,w468],[w54,w234,w362,w464,w468],[w234,w276,w342,w405,w468],[w213,w276,w329,w418,w468],[w129,w276,w362,w449,w468],[w33,w276,w329,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_20 : LevelN true n54_T 4 n54_d4_20 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x3bcf076c0176861,0x10079376ddc]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_21 : List (List Nat) := [[w128,w141,w276,w306,w362],[w70,w276,w329,w418,w484],[w70,w158,w276,w329,w418],[w70,w141,w276,w306,w418],[w121,w141,w276,w362,w418],[w122,w329,w362,w418,w468],[w228,w362,w418,w449,w477],[w141,w276,w362,w418,w484],[w234,w362,w405,w449,w477],[w234,w362,w418,w444,w468],[w234,w356,w418,w449,w477],[w38,w234,w362,w449,w477]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_21 : LevelN true n54_T 4 n54_d4_21 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x78b97571e077f94,0xe6798e6de478d5e]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_22 : List (List Nat) := [[w234,w362,w413,w449,w477],[w234,w362,w418,w444,w477],[w44,w234,w362,w418,w477],[w3,w179,w362,w418,w449],[w158,w276,w329,w348,w418],[w68,w158,w276,w329,w418],[w38,w189,w234,w362,w449],[w141,w276,w306,w348,w418],[w141,w276,w306,w362,w405],[w141,w276,w362,w418,w425],[w125,w141,w276,w306,w362],[w38,w179,w193,w362,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_22 : LevelN true n54_T 4 n54_d4_22 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x7a1e779b97e6314,0x1c1ea1e79f78d5e,0x31278de3]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_23 : List (List Nat) := [[w193,w389,w418,w449,w468],[w141,w215,w276,w362,w418],[w215,w276,w314,w329,w468],[w125,w234,w329,w362,w468],[w125,w276,w314,w329,w468],[w141,w276,w362,w418,w471],[w234,w362,w418,w447,w468],[w1,w141,w276,w362,w418],[w95,w329,w362,w418,w468],[w234,w289,w314,w449,w468],[w234,w289,w329,w418,w468],[w128,w234,w362,w384,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_23 : LevelN true n54_T 4 n54_d4_23 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x184797b1ec7af0f,0xe91ee78c607b7a3,0x7c5f07bcfa]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_24 : List (List Nat) := [[w93,w166,w329,w418,w468],[w128,w166,w234,w329,w468],[w128,w234,w329,w362,w481],[w128,w179,w234,w329,w362],[w128,w234,w325,w362,w468],[w128,w234,w329,w362,w486],[w128,w141,w234,w329,w362],[w128,w141,w234,w362,w468],[w128,w141,w234,w362],[w128,w234,w329,w348,w468],[w128,w276,w314,w325,w468],[w128,w276,w314,w329,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_24 : LevelN true n54_T 4 n54_d4_24 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x7cfa97c001ea038,0xea5f113cca7d089,0x7d8b01e42d7d486,0x7e7ae7dd612fc2d,0x7edf17e82d0b4bf,0x7ddfd185f37f3ae,0x3f4be3f47e]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_25 : List (List Nat) := [[w128,w141,w276,w314,w329],[w128,w141,w276,w314,w468],[w128,w141,w276,w348,w418],[w10,w166,w179,w418,w449],[w128,w141,w276,w307,w362],[w38,w166,w179,w362,w449],[w128,w141,w276,w314],[w128,w276,w314,w329,w485],[w128,w150,w276,w314,w329],[w66,w166,w234,w449,w468],[w128,w276,w326,w362,w468],[w128,w276,w329,w350,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_25 : LevelN true n54_T 4 n54_d4_25 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0xed900ed5f77f8ff,0x804be405ec70dd4,0x1ff2f8dd]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_26 : List (List Nat) := [[w109,w329,w362,w418,w478],[w109,w141,w202,w362,w418],[w162,w276,w329,w418,w478],[w162,w188,w276,w329,w418],[w141,w162,w202,w276,w418],[w141,w186,w276,w362,w418],[w168,w234,w314,w449,w468],[w169,w234,w418,w449,w468],[w141,w276,w362,w418,w478],[w234,w355,w418,w449,w468],[w234,w362,w405,w449,w480],[w234,w362,w418,w439,w480]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_26 : LevelN true n54_T 4 n54_d4_26 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x73e021144411444,0x8198a81604ee603,0x2288981fbc]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_27 : List (List Nat) := [[w276,w362,w418,w437,w478],[w58,w276,w362,w418,w478],[w234,w314,w362,w449,w480],[w234,w355,w418,w449,w480],[w81,w276,w329,w362,w478],[w234,w362,w414,w449,w480],[w234,w362,w418,w446,w480],[w4,w141,w276,w362,w418],[w184,w234,w362,w405,w449],[w160,w188,w276,w329,w418],[w184,w234,w314,w362,w449],[w141,w202,w263,w362,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_27 : LevelN true n54_T 4 n54_d4_27 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x2a48907a08135d0,0xd00be82a09ef37a,0x1144f82c8aeec89,0x30605714a9]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_28 : List (List Nat) := [[w141,w202,w276,w348,w418],[w141,w276,w296,w362,w418],[w108,w141,w202,w362,w418],[w141,w202,w276,w314,w418],[w150,w202,w276,w329,w418],[w141,w276,w362,w365,w418],[w141,w276,w362,w418,w470],[w234,w357,w418,w449,w468],[w0,w141,w276,w362,w418],[w109,w327,w362,w418,w468],[w109,w329,w352,w418,w468],[w8,w109,w141,w362,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_28 : LevelN true n54_T 4 n54_d4_28 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x8348b832051158a,0x7184580d0530605,0x1c1d16f1052fbc4,0x40e1018205f1bc5]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_29 : List (List Nat) := [[w109,w141,w276,w348,w418],[w109,w141,w203,w362,w418],[w109,w141,w276,w314,w418],[w109,w150,w276,w329,w418],[w35,w276,w329,w436,w468],[w234,w390,w418,w457,w468],[w113,w329,w362,w436,w468],[w132,w329,w362,w393,w468],[w113,w132,w329,w362,w468],[w35,w132,w276,w329,w468],[w132,w141,w276,w329,w362],[w94,w329,w362,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_29 : LevelN true n54_T 4 n54_d4_29 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x71c8c70c7011611,0x2126f88c]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_30 : List (List Nat) := [[w132,w234,w329,w362,w468],[w31,w167,w234,w418,w468],[w132,w276,w314,w329,w468],[w94,w132,w329,w362,w468],[w15,w167,w234,w418,w468],[w28,w132,w276,w329,w468],[w38,w167,w234,w449,w468],[w132,w276,w329,w362,w486],[w35,w329,w393,w418,w468],[w35,w113,w329,w418,w468],[w113,w141,w329,w362,w418],[w113,w329,w335,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_30 : LevelN true n54_T 4 n54_d4_30 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x8509685213849a5]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_31 : List (List Nat) := [[w198,w234,w362,w418,w468],[w113,w329,w362,w418,w486],[w113,w314,w329,w418,w468],[w147,w276,w329,w362,w418],[w147,w276,w362,w418,w468],[w228,w356,w418,w449,w468],[w228,w362,w418,w446,w468],[w150,w228,w234,w362,w449],[w228,w234,w314,w329,w468],[w234,w362,w383,w418,w468],[w234,w244,w362,w418,w468],[w141,w272,w329,w362,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_31 : LevelN true n54_T 4 n54_d4_31 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0xeefcce641d85612,0xf2e17f24dc05000,0x1e3c88675b08218,0x59619eae18]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_32 : List (List Nat) := [[w141,w276,w329,w362,w416],[w141,w272,w362,w418,w468],[w141,w276,w348,w418,w486],[w141,w276,w362,w416,w468],[w38,w179,w362,w449,w481],[w141,w234,w362,w418,w486],[w31,w179,w362,w418,w481],[w141,w272,w276,w362,w418],[w141,w272,w362,w418,w486],[w141,w272,w362,w418],[w45,w179,w362,w418,w481],[w141,w276,w314,w418,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_32 : LevelN true n54_T 4 n54_d4_32 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x2661a873d186966,0x88620f57d48761d,0xf6e242fe2388879,0xf4628f5e2728a26,0xf8e2cf462b8aa29,0x8c7bbf9a2ff9222,0x8cc708be2343a32]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_33 : List (List Nat) := [[w141,w276,w361,w418,w486],[w141,w276,w362,w416,w418],[w141,w276,w362,w416,w486],[w141,w276,w362,w416],[w82,w141,w276,w362,w486],[w234,w309,w362,w449,w481],[w150,w234,w362,w449,w481],[w234,w314,w329,w468,w481],[w234,w314,w348,w449,w481],[w234,w314,w356,w449,w468],[w234,w314,w362,w446,w468],[w231,w329,w362,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_33 : LevelN true n54_T 4 n54_d4_33 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x1e4798d634fa228,0xfb2331c3dc89222,0xf5237f5234f9e29,0xfc239f5a381e479,0x4a358a9e3fca3b,0x9023f43e3e8f489,0x8fbd92aa42904dc,0x2a644fe4a93863f,0xf94a7fe640fa430,0x24388a45fe641]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_34 : List (List Nat) := [[w144,w234,w362,w418,w468],[w234,w329,w348,w418,w481],[w234,w329,w356,w418,w468],[w234,w329,w348,w418,w486],[w234,w362,w418,w450,w468],[w31,w234,w356,w418,w468],[w31,w234,w362,w405,w481],[w60,w276,w362,w418,w486],[w238,w362,w418,w449,w481],[w230,w362,w418,w449,w481],[w234,w362,w407,w449,w481],[w234,w356,w405,w449,w481]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_34 : LevelN true n54_T 4 n54_d4_34 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x249490ff523244,0x3da03a8f92301d,0x3db7e8ffa000e1,0x3974982251324b,0x935e9889]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_35 : List (List Nat) := [[w234,w356,w415,w449,w468],[w234,w356,w418,w446,w468],[w45,w234,w356,w418,w468],[w276,w362,w416,w434,w468],[w234,w312,w356,w449,w468],[w231,w329,w362,w416,w468],[w30,w234,w356,w418,w468],[w38,w234,w356,w449,w468],[w234,w356,w405,w449,w468],[w82,w272,w329,w362,w468],[w45,w135,w234,w418,w468],[w82,w276,w329,w348,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_35 : LevelN true n54_T 4 n54_d4_35 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x11149c8c5efbea,0x405480fc418079,0x22047493d1ca4e,0x25280e8a9283d3,0x4ab0212a253]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_36 : List (List Nat) := [[w82,w276,w329,w361,w468],[w234,w362,w405,w446,w468],[w66,w234,w362,w449,w481],[w234,w362,w405,w464,w481],[w79,w234,w362,w405,w481],[w83,w234,w362,w449,w481],[w234,w362,w405,w446,w481],[w45,w234,w362,w405,w481],[w234,w362,w415,w446,w468],[w45,w234,w362,w415,w468],[w42,w234,w362,w449,w481],[w239,w362,w418,w449,w481]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_36 : LevelN true n54_T 4 n54_d4_36 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x89114f4056a35,0x9a1124492b24c,0x252112225e840b,0x1193de]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_37 : List (List Nat) := [[w234,w362,w406,w449,w481],[w272,w362,w418,w437,w468],[w58,w272,w362,w418,w468],[w32,w234,w362,w418,w468],[w39,w234,w362,w446,w468],[w234,w312,w362,w449,w481],[w151,w276,w329,w418,w486],[w234,w314,w329,w481],[w234,w314,w356,w449,w481],[w234,w314,w362,w446,w481],[w45,w234,w314,w362,w481],[w234,w362,w384,w418,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_37 : LevelN true n54_T 4 n54_d4_37 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x22d45c95c59a45,0x10e4b030c4f812,0xad4b90452d259,0xaa03a2a80e8aa,0x1147b21e12f413,0x40f15244d2c089,0x2624c29820a8a9,0x415824fa418263,0x26482b041f28a7,0x794ba9952d8ae]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_38 : List (List Nat) := [[w93,w329,w362,w418,w481],[w231,w329,w362,w418,w486],[w234,w329,w362,w418,w487],[w144,w234,w329,w362,w418],[w144,w234,w362,w418,w481],[w144,w234,w362,w418],[w234,w329,w356,w418,w481],[w234,w329,w361,w418,w486],[w234,w362,w418,w450,w481],[w31,w234,w356,w418,w481],[w31,w234,w362,w415,w481],[w276,w362,w416,w434,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_38 : LevelN true n54_T 4 n54_d4_38 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x26766697a0e01d,0x2602faccd2fa22,0x2694c27d1341d5,0x2494d908535262,0x2704de9ba10a6d,0x2724e2cd190bac,0x3da03b0a939a63,0xc44eb0892c26a,0x2764969d9edc0e,0x792229dc51226,0x79]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_39 : List (List Nat) := [[w234,w312,w356,w449,w481],[w231,w329,w362,w416,w486],[w30,w234,w356,w418,w481],[w38,w234,w356,w449,w481],[w234,w356,w415,w449,w481],[w234,w356,w418,w446,w481],[w45,w234,w356,w418,w481],[w234,w362,w418,w447,w481],[w38,w135,w234,w449,w481],[w82,w272,w329,w362,w486],[w82,w276,w329,w362,w489],[w45,w135,w234,w418,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_39 : LevelN true n54_T 4 n54_d4_39 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x42085d049f8830,0x23a4ec9e11ca77,0x2317befa910279,0x33a4f70c1d1984,0xad4f8cea03a2a,0x9ed3e8c3]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_40 : List (List Nat) := [[w45,w135,w234,w418,w481],[w45,w135,w234,w418],[w82,w276,w329,w361,w486],[w276,w361,w418,w437,w486],[w58,w276,w361,w418,w486],[w63,w234,w362,w449,w481],[w234,w362,w415,w446,w481],[w45,w234,w362,w415,w481],[w39,w234,w362,w449,w481],[w272,w362,w418,w437,w486],[w58,w272,w362,w418,w486],[w32,w234,w362,w418,w481]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_40 : LevelN true n54_T 4 n54_d4_40 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x27f4f308529a7e,0x33b644a0940a80,0xb44ea2b51ac34,0x27e464f788b283,0x45ca1059a67]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_41 : List (List Nat) := [[w39,w234,w362,w446,w481],[w234,w357,w418,w449,w481],[w234,w330,w362,w418,w481],[w45,w362,w391,w418,w481],[w45,w91,w362,w418,w481],[w45,w234,w362,w418,w488],[w45,w135,w234,w362,w418],[w141,w276,w362,w408,w418],[w234,w314,w354,w449,w468],[w234,w329,w354,w418,w468],[w6,w179,w362,w409,w449],[w141,w268,w276,w362,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_41 : LevelN true n54_T 4 n54_d4_41 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x2642fb0ede322d,0x18450ea185743b,0x2895109953c97d,0x28b6bb0fe2028a,0x345]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_42 : List (List Nat) := [[w6,w179,w362,w405,w449],[w6,w183,w362,w418,w449],[w141,w147,w276,w362,w418],[w6,w179,w314,w362,w449],[w6,w179,w329,w362,w418],[w6,w31,w179,w362,w418],[w6,w38,w179,w362,w449],[w6,w150,w234,w362,w449],[w6,w234,w314,w329,w468],[w141,w234,w314,w329,w468],[w141,w234,w329,w348,w418],[w141,w234,w329,w362,w405]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_42 : LevelN true n54_T 4 n54_d4_42 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x28e130a3546014,0x28f87ea3c5dc40,0x205202ed1e98f,0x29051e2f00eb5d,0x223524a445f061,0x2913ee2fd49c45,0x148a94]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_43 : List (List Nat) := [[w31,w179,w234,w362,w405],[w141,w276,w362,w394,w418],[w18,w179,w362,w418,w449],[w42,w179,w234,w362,w449],[w141,w276,w329,w352,w418],[w141,w276,w309,w329,w418],[w141,w150,w276,w329,w418],[w141,w276,w314,w329,w405],[w141,w329,w348,w400,w418],[w79,w179,w234,w362,w405],[w141,w276,w348,w361,w418],[w66,w179,w234,w362,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_43 : LevelN true n54_T 4 n54_d4_43 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x205898a545104f,0x605221148c060,0x152ea4852118,0x29a232a6621298,0x1ff09e40228298,0x295]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_44 : List (List Nat) := [[w141,w276,w362,w418,w434],[w60,w141,w276,w362,w418],[w141,w276,w329,w350,w418],[w141,w161,w276,w329,w418],[w125,w141,w234,w329,w362],[w125,w141,w276,w314,w329],[w69,w141,w276,w329,w418],[w234,w294,w329,w362,w418],[w87,w234,w329,w362,w418],[w141,w191,w234,w362,w418],[w93,w141,w234,w362,w418],[w141,w234,w314,w329]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_44 : LevelN true n54_T 4 n54_d4_44 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x1e30c0a5d4da94,0xbf52818030045,0x17d8a418022a97,0x1f174ea794e9fa,0x2a039ea793329f,0x2a23a22fcbeaa1,0xc42023114fa9d,0x4515e88c5f0be,0x2d05aa8950845,0x5f99d]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_45 : List (List Nat) := [[w234,w314,w362,w449,w484],[w158,w234,w314,w362,w449],[w150,w193,w276,w329,w418],[w118,w150,w276,w329,w418],[w120,w314,w329,w418,w468],[w234,w309,w362,w449,w485],[w150,w234,w309,w362,w449],[w234,w309,w314,w329,w468],[w276,w309,w342,w418,w468],[w60,w276,w309,w418,w468],[w66,w234,w309,w449,w468],[w234,w309,w362,w462,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_45 : LevelN true n54_T 4 n54_d4_45 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x290f20a55189f,0x1ad1be3722d02d,0x2a754c0a95285b,0x2aa23d17c14aa8,0x630b638155c5b,0x2ac556aa054886,0xf80ec259572ad,0x27560aa5582af,0x2ae5551963111f]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_46 : List (List Nat) := [[w120,w309,w329,w418,w468],[w234,w309,w329,w468],[w143,w276,w314,w418,w468],[w150,w234,w362,w449,w485],[w234,w314,w329,w468,w485],[w234,w314,w348,w449,w485],[w234,w314,w362,w448,w468],[w143,w276,w314,w329,w418],[w143,w276,w314,w418,w485],[w143,w276,w314,w418],[w234,w362,w449,w463,w485],[w26,w234,w362,w449,w485]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_46 : LevelN true n54_T 4 n54_d4_46 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x154aab633001,0x23e00319800c64,0x610c618557447,0x3f41522a555ab0,0xdc566ac958a91,0x2056cad4642b4,0x7e152ad154467,0x1180fcad6342b1,0x2b9402ae0302b7,0x2bc5663fa38aba,0x2c057eaf8d82bd,0x2a18e3f87f477,0xd7aa4]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_47 : List (List Nat) := [[w234,w314,w329,w485],[w234,w314,w362,w448,w485],[w46,w234,w314,w362,w485],[w9,w150,w234,w362,w449],[w9,w234,w314,w329,w468],[w150,w234,w314,w329,w468],[w150,w234,w314,w348,w449],[w234,w304,w314,w362,w449],[w150,w234,w362,w449,w463],[w26,w150,w234,w362,w449],[w150,w234,w314,w329],[w150,w234,w329,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_47 : LevelN true n54_T 4 n54_d4_47 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x46d24044db2920,0xa935e4863ac6f,0x2b724240454ab4,0x12156b1c15fab9,0x2a7584ad95d921,0x2ab58644c762c3,0xa902432161ab4,0x291b8321b3ac4,0xdc5886c86f47b,0xdc1bd1e889ab4,0xde1bcda06e0dc,0xb01402a86f1b2,0x23f4303b1558de,0x4467eaf3a24290,0x292]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_48 : List (List Nat) := [[w150,w234,w362,w439,w449],[w150,w234,w362,w449,w491],[w8,w150,w276,w329,w418],[w43,w150,w234,w362,w449],[w150,w234,w304,w362,w449],[w117,w150,w276,w329,w418],[w150,w234,w362,w449,w454],[w14,w150,w234,w362,w449],[w150,w194,w276,w329,w418],[w150,w234,w362,w449,w458],[w17,w150,w234,w362,w449],[w150,w234,w329]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_48 : LevelN true n54_T 4 n54_d4_48 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x3698fab19ae123,0x2c91b86b06e2c8,0x2ca1b8490879b4,0x4849066d5662cb,0xc81b83706f370,0xdc59edccdb1bb,0x1bf5a237054ad0,0xa01b82a9660dc,0xde1612086f0a9,0x2d45a6b485f0de,0x48a]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_49 : List (List Nat) := [[w191,w234,w314,w329,w468],[w234,w314,w329,w384,w468],[w93,w234,w314,w329,w468],[w234,w314,w389,w449,w468],[w276,w314,w405,w434,w468],[w60,w276,w314,w405,w468],[w54,w276,w314,w329,w468],[w234,w362,w449,w461,w468],[w28,w234,w362,w449,w468],[w234,w319,w362,w449,w468],[w234,w310,w362,w449,w468],[w234,w314,w349,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_49 : LevelN true n54_T 4 n54_d4_49 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x2d70aeb596a9a0,0x2d7542b481ec57,0x25d5a600492c13,0x2d81b40054fa60,0x2d41249796d48f,0x190f2b6e26aa2,0x6c20a4d2923,0xd3829]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_50 : List (List Nat) := [[w234,w329,w362,w418,w476],[w190,w234,w329,w362,w418],[w191,w362,w384,w418,w468],[w234,w329,w362,w418,w469],[w234,w291,w329,w362,w418],[w93,w164,w362,w418,w468],[w234,w329,w362,w434,w468],[w234,w362,w405,w434,w468],[w234,w362,w434,w468],[w60,w234,w362,w405,w468],[w234,w309,w329,w348,w468],[w234,w329,w348,w405,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_50 : LevelN true n54_T 4 n54_d4_50 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x2d65aab7649adc,0x2df53cb5d6e2de,0x2de5b27c96c17d,0x4960c2a503cada,0x24e766b843c863,0x2e30c712525498,0x49b5c925893063,0xe85601e43c879,0x2e49342a494466,0xec]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_51 : List (List Nat) := [[w234,w362,w405,w419,w468],[w31,w66,w234,w405,w468],[w31,w66,w234,w468],[w234,w362,w381,w418,w468],[w276,w309,w418,w434,w468],[w10,w389,w418,w449,w468],[w38,w362,w389,w449,w468],[w253,w362,w418,w434,w468],[w36,w362,w389,w418,w468],[w276,w342,w418,w434,w468],[w276,w348,w418,w434,w468],[w60,w276,w320,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_51 : LevelN true n54_T 4 n54_d4_51 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x24c5ceb9895926,0x49f93cb6e28a95,0x24e94528575059,0x2ed5c6bbe522ed,0x4a7168446534a5,0xbca4fae4]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_52 : List (List Nat) := [[w38,w92,w362,w449,w468],[w60,w276,w348,w418,w468],[w234,w348,w407,w449,w468],[w66,w234,w348,w449,w468],[w234,w322,w362,w449,w468],[w111,w329,w362,w418,w468],[w234,w362,w407,w465,w468],[w78,w234,w362,w407,w468],[w41,w234,w362,w449,w468],[w234,w362,w415,w464,w468],[w79,w234,w362,w415,w468],[w120,w329,w348,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_52 : LevelN true n54_T 4 n54_d4_52 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x1265e8ba650af3,0x15344bd7ac4e]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_53 : List (List Nat) := [[w234,w309,w362,w464,w468],[w79,w234,w309,w362,w468],[w66,w234,w362,w464,w468],[w66,w79,w234,w362,w468],[w60,w66,w234,w362,w468],[w11,w66,w234,w362,w468],[w31,w66,w234,w449,w468],[w72,w234,w405,w449,w468],[w234,w362,w438,w464,w468],[w61,w329,w400,w418,w468],[w234,w342,w362,w405,w468],[w234,w342,w405,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_53 : LevelN true n54_T 4 n54_d4_53 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x2f655c4c254884,0x2f724c4c4482b0,0x2b05f04997c126,0x2fc5f6be97caf7,0x795fb2b093079,0xef966bdd7e2ae,0x44f4ace4c6c2f5,0x2ff966bf971aae,0x18c31cb6]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_54 : List (List Nat) := [[w234,w320,w362,w405,w468],[w234,w332,w362,w449,w468],[w234,w362,w406,w439,w468],[w129,w276,w329,w362,w468],[w65,w234,w362,w449,w468],[w276,w362,w418,w435,w468],[w59,w276,w362,w418,w468],[w172,w173,w362,w418,w468],[w173,w362,w418,w468,w474],[w2,w173,w362,w418,w468],[w173,w283,w362,w418,w468],[w276,w362,w418,w420,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_54 : LevelN true n54_T 4 n54_d4_54 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x3026024cd7c126,0x304608c0c0d9a9,0x9760ed82802]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_55 : List (List Nat) := [[w31,w64,w276,w418,w468],[w276,w299,w362,w418,w449],[w177,w276,w362,w418,w449],[w75,w276,w362,w414,w468],[w233,w362,w414,w449,w468],[w73,w276,w358,w418,w468],[w35,w276,w349,w418,w468],[w77,w263,w362,w418,w468],[w107,w362,w418,w449,w468],[w119,w362,w418,w449,w468],[w118,w352,w418,w449,w468],[w276,w343,w409,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_55 : LevelN true n54_T 4 n54_d4_55 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x4e064d035567da8,0x1aa]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_56 : List (List Nat) := [[w77,w228,w362,w418,w468],[w77,w240,w362,w418,w468],[w276,w321,w362,w418,w468],[w73,w105,w362,w418,w468],[w118,w362,w409,w449,w468],[w120,w362,w418,w449,w485],[w120,w150,w362,w418,w449],[w155,w276,w362,w418,w449],[w362,w377,w418,w462,w468],[w120,w362,w418,w462,w468],[w120,w149,w362,w418,w468],[w150,w271,w362,w418,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_56 : LevelN true n54_T 4 n54_d4_56 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x309610c1d83084,0x2ac8baa9d52c5f,0x46b1b8ab632c62]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_57 : List (List Nat) := [[w276,w314,w342,w405,w468],[w132,w362,w400,w449,w468],[w228,w276,w342,w418,w468],[w54,w276,w342,w418,w468],[w120,w362,w418,w464,w468],[w66,w276,w342,w418,w468],[w276,w342,w418,w432,w468],[w29,w362,w371,w449,w468],[w60,w276,w342,w418,w468],[w276,w313,w342,w405,w468],[w276,w342,w405,w418,w486],[w88,w348,w362,w371,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_57 : LevelN true n54_T 4 n54_d4_57 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 2048 5 [0x4c01f0769850f8,0x4a93b618c7784f,0x631e07717baad,0x2fe0c62d0ee88e,0x635ff30888b0b,0x30061930578156]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_58 : List (List Nat) := [[w10,w348,w371,w449,w468],[w103,w276,w362,w449,w468],[w116,w362,w418,w449,w468],[w66,w276,w320,w418,w468],[w79,w167,w276,w418,w468],[w79,w120,w362,w418,w468],[w79,w165,w276,w418,w468],[w79,w116,w362,w418,w468],[w320,w362,w380,w418,w468],[w116,w320,w362,w418,w468],[w79,w106,w362,w418,w468],[w78,w276,w348,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_58 : LevelN true n54_T 4 n54_d4_58 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0xc36f2be000]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4_59 : List (List Nat) := [[w97,w362,w418,w449,w468],[w276,w342,w407,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l4_59 : LevelN true n54_T 4 n54_d4_59 :=
  levelStep_fast (nl := 438) (nx := n54_x3) (hintWords 1024 6 [0x2f4]) n54_cfg n54_l3 n54_len3 rfl (by decide +kernel)
def n54_d4 : List (List Nat) := (((((n54_d4_0 ++ (n54_d4_1 ++ n54_d4_2)) ++ ((n54_d4_3 ++ n54_d4_4) ++ (n54_d4_5 ++ n54_d4_6))) ++ (((n54_d4_7 ++ n54_d4_8) ++ (n54_d4_9 ++ n54_d4_10)) ++ ((n54_d4_11 ++ n54_d4_12) ++ (n54_d4_13 ++ n54_d4_14)))) ++ (((n54_d4_15 ++ (n54_d4_16 ++ n54_d4_17)) ++ ((n54_d4_18 ++ n54_d4_19) ++ (n54_d4_20 ++ n54_d4_21))) ++ (((n54_d4_22 ++ n54_d4_23) ++ (n54_d4_24 ++ n54_d4_25)) ++ ((n54_d4_26 ++ n54_d4_27) ++ (n54_d4_28 ++ n54_d4_29))))) ++ ((((n54_d4_30 ++ (n54_d4_31 ++ n54_d4_32)) ++ ((n54_d4_33 ++ n54_d4_34) ++ (n54_d4_35 ++ n54_d4_36))) ++ (((n54_d4_37 ++ n54_d4_38) ++ (n54_d4_39 ++ n54_d4_40)) ++ ((n54_d4_41 ++ n54_d4_42) ++ (n54_d4_43 ++ n54_d4_44)))) ++ (((n54_d4_45 ++ (n54_d4_46 ++ n54_d4_47)) ++ ((n54_d4_48 ++ n54_d4_49) ++ (n54_d4_50 ++ n54_d4_51))) ++ (((n54_d4_52 ++ n54_d4_53) ++ (n54_d4_54 ++ n54_d4_55)) ++ ((n54_d4_56 ++ n54_d4_57) ++ (n54_d4_58 ++ n54_d4_59))))))
theorem n54_l4 : LevelN true n54_T 4 n54_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n54_l4_0 (LevelN_append n54_l4_1 n54_l4_2)) (LevelN_append (LevelN_append n54_l4_3 n54_l4_4) (LevelN_append n54_l4_5 n54_l4_6))) (LevelN_append (LevelN_append (LevelN_append n54_l4_7 n54_l4_8) (LevelN_append n54_l4_9 n54_l4_10)) (LevelN_append (LevelN_append n54_l4_11 n54_l4_12) (LevelN_append n54_l4_13 n54_l4_14)))) (LevelN_append (LevelN_append (LevelN_append n54_l4_15 (LevelN_append n54_l4_16 n54_l4_17)) (LevelN_append (LevelN_append n54_l4_18 n54_l4_19) (LevelN_append n54_l4_20 n54_l4_21))) (LevelN_append (LevelN_append (LevelN_append n54_l4_22 n54_l4_23) (LevelN_append n54_l4_24 n54_l4_25)) (LevelN_append (LevelN_append n54_l4_26 n54_l4_27) (LevelN_append n54_l4_28 n54_l4_29))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n54_l4_30 (LevelN_append n54_l4_31 n54_l4_32)) (LevelN_append (LevelN_append n54_l4_33 n54_l4_34) (LevelN_append n54_l4_35 n54_l4_36))) (LevelN_append (LevelN_append (LevelN_append n54_l4_37 n54_l4_38) (LevelN_append n54_l4_39 n54_l4_40)) (LevelN_append (LevelN_append n54_l4_41 n54_l4_42) (LevelN_append n54_l4_43 n54_l4_44)))) (LevelN_append (LevelN_append (LevelN_append n54_l4_45 (LevelN_append n54_l4_46 n54_l4_47)) (LevelN_append (LevelN_append n54_l4_48 n54_l4_49) (LevelN_append n54_l4_50 n54_l4_51))) (LevelN_append (LevelN_append (LevelN_append n54_l4_52 n54_l4_53) (LevelN_append n54_l4_54 n54_l4_55)) (LevelN_append (LevelN_append n54_l4_56 n54_l4_57) (LevelN_append n54_l4_58 n54_l4_59))))))
def n54_x4 := toC16 n54_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len4 : 710 = n54_d4.length := by decide +kernel
def n54_d5_0 : List (List Nat) := [[w209,w276,w362,w418,w449,w477],[w158,w276,w362,w404,w418,w449],[w70,w276,w306,w418,w449,w468],[w118,w193,w362,w418,w449,w468],[w128,w276,w306,w362,w449,w468],[w191,w276,w362,w418,w449,w468],[w121,w276,w362,w418,w449,w468],[w192,w276,w362,w418,w449,w468],[w193,w276,w362,w418,w449,w477],[w276,w362,w418,w449,w477],[w158,w276,w306,w362,w418,w449],[w158,w276,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_0 : LevelN true n54_T 5 n54_d5_0 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x2200007c0f01d,0x2b009011800,0x2804e098ac825,0x292b00a61001b,0x250540740e82a,0x1d04a0740e82a,0x2c04a09415825]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_1 : List (List Nat) := [[w158,w276,w362,w418,w449],[w193,w263,w362,w418,w449,w468],[w193,w276,w348,w418,w449,w468],[w193,w276,w362,w405,w449,w468],[w209,w222,w276,w362,w418,w468],[w70,w276,w329,w404,w418,w468],[w70,w276,w362,w418,w449,w490],[w70,w84,w276,w362,w418,w449],[w49,w276,w362,w418,w449,w468],[w70,w281,w362,w418,w449,w468],[w70,w249,w362,w418,w449,w468],[w222,w276,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_1 : LevelN true n54_T 5 n54_d5_1 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x2f05c0b81682d,0x340640c418025,0x2c06f0880f15b,0x390705740f95b,0x2bc0e801038,0x57c1c03b]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_2 : List (List Nat) := [[w222,w276,w362,w418,w468],[w68,w276,w362,w418,w449,w468],[w224,w276,w362,w418,w449,w468],[w70,w209,w276,w418,w449,w468],[w70,w276,w329,w418,w468],[w10,w70,w276,w418,w449,w468],[w70,w276,w362,w405,w449,w468],[w70,w276,w362,w418,w439,w468],[w209,w276,w362,w418,w449,w478],[w184,w276,w362,w404,w418,w449],[w56,w226,w362,w418,w449,w468],[w109,w202,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_2 : LevelN true n54_T 5 n54_d5_2 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x3c004004b003c,0x3c2c20f01e832,0x16485200019162,0x2ca0a020000,0x15f0020040095e,0x1640660f821001,0x16608610c21c2b,0x460865a4b4167,0x4784e5a61416a,0x3e0782496b,0xb6000]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_3 : List (List Nat) := [[w162,w202,w276,w418,w449,w468],[w168,w276,w362,w418,w449,w468],[w201,w276,w362,w418,w449,w468],[w202,w276,w362,w418,w449,w478],[w276,w362,w418,w449,w478],[w184,w226,w276,w362,w418,w449],[w184,w276,w362,w418,w449,w468],[w184,w276,w362,w418,w449],[w202,w234,w362,w418,w449,w468],[w202,w263,w362,w418,w449,w468],[w202,w276,w348,w418,w449,w468],[w202,w276,w362,w418,w439,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_3 : LevelN true n54_T 5 n54_d5_3 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x16d0700081c000,0x16c08b0d00c84c,0x442de12422045,0x2509211022025,0x2504a5c026849,0x1f09c07826825,0x43303214027971,0x3d87012a1b96f,0xa614812851]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_4 : List (List Nat) := [[w56,w276,w362,w418,w449,w490],[w56,w84,w276,w362,w418,w449],[w200,w276,w362,w418,w449,w468],[w55,w276,w362,w418,w449,w468],[w214,w276,w362,w418,w449,w468],[w56,w276,w329,w362,w418,w468],[w56,w276,w362,w405,w449,w468],[w56,w276,w362,w418,w439,w468],[w72,w276,w404,w418,w449,w468],[w206,w276,w362,w418,w449,w479],[w84,w276,w362,w403,w418,w449],[w79,w276,w362,w403,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_4 : LevelN true n54_T 5 n54_d5_4 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x1730aa15c0d056,0x878160ba974,0x5dc00175]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_5 : List (List Nat) := [[w42,w276,w362,w403,w449,w468],[w206,w276,w362,w429,w449,w468],[w72,w276,w403,w418,w449,w468],[w72,w276,w362,w418,w449,w468],[w72,w276,w418,w449,w468],[w57,w276,w362,w418,w449,w468],[w206,w234,w362,w418,w449,w468],[w209,w263,w362,w418,w449,w479],[w209,w276,w348,w418,w449,w479],[w209,w276,w362,w413,w449,w468],[w209,w276,w362,w418,w445,w468],[w234,w362,w418,w449,w468,w479]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_5 : LevelN true n54_T 5 n54_d5_5 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x1752ee06814000,0x1790b45e001059,0x5b05e1182305a,0x4400ba17c2f43e,0x192f60ac00020,0x3097c]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_6 : List (List Nat) := [[w276,w360,w362,w418,w449,w468],[w276,w360,w418,w449,w468],[w274,w276,w362,w418,w449,w468],[w274,w362,w418,w449,w468],[w5,w187,w276,w362,w418,w449],[w276,w351,w362,w418,w449,w468],[w266,w276,w362,w418,w449,w468],[w5,w234,w362,w418,w449,w468],[w84,w276,w362,w418,w449,w490],[w84,w276,w362,w404,w405,w449],[w84,w276,w362,w404,w418,w439],[w205,w276,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_6 : LevelN true n54_T 5 n54_d5_6 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x2c0c510416047,0x250c510c31863,0x6304a18c3182c,0x6403c07831025,0x6588407812864,0x250c809432064,0x28880021e065,0x402fe06433445,0x1810d00dc1b980,0x670d20b8c101f,0x8a19c35069]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_7 : List (List Nat) := [[w196,w276,w362,w418,w449,w468],[w84,w263,w276,w362,w418,w449],[w8,w84,w276,w362,w418,w449],[w84,w276,w329,w362,w418,w468],[w84,w276,w348,w362,w418,w449],[w10,w84,w276,w362,w418,w449],[w128,w276,w329,w362,w404,w468],[w209,w228,w362,w418,w449,w468],[w209,w234,w362,w418,w449,w481],[w141,w276,w329,w362,w404,w418],[w141,w276,w362,w404,w418,w468],[w141,w276,w362,w404,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_7 : LevelN true n54_T 5 n54_d5_7 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x1a05c59000029,0x1840021b22481f,0x1d0280680d166,0x6d0280761681d,0x1683080b43786e,0x18588c5e80c837,0x6e06e0dcc302d,0x1732e40b4c3835,0x2d0dc1b81682d,0x1c43006e]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_8 : List (List Nat) := [[w209,w234,w348,w418,w449,w468],[w209,w234,w362,w405,w449,w468],[w42,w276,w362,w404,w439,w468],[w35,w276,w362,w404,w418,w468],[w209,w263,w348,w418,w449,w468],[w79,w276,w362,w404,w405,w468],[w276,w362,w418,w427,w449,w468],[w209,w276,w362,w418,w449,w490],[w84,w209,w276,w362,w418,w449],[w276,w362,w418,w428,w449,w468],[w48,w276,w362,w418,w449,w468],[w79,w209,w276,w362,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_8 : LevelN true n54_T 5 n54_d5_8 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x42a89662217800,0x1a3125ac23872,0x6206839800]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_9 : List (List Nat) := [[w210,w276,w362,w418,w449,w468],[w208,w276,w362,w418,w449,w468],[w209,w276,w350,w418,w449,w468],[w209,w265,w362,w418,w449,w468],[w276,w362,w418,w430,w449,w468],[w16,w276,w362,w418,w449,w468],[w211,w276,w362,w418,w449,w468],[w207,w276,w362,w418,w449,w468],[w209,w276,w349,w418,w449,w468],[w209,w264,w362,w418,w449,w468],[w234,w276,w362,w418,w449,w477],[w158,w276,w329,w362,w418,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_9 : LevelN true n54_T 5 n54_d5_9 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x4300340001405b,0x4500321d00f064,0x2a0280480d000,0x1d822844]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_10 : List (List Nat) := [[w193,w276,w362,w418,w449,w481],[w141,w276,w306,w362,w418,w449],[w128,w234,w329,w362,w449,w468],[w128,w276,w362,w418,w449,w486],[w128,w141,w276,w362,w418,w449],[w128,w276,w314,w329,w449,w468],[w93,w276,w362,w418,w449,w468],[w215,w276,w362,w418,w449,w468],[w125,w276,w362,w418,w449,w468],[w276,w289,w362,w418,w449,w468],[w128,w234,w276,w362,w449,w468],[w128,w234,w362,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_10 : LevelN true n54_T 5 n54_d5_10 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x7b0e01e43c077,0x18c3161f03d861,0x6f3162003f87d,0x8131a63037871,0x2507820cc6984,0x2731e06842454,0x115e2b01b,0x7e0f81f000000,0x19131e1f00780e,0x1948b21f4c9085,0x8532c21442995,0x3e997]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_11 : List (List Nat) := [[w128,w276,w348,w418,w449,w468],[w10,w166,w276,w418,w449,w468],[w128,w276,w362,w418,w439,w468],[w234,w276,w362,w418,w449,w480],[w184,w234,w276,w362,w418,w449],[w202,w276,w362,w418,w449,w486],[w141,w202,w276,w362,w418,w449],[w109,w259,w329,w362,w418,w468],[w109,w276,w362,w418,w449,w486],[w109,w141,w276,w362,w418,w449],[w199,w276,w362,w418,w449,w468],[w108,w276,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_11 : LevelN true n54_T 5 n54_d5_11 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x868bc09ccb01a,0x128642243f197,0x140242280f014,0x8b08a1102281f,0x4433466400801,0x4508a11422844,0x20002302299a,0x23c4719b]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_12 : List (List Nat) := [[w248,w276,w362,w418,w449,w468],[w109,w234,w362,w418,w449,w468],[w8,w109,w362,w418,w449,w468],[w109,w276,w348,w418,w449,w468],[w109,w276,w362,w418,w439,w468],[w132,w276,w329,w362,w449,w468],[w113,w329,w362,w418,w449,w468],[w228,w276,w362,w418,w449,w481],[w141,w276,w325,w362,w418,w449],[w54,w228,w362,w418,w449,w468],[w228,w276,w390,w418,w449,w468],[w132,w276,w325,w362,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_12 : LevelN true n54_T 5 n54_d5_12 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x18c200448890,0x4c124678ce99c,0x9400224cd019f,0x1a312c688d0801,0x46911319c4b9a4,0x983481140046b,0x9a04c0004c9a2,0x9b8da69813826,0x688d49a8]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_13 : List (List Nat) := [[w132,w276,w362,w418,w449,w468],[w132,w276,w362,w449,w468],[w35,w276,w325,w418,w449,w468],[w228,w276,w362,w418,w457,w468],[w113,w325,w362,w418,w449,w468],[w113,w276,w362,w418,w449,w468],[w113,w362,w418,w449,w468],[w228,w259,w362,w418,w449,w468],[w8,w228,w362,w418,w449,w468],[w228,w276,w314,w362,w449,w468],[w228,w276,w329,w362,w418,w468],[w31,w228,w276,w362,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_13 : LevelN true n54_T 5 n54_d5_13 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x1ad8e46ac001aa,0x9d0002704e474,0x9e242371a6,0x475354690d49a7,0x140941902604c,0x9f06205020014,0x4710351c0d89b0,0x1b3646c0508a0,0x288d601a]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_14 : List (List Nat) := [[w141,w276,w362,w418,w449,w486],[w234,w263,w362,w418,w449,w481],[w8,w234,w362,w418,w449,w481],[w234,w276,w356,w418,w449,w468],[w234,w276,w362,w405,w449,w481],[w234,w276,w362,w418,w446,w468],[w234,w259,w362,w418,w449,w481],[w234,w276,w314,w362,w449,w481],[w234,w276,w329,w362,w418,w481],[w31,w234,w276,w362,w418,w481],[w234,w276,w356,w418,w449,w481],[w82,w276,w329,w362,w449,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_14 : LevelN true n54_T 5 n54_d5_14 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x4536620051880,0x6f05a6d0300a4,0xa614d1ec090a5,0x47a060050001b6,0xa711204809030,0xa602829853c79,0x1213e0485447d,0xa08a2074dc0a9,0x1b83722a8550aa,0x4800611e8558a2,0x2b45602d]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_15 : List (List Nat) := [[w234,w276,w362,w418,w446,w481],[w45,w234,w276,w362,w418,w481],[w234,w362,w418,w449,w468,w486],[w31,w276,w362,w418,w468,w481],[w276,w348,w362,w418,w449,w481],[w276,w356,w362,w418,w449,w468],[w276,w356,w418,w449,w468],[w263,w276,w362,w418,w449,w486],[w272,w276,w362,w418,w449,w468],[w272,w362,w418,w449,w468],[w234,w276,w362,w418,w449,w486],[w234,w362,w418,w449,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_15 : LevelN true n54_T 5 n54_d5_15 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x1ba15c13c53c79,0x790c62be411bb,0xb00326f83c9bd,0x2f1566fc0d820,0x120042c40d1c0,0x3000006a41c87,0x48405406e4081d,0xb29100c00e9c0,0x1c49120c012830,0x1640940e825,0x259166ec22044,0x5104a14428844,0xb4166094e30b3,0x7908923412c64,0x1c991c2d422044,0xaf92724a489ca,0xaf1602bc578af,0x791601e43c879,0x1602bc3c9ce]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_16 : List (List Nat) := [[w31,w276,w362,w418,w481],[w276,w356,w362,w418,w449,w481],[w276,w356,w418,w449,w481],[w82,w276,w362,w449,w486],[w272,w276,w362,w418,w449,w486],[w272,w362,w418,w449,w486],[w45,w276,w362,w418,w481],[w6,w179,w276,w362,w418,w449],[w276,w354,w362,w418,w449,w468],[w268,w276,w362,w418,w449,w468],[w6,w276,w329,w362,w418,w468],[w6,w31,w276,w362,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_16 : LevelN true n54_T 5 n54_d5_16 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x8916e224448b6,0xab03a074559cf,0xab03a740558b1,0x1d0601dc090b1,0x1d3a125044c8f,0xb20602ca4b830,0xb803a74e4c030,0x7904a09459030,0xb90f21e43c879,0x49b04b26812825,0xad15a2b0568ad,0x1c90882b0568ad,0x510a21102249c,0x253ae2cc288b3,0x49e1122cc28825,0xba3b22b853889,0x2504a2b85d0ae,0xba15c754129da,0x4a10b616c5dc6b,0xab1782aa5081a]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_17 : List (List Nat) := [[w141,w276,w329,w348,w418,w449],[w141,w276,w329,w362,w418,w439],[w8,w179,w234,w362,w418,w449],[w141,w234,w329,w362,w418,w449],[w31,w179,w234,w276,w362,w418],[w141,w259,w276,w329,w362,w418],[w141,w276,w314,w329,w418,w449],[w203,w276,w362,w418,w449,w468],[w195,w276,w362,w418,w449,w468],[w141,w234,w362,w418,w449,w468],[w31,w179,w276,w362,w418,w468],[w141,w259,w276,w362,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_17 : LevelN true n54_T 5 n54_d5_17 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x6f0021bc30045,0x140282f4ee099,0x1de3180b457ca3,0xa21562fc168bf,0x453be1bc22845,0x2d3bc2f82299a,0x2908a63416860,0xbf3c00800c98f,0x669502fc169e1,0x1e63ca790f18a2,69]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_18 : List (List Nat) := [[w141,w263,w276,w362,w418,w449],[w8,w141,w276,w362,w418,w449],[w141,w276,w314,w418,w449,w468],[w141,w276,w362,w405,w418,w449],[w10,w179,w276,w362,w418,w449],[w8,w179,w362,w418,w449,w468],[w8,w179,w362,w418,w449],[w108,w141,w276,w362,w418,w449],[w141,w203,w276,w362,w418,w449],[w125,w141,w276,w362,w418,w449],[w141,w276,w307,w362,w418,w449],[w141,w234,w276,w362,w418,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_18 : LevelN true n54_T 5 n54_d5_18 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x4ae0c12b437800,0x1e0034180f29e6,0xc29601c0169e9,0x1853d6180f49e1,0x110280440a180,0xbd17b2ccc04b2,0x1e21347aa5a4ab,0x6f0c0180379e3,0x6f0c0180609ef,0x600dc61cf89f0,0x450c05c8f99f2,0x17e7d45f9f4]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_19 : List (List Nat) := [[w141,w234,w362,w418,w449],[w31,w179,w276,w362,w418],[w141,w259,w276,w362,w418],[w141,w276,w314,w418,w449],[w162,w234,w362,w418,w449,w468],[w162,w259,w276,w329,w418,w468],[w162,w276,w329,w418,w468],[w234,w257,w362,w418,w449,w468],[w234,w362,w418,w449,w468,w482],[w7,w234,w362,w418,w449,w468],[w176,w234,w362,w418,w449,w468],[w234,w259,w314,w362,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_19 : LevelN true n54_T 5 n54_d5_19 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0xc405a7c0fb9f6,0xbf3f0114228c5,0xc618c7e4168c6,0x2d05a0b4630c6,0x4f09e3245f8bf,0xa20f032c510ca,0x1fa0f01e051078,0x450c0114f78cc,0x453f65c860845,0xc13f8114fa0c1,0xcd05a7c4640c7,0x2d3f20b4fa86f,0x6f0de1c0fe02d,0x3805a0b43802d,0x1fe9820080c9fd,0x11a2004680cf,0x4c308400425001,0x19908531d004c5,0x1b7084808211fe,0x4aa9920640c9df,0x20511408102064,0x20603206400019,0x4e033318694ab,0x613fa81e61000,0x104a08]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_20 : List (List Nat) := [[w234,w259,w329,w362,w418,w468],[w234,w259,w362,w405,w449,w468],[w234,w259,w362,w418,w439,w468],[w42,w276,w329,w362,w418,w468],[w35,w276,w329,w418,w439,w468],[w35,w276,w329,w418,w468],[w22,w276,w329,w362,w418,w468],[w234,w263,w314,w362,w449,w468],[w234,w263,w329,w362,w418,w468],[w31,w234,w263,w362,w418,w468],[w234,w263,w362,w405,w449,w468],[w234,w352,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_20 : LevelN true n54_T 5 n54_d5_20 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x97412905050,0xce9881f8ff020,0x6198c82d049f4,0x20c19c002644ac,0x10020044e20d,0xc00df35106042,0x1a3b86d66b20f,0x2124233484a0d5,0x4d59a60822e82f,0x3284017a12,0x4b308016c6b000,0x42a8500ca13]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_21 : List (List Nat) := [[w8,w234,w362,w409,w449,w468],[w234,w362,w409,w449,w468],[w234,w362,w418,w442,w449,w468],[w8,w234,w314,w362,w449,w468],[w8,w234,w329,w362,w418,w468],[w8,w31,w234,w362,w418,w468],[w8,w234,w362,w405,w449,w468],[w118,w234,w314,w362,w449,w468],[w234,w276,w309,w362,w449,w468],[w234,w276,w314,w362,w449,w485],[w150,w234,w276,w314,w362,w449],[w150,w234,w276,w362,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_21 : LevelN true n54_T 5 n54_d5_21 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x1b60000006b814,0x2189ba85909ca3,0x21a0c218430a19,0xd80332d00a011,0x2042686c330d9,0x21d4387a800214,0x4dd0fc85410066,0x360cc874f1040,0x21e1ae050f1a18,0x290c20000021f,0x2905427c15220,0x291b80a44fa21,0x21100088814a1e,0x4460a50e029]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_22 : List (List Nat) := [[w150,w234,w276,w362,w449],[w234,w276,w314,w329,w449,w468],[w234,w276,w314,w329,w468],[w234,w276,w314,w348,w449,w468],[w276,w362,w384,w418,w449,w468],[w191,w234,w362,w418,w449,w468],[w234,w362,w384,w418,w449,w468],[w93,w276,w329,w362,w418,w468],[w93,w234,w362,w418,w449,w468],[w202,w234,w329,w362,w418,w468],[w109,w234,w329,w362,w418,w468],[w128,w234,w276,w329,w362,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_22 : LevelN true n54_T 5 n54_d5_22 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x290528900a012,0x291b80a464225,0x226052820148dc,0xdc45089c6e029,0x19768a4008dc,0xd31c036870209,0xe00fc7d513861,0x103400470801,0x4a43706c115cf0,0xe10020825fca6,0x22c00238400a1f,0xe0424381168e0,0x2200c21f87021d,0x22e45088d11221,0x22941414257a2f,0x2308667cc128e2,0x4f907b3e01c231,0x200001ed154fa,0x1b1c838cfb9ca,0x22b46e3967e4fb,0x239470082308e6,0x501248f11da3a,0x50547d40c3f1fe,0x24007b2f825233,0x50700200448a2c,0x242124720c9d01,0x4580c200400a2d,0x90c728e5]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_23 : List (List Nat) := [[w234,w276,w329,w362,w418,w486],[w141,w234,w276,w329,w362,w418],[w234,w276,w329,w348,w418,w468],[w234,w276,w329,w362,w405,w468],[w31,w234,w276,w362,w405,w468],[w276,w362,w389,w418,w449,w468],[w60,w276,w362,w418,w449,w468],[w79,w276,w329,w362,w418,w468],[w238,w276,w362,w418,w449,w468],[w230,w276,w362,w418,w449,w468],[w234,w267,w362,w418,w449,w468],[w234,w276,w362,w407,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_23 : LevelN true n54_T 5 n54_d5_23 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x4908b420281234,0x790881102250a,0x2374652f685a2e,0x454849022d86f,0x50c45e90c22845,0x100329e41c55,0xe9003171100e8,0x6144091c008e9,0x1d31092001002,0x50c0603a80002f,0x4402406e87800,0x1a0341642d0c2,0x140cc7ace0d10,0x141d74440d827,0xa240962f02f,0x30800]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_24 : List (List Nat) := [[w228,w234,w362,w405,w449,w468],[w54,w234,w362,w405,w449,w468],[w66,w234,w276,w362,w449,w468],[w234,w276,w362,w405,w464,w468],[w79,w234,w276,w362,w405,w468],[w276,w362,w394,w418,w449,w468],[w18,w276,w362,w418,w449,w468],[w22,w234,w362,w418,w449,w468],[w42,w234,w276,w362,w449,w468],[w239,w276,w362,w418,w449,w468],[w229,w276,w362,w418,w449,w468],[w234,w276,w362,w406,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_24 : LevelN true n54_T 5 n54_d5_24 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x5141da002898ec,0x49e3bc088ee,0xef10892013861,0x844a021127884,0x440a614448090,0x1e8a2e06478812,0x1403279c00000,0x141e42428c01a,0]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_25 : List (List Nat) := [[w234,w264,w362,w418,w449,w468],[w128,w276,w306,w329,w362,w468],[w70,w276,w306,w329,w418,w468],[w121,w276,w329,w362,w418,w468],[w192,w234,w362,w418,w449,w468],[w193,w234,w362,w418,w449,w477],[w234,w362,w418,w449,w468,w477],[w234,w362,w418,w449,w477],[w3,w234,w362,w418,w449,w468],[w158,w276,w306,w329,w362,w418],[w158,w276,w329,w362,w418,w468],[w158,w276,w329,w362,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_25 : LevelN true n54_T 5 n54_d5_25 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x11e746633019,0x10ae950b306c,0x2570869592a966,0x25812415c2b801,0x51f0c30f87a85b,0x1d0f146c0e878,0x20a429680e878,0x17b0569705901d,0x1d03a1852e814,0x140240741502a,0x1d03a0740ed21,0x2604be0ac0ea5e,0x1d2fe9893082b,0x25606a0b13185b,0x2e4c83d8b202d,0x2e05c99422844,0x2e0ec0b416d2c,0x1702d]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_26 : List (List Nat) := [[w193,w228,w362,w418,w449,w468],[w193,w234,w362,w418,w449,w481],[w141,w276,w306,w329,w362,w418],[w141,w276,w306,w362,w418,w468],[w141,w276,w306,w362,w418],[w193,w234,w348,w418,w449,w468],[w193,w234,w362,w405,w449,w468],[w215,w276,w329,w362,w418,w468],[w125,w276,w329,w362,w418,w468],[w234,w362,w418,w449,w468,w473],[w1,w276,w329,w362,w418,w468],[w234,w289,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_26 : LevelN true n54_T 5 n54_d5_26 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x1d0f00812d020,0x790f00743c42d,0x794a80b438168,0x6e4cf4a52d87e,0x790f29a416a68,0x23205a9a81a8cd,0x2d05b4c437258,0x2d0e295037257,0x52e4d90bc5906e,0xeca549721517b,0xe510e3dc2b52d,0x1a0363e13726d,0xf90414dd3826f,0x1aa7000410011,0x201ea9cc5c81b,0x2764eb4e830813,0xfb]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_27 : List (List Nat) := [[w128,w234,w329,w362,w468],[w128,w276,w325,w362,w418,w468],[w128,w276,w329,w362,w418,w486],[w128,w141,w276,w329,w362,w418],[w128,w141,w276,w362,w418,w468],[w128,w141,w276,w362,w418],[w128,w276,w314,w329,w468],[w128,w276,w329,w348,w418,w468],[w10,w166,w234,w418,w449,w468],[w109,w202,w329,w362,w418,w468],[w162,w202,w276,w329,w418,w468],[w168,w234,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_27 : LevelN true n54_T 5 n54_d5_27 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0xfc0f61f800801,0x26f0f81f03087c,0x27910b4f93bd3c,0x27c10a1f53da7a,0x2815009fd3f27d,0xfd0fc9f043085,0x27d1002d03fa82,0x27e0de181418fd,0x2711fca112a081,0x28650a9fc3f273,0x2374e60b6a68fd,0x710e21c47fa6d,0x2d1fa20437254,0x2d48753c7ea88,0x2d1fa0b416a80,0x26e4563f47ea8a,0x2700f41f80d0e1,0x28c5161f83f53b,0x28a50aa1141a82,0x2865023944101b,0x287aab5507ad53,0x29152066400801,0x29352466400801,0x200a7f41c294,0xcf47aa5aad838]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_28 : List (List Nat) := [[w201,w276,w329,w362,w418,w468],[w202,w276,w329,w362,w418,w478],[w234,w362,w418,w449,w468,w480],[w234,w362,w418,w449,w480],[w4,w276,w329,w362,w418,w468],[w184,w226,w234,w362,w418,w449],[w184,w234,w362,w418,w449,w468],[w184,w234,w362,w418,w449],[w202,w263,w329,w362,w418,w468],[w202,w276,w325,w362,w418,w468],[w202,w276,w329,w362,w418,w486],[w141,w202,w276,w329,w362,w418]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_28 : LevelN true n54_T 5 n54_d5_28 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x45aba1f90184c,0x4508811549290,0x8a040a643255e,0x29b0288144529a,0x1eac758881089,0x121135584481e,0x504114a7aaf014,0x8a1155994f889,0x8a5422284488a,0x10308933044aa2,0x4eab2410452a3,0x1209ca900a4c6,0x1f03e13ab5814,0x4e09e8fc272a6,0x4aac28082884f,0x4507a35400aa7,0x4408a110229b7,0x8b08aa44229df]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_29 : List (List Nat) := [[w141,w202,w276,w362,w418,w468],[w141,w202,w276,w362,w418],[w202,w276,w314,w329,w418,w468],[w202,w276,w329,w348,w418,w468],[w199,w234,w362,w418,w449,w468],[w108,w276,w329,w362,w418,w468],[w234,w362,w418,w449,w468,w475],[w0,w276,w329,w362,w418,w468],[w234,w248,w362,w418,w449,w468],[w8,w109,w329,w362,w418,w468],[w109,w276,w325,w362,w418,w468],[w109,w276,w329,w362,w418,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_29 : LevelN true n54_T 5 n54_d5_29 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x4554e11551a98,0x2aa088aa460aa8,0x4552233082845,0x4552a8c860a94,0x24008a30422845,0x4c30fc30555845,0x1ad9592ae07e,0x4cb556ab01ea2c,0x2a80035aab0200,0xe70041ec018e7,0x1070ac90483573,0x112115d02281b,0x7e0363d828819,0x10903204558575,0x1564ac4260ef,0x451240046aab3,0x8a11022044]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_30 : List (List Nat) := [[w109,w141,w276,w329,w362,w418],[w109,w141,w276,w362,w418,w468],[w109,w141,w276,w362,w418],[w109,w276,w314,w329,w418,w468],[w109,w276,w329,w348,w418,w468],[w6,w228,w362,w418,w449,w468],[w228,w234,w390,w418,w449,w468],[w132,w276,w325,w329,w362,w468],[w132,w276,w329,w362,w418,w468],[w132,w276,w329,w362,w468],[w35,w276,w325,w329,w418,w468],[w228,w234,w362,w418,w457,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_30 : LevelN true n54_T 5 n54_d5_30 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x4508aa4422845,0x2b055c1140088c,0x45214ad159845,0x4521611548ab0,0x2ad46e11422845,0x10a2142315a845,0x4548411422845,0x22b0ae430852b6,0x2b71248b40087e,0x2b400235481ab6,0xf50b62682d800,0x2bb1376015cd7e,0x157eaf95eabc,0x2c2b0eb007ba0c,0x9c58b6296189c,0x2c713825ac609c,0x2c800227126abe,0x2b93b8af55c2c9,0x9e426c7581]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_31 : List (List Nat) := [[w113,w325,w329,w362,w418,w468],[w113,w276,w329,w362,w418,w468],[w113,w329,w362,w418,w468],[w141,w276,w325,w329,w362,w418],[w228,w234,w362,w418,w449,w481],[w228,w362,w418,w449,w468,w481],[w228,w234,w314,w362,w449,w468],[w228,w234,w329,w362,w418,w468],[w31,w228,w234,w362,w418,w468],[w6,w234,w362,w418,w449,w481],[w141,w276,w329,w362,w418,w486],[w141,w276,w362,w418,w468,w486]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_31 : LevelN true n54_T 5 n54_d5_31 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x2ca578ae964801,0xd51aa3546a801,0x4c12f6495facb,0x24e098b39652cd,0x995941140084c,0x898f76355f1dc,0x59621a076cad93,0x4d2040b4808ad1,0x78b2836ac4020,0x5855aab5169d48,0x5420f1356c3020,0x2c10401856b2d4,0x9a0006d83c210,0xa408ab5c400b4,0x105ab6037860,0x2db0c02956d2d9,0x99]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_32 : List (List Nat) := [[w141,w276,w362,w418,w486],[w234,w314,w362,w449,w468,w481],[w234,w329,w362,w418,w468,w481],[w31,w234,w362,w418,w468,w481],[w234,w348,w362,w418,w449,w481],[w10,w234,w362,w418,w449,w481],[w234,w356,w362,w418,w449,w468],[w234,w356,w418,w449,w468,w481],[w234,w356,w418,w449,w468],[w82,w276,w329,w362,w468,w486],[w234,w362,w405,w449,w468,w481],[w234,w362,w405,w449,w481]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_32 : LevelN true n54_T 5 n54_d5_32 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x7914628c5190e,0x5a214a11022879,0x2e15c0b7ed22dd,0xa514ab8ed42b0,0x2e514a294302e4,0x125d09cd73ae6,0xa9006ba974da9,0x205da075762eb,0x5b5b460746d2ee,0x2f203abc575af0,0xa9002442dc820,0x205eab797a061,0x1d15200858af6,0x2f15d829974dbd,0x2fa14cbe57c020,0x1d03a0740e820,0x61b6a2a401dab,0x2f55e42c97681d,0x2fb041686d601d,0x2fe5fa2c97e0b2,0x2d10600c00edc5,0x300b5b686cf0b2,0x1d4bcc0ae38b2,0xb9164c11818b2,0xad60eba2e6305,0xec60968056b08,0xed61225453089,0x2e9b403b809012,0x5cd5f6bdadcb0a,0x30c11222444b0b,0x61ec3986895]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_33 : List (List Nat) := [[w234,w362,w415,w449,w468,w481],[w234,w362,w418,w439,w449,w481],[w8,w276,w329,w362,w418,w486],[w234,w362,w418,w446,w449,w468],[w234,w362,w418,w446,w468,w481],[w234,w362,w418,w446,w468],[w45,w234,w362,w418,w468,w481],[w234,w314,w362,w449,w481],[w234,w329,w362,w418,w481],[w31,w234,w362,w418,w481],[w234,w356,w362,w418,w449,w481],[w234,w356,w418,w449,w481]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_33 : LevelN true n54_T 5 n54_d5_33 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0xa6b9cbf00a5aa,0xa6622c400a0a6,0x80bb218444b12,0x19b4a11000dda,0x891142248100f,0x30eb96bf6cfda6,0x5db17440988102,0x1025a429c53ddc,0x1025dd69ecfd9d,0x3096304098bdb5,0x2e220422551102,0x311174c3d832fe,0x1d024074090ba,0x54903a0740e812,0x8903a29ad4878,0x5e015244d8c889,0x1d6373d00e8a9,0x31e63a0758e01d,0x1d03a075905e5,0x781542aaa181d,0x27a22807444da3,0x325648c8d915e7,0x1d03ac6c8801d,0x892217b40eb26,0x11511207444889,0xab03a07594089,0x1d03ab783c0ab,0x1d162ca80eb29,0x319b560740e81d,0xb2638226f38a6,0x1dbe207594b26,0x5adb5967818030,0x1d65d7cc5932c,0xb2660cbc5901d,0x199331]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_34 : List (List Nat) := [[w1,w276,w329,w362,w418,w486],[w82,w276,w329,w362,w486],[w234,w362,w415,w449,w481],[w234,w362,w418,w446,w449,w481],[w234,w362,w418,w446,w481],[w0,w276,w329,w362,w418,w486],[w45,w234,w362,w418,w481],[w234,w354,w362,w418,w449,w468],[w6,w234,w362,w409,w449,w468],[w234,w362,w418,w443,w449,w468],[w6,w179,w234,w362,w418,w449],[w6,w179,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_34 : LevelN true n54_T 5 n54_d5_34 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0xb41016fafc844,0x790f21e5398b9,0xb90f21e456879,0x5fd66ccd6fd0ad,0x2d15a2b2ffdfe,0xad15a2b59d2e8,0x1202580b008ad,0x33d632052d5014,0x89c00cc1955ed,0x33f67c2980a089,0x89204d00535a5,0xa714f82303889,0x10263b69ed359d,0x102bf6cc5a1de7,0xba1124099f344,0x79168202ec851,0x8968c2255860b,0x34868e408448ba,0x31e5c413c570ae,0x338694d25990ba,0x5b0b62e99fb39,0x34d69801509e11,0x6151b0d38db000,0x4a3b2a3606c00e,0x9a6a045ecb0bb]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_35 : List (List Nat) := [[w6,w179,w362,w418,w449],[w6,w234,w314,w362,w449,w468],[w6,w234,w329,w362,w418,w468],[w6,w31,w234,w362,w418,w468],[w6,w234,w362,w405,w449,w468],[w203,w276,w329,w362,w418,w468],[w195,w234,w362,w418,w449,w468],[w141,w234,w329,w362,w418,w468],[w31,w179,w234,w362,w418,w468],[w141,w263,w276,w329,w362,w418],[w8,w141,w276,w329,w362,w418],[w141,w276,w314,w329,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_35 : LevelN true n54_T 5 n54_d5_35 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x34ec2298f0c351,0x9a177856b48bd,0x9a6aad504d353,0x34c04084c10356,0x3586aed4c0981d,0x5b03b375a6820,0x35503a861ac354,0xf61b0d4053000,0x615211422887,0x7e4de08030878,0x35a6b38696ea7f,0xa90040b5ad8c6,0x1196d71aaade,0x2a7c4a1bf1235d,0x3600deac151845,0x27017c06c22ab3,0x2856c4d85ac87e,0x5ad8f0cae3]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_36 : List (List Nat) := [[w141,w276,w329,w348,w418,w468],[w141,w276,w329,w348,w418],[w141,w276,w329,w362,w405,w418],[w10,w179,w234,w362,w418,w449],[w108,w141,w276,w329,w362,w418],[w141,w203,w276,w329,w362,w418],[w125,w141,w276,w329,w362,w418],[w141,w276,w307,w329,w362,w418],[w141,w234,w329,w362,w418],[w31,w179,w234,w362,w418],[w141,w276,w314,w329,w418],[w193,w276,w314,w329,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_36 : LevelN true n54_T 5 n54_d5_36 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x2da0c01140d06f,0x6f100b6837e16,0x2b4550068378e8,0x45c56115b2045,0x606cc1831135a,0x36150c99c37e16,0x3696d0d6c6162d,0x2636c61bdb0a68,0x35d50f8c077539,0x4508aaa83006f,0x4556adac37ab0,0x26a6d81bc30368,0x36e0de9cc3736d,0xaf5badc1b7a88,0x37105adb0628c4,0x4508b50463372,0x27e05a0b4630bf,0x37305a3194002d,0x4f09e13c630c6,0x1d5bc46827878,0xa20f01e0658a2,0x1010c01e03c0a2,0x805c62f85f060,0x2ab08a11416b6d,0x2d6e60b517ab6,0x600e00b41682d,0x28405a0b43786f,0x63a2380054502d,0x6ec0807063b]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_37 : List (List Nat) := [[w118,w276,w314,w329,w418,w468],[w234,w309,w314,w362,w449,w468],[w234,w309,w362,w449,w468],[w234,w314,w362,w449,w468,w485],[w234,w314,w362,w449,w485],[w9,w234,w314,w362,w449,w468],[w150,w234,w314,w362,w449,w468],[w150,w234,w314,w362,w449],[w150,w234,w362,w449,w468],[w150,w234,w362,w449],[w234,w314,w329,w468],[w234,w314,w348,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_37 : LevelN true n54_T 5 n54_d5_37 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x21f1c03800d001,0xda23a16c01b77,0x37b6f4de454e3e,0xc8600321000,0x37f1d8dfb13ae9,0x37ac8c18430861,0x3819cc3b0548a9,0x379c90080760ec,0x11370ae1054b83,0x1201b4e1810019,0x1202275449002a,0x11318f93f2764d,0xa97062a5c5b8a,0x113226e3273913,0xec71ce34898c7,0x19720e3c89922,0x39171ee0dbd020,0x3831b8e4c6e392,0xdc1b82a464113,0xc8aa4370148dc,0x63d72ae531e0dc,0xdc1b8e5a740dc,0x611522a40a012,0x2ea5a63b1bd061,0x3979d237314357,0xdc1b83706e0dc,0x39bcc0e65cc0dc,0x141b8049ce0dc,0xa91522a4548a9,0xdcccce7dcf663,0x3a1ae43706e0dc,0x4ee1b8372beba2,0xdc1b83706e3a3,0x20002080100dc,0x3a674ae90008e1,0x358636bad6a66c,0x7e0fc1fb1ce1f,0x3816f61f8308da,0x396722e41c6384,0x5e1b63669d1b97,0x66e74edcdace1e,0x19c52bb29b66f,0x6708ece49c2819,0x10020]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_38 : List (List Nat) := [[w234,w314,w362,w439,w449,w468],[w8,w276,w314,w329,w418,w468],[w191,w234,w329,w362,w418,w468],[w234,w329,w362,w384,w418,w468],[w93,w234,w329,w362,w418,w468],[w234,w329,w348,w418,w468],[w31,w234,w362,w405,w468],[w234,w362,w389,w418,w449,w468],[w276,w362,w405,w418,w434,w468],[w276,w362,w418,w434,w468],[w60,w276,w329,w362,w418,w468],[w60,w276,w362,w405,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_38 : LevelN true n54_T 5 n54_d5_38 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x476730185d63ab,0x7ece99ce6c020,0x23d73487400e75,0x38764ec5d8503,0x3b2748dc41ee37,0x2063e9def2d3d,0x3220021edd2861,0x3b3a0e18410370,0x926409e1dae7a,0x67ecfb9f1d3372,0x2f11d03a29ae7f,0x28124e18430e21,0x381252ee9ad2f3,0x3bb04008094929,0xec1da4a895129,0x611da185de061,0xec6b8bd801002,0x3677cef4760ec,0x1d1d4075360a9,0xcf8e9c5962e,0x3b7024185df8a9,0x6870c6ea07c3c0,0x247d103e03c859,0x3c30f21e5dc079,0xf81f01e47c68a,0xf81f018de28f8,0x790f2bfc7c3c6,0x790f21e743879,0x2f70b430822510,0x596faee47c369,0x3a9]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_39 : List (List Nat) := [[w60,w276,w362,w418,w468],[w10,w234,w348,w418,w449,w468],[w234,w309,w348,w362,w449,w468],[w54,w276,w329,w362,w418,w468],[w234,w348,w362,w405,w449,w468],[w234,w238,w362,w418,w449,w468],[w230,w234,w362,w418,w449,w468],[w10,w234,w362,w407,w449,w468],[w234,w362,w407,w449,w468],[w234,w362,w418,w441,w449,w468],[w10,w234,w362,w405,w449,w468],[w234,w362,w405,w415,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_39 : LevelN true n54_T 5 n54_d5_39 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x5910cbdc2cbc7,0x5910c2184368e,0x3c17940002cbc9,0x3cb15390f43009,0x692034ee854928,0xecd1fa31d50a1,0x2f8250eede58a9,0x5121ea050000a9,0x55402808349861,0x12d2582a5e52f9,0x6305f400000555,0x3ca1d83b0760ec,0x610c2185e70ec,0x3d003205008bcf,0x224b05492e,0xa6028f49e8e2c,25]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_40 : List (List Nat) := [[w234,w309,w362,w405,w449,w468],[w66,w234,w362,w405,w449,w468],[w66,w234,w362,w449,w468],[w206,w276,w329,w348,w418,w468],[w234,w362,w405,w464,w468],[w79,w234,w362,w405,w449,w468],[w79,w234,w362,w405,w468],[w234,w362,w405,w439,w449,w468],[w8,w276,w329,w348,w418,w468],[w234,w362,w418,w449,w456,w468],[w18,w234,w362,w418,w449,w468],[w35,w234,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_40 : LevelN true n54_T 5 n54_d5_40 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0xc8d323b747811,0x3b97aaf534037e,0x3d77acef5bf0ed,0x3d81d8df802804,0xa90c2185ec861,0x367614a34968ec,0x3be7b44b49692d,0x12900210096bcb,0x3d11de24c996a1,0x30b2544a8420d8,0x6a37acf71ea62a,0xed1daf7c76bde,0x3706e0dc76933,0xed7c0ee49512a,0x30c120f481b837,0x133266f5deab65,0x11ec18433819,0x10200006444e23,0x35e26804a8b812,0x20f08c0080cbac,0x12c]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_41 : List (List Nat) := [[w42,w234,w362,w439,w449,w468],[w42,w234,w362,w449,w468],[w8,w263,w329,w362,w418,w468],[w234,w239,w362,w418,w449,w468],[w229,w234,w362,w418,w449,w468],[w8,w276,w329,w352,w418,w468],[w234,w362,w406,w449,w468],[w234,w349,w362,w418,w449,w468],[w173,w362,w418,w468],[w8,w31,w263,w362,w418,w468],[w31,w171,w276,w362,w418,w468],[w31,w276,w362,w409,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_41 : LevelN true n54_T 5 n54_d5_41 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x3ac00000035819,0x6b0ce03c073e1,0x126a835afb12,0x32c4c206a8,0x109a33aa410014,0x6a81e75dc0a136,0x12a000000008f6,0x3e475d8998a578,0xf01c4cc76cdb,0xed7c405008933,0x2032ebb566ab,0x20044dd0bbaf,0x3b0760ec19002,0x3ea7d2fa1f383b,0x320640c819032,0x3b0760c819032,0x2100040081d83b,0x1a4300080dbeb,0x3ec]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_42 : List (List Nat) := [[w276,w362,w405,w418,w419,w468],[w276,w362,w418,w419,w468],[w31,w54,w276,w362,w418,w468],[w31,w66,w276,w405,w418,w468],[w31,w66,w276,w418,w468],[w10,w170,w348,w418,w449,w468],[w31,w265,w276,w362,w418,w468],[w259,w276,w362,w418,w449,w478],[w184,w259,w276,w362,w418,w449],[w159,w276,w362,w418,w449,w468],[w220,w276,w362,w418,w449,w468],[w160,w276,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_42 : LevelN true n54_T 5 n54_d5_42 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x12b2564ac7c3bc,0x12b0b21642c859,0x5a0b4ef40d12b,0x2480b44ec2d05a,0x2784f1df13c,0x1fd7da0940013e,0x1ff106004004c3,0x4005000013f]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_43 : List (List Nat) := [[w276,w282,w362,w418,w449,w468],[w162,w263,w362,w418,w449,w468],[w162,w276,w362,w418,w439,w468],[w257,w276,w362,w418,w449,w482],[w176,w257,w276,w362,w418,w449],[w22,w257,w362,w418,w449,w468],[w163,w276,w362,w418,w449,w468],[w259,w263,w362,w418,w449,w482],[w259,w276,w358,w418,w449,w468],[w276,w358,w362,w418,w449,w468],[w276,w358,w418,w449,w468],[w7,w176,w276,w362,w418,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_43 : LevelN true n54_T 5 n54_d5_43 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x1414041d100800,0x2000001f7002,0x109214800203,0x5209250e65844,0x5204a149026b5,0x143092094a1eb6,0x7dc50c12bf1]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_44 : List (List Nat) := [[w276,w353,w362,w418,w449,w468],[w176,w259,w263,w362,w418,w449],[w204,w276,w362,w418,w449,w468],[w35,w259,w276,w362,w418,w468],[w22,w259,w362,w418,w439,w468],[w259,w263,w362,w418,w439,w468],[w276,w362,w376,w418,w449,w468],[w115,w276,w362,w418,w449,w468],[w118,w259,w362,w418,w449,w468],[w259,w276,w362,w418,w449,w485],[w150,w259,w276,w362,w418,w449],[w276,w362,w396,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_44 : LevelN true n54_T 5 n54_d5_44 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x459980083a074,0x20700006c00002,0x4999c8209f4cd,0x134429000]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_45 : List (List Nat) := [[w50,w276,w362,w418,w449,w468],[w79,w259,w276,w362,w418,w468],[w260,w276,w362,w418,w449,w468],[w258,w276,w362,w418,w449,w468],[w259,w267,w362,w418,w449,w468],[w259,w265,w362,w418,w449,w468],[w263,w352,w362,w418,w449,w468],[w263,w362,w409,w418,w449,w468],[w263,w362,w418,w442,w449,w468],[w8,w171,w362,w418,w449,w468],[w79,w276,w362,w418,w439,w468],[w72,w276,w418,w439,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_45 : LevelN true n54_T 5 n54_d5_45 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x4000019028800,0x7e7ae0006a8,0x4cc006b8]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_46 : List (List Nat) := [[w261,w276,w362,w418,w449,w468],[w28,w276,w362,w418,w449,w468],[w276,w285,w362,w418,w449,w468],[w42,w276,w362,w405,w449,w468],[w54,w263,w362,w418,w449,w468],[w132,w276,w362,w439,w449,w468],[w113,w362,w418,w439,w449,w468],[w262,w276,w362,w418,w449,w468],[w221,w276,w362,w418,w449,w468],[w6,w171,w362,w418,w449,w468],[w35,w276,w348,w418,w449,w468],[w22,w263,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_46 : LevelN true n54_T 5 n54_d5_46 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x27418eb06a02a,0x1a9f5d01b,0x20e05016c00002,0x35c000]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_47 : List (List Nat) := [[w247,w276,w362,w418,w449,w468],[w213,w276,w362,w418,w449,w468],[w276,w362,w378,w418,w449,w468],[w117,w276,w362,w418,w449,w468],[w263,w276,w362,w418,w449,w485],[w150,w263,w276,w362,w418,w449],[w79,w263,w276,w362,w418,w468],[w276,w310,w362,w418,w449,w468],[w65,w276,w362,w418,w449,w468],[w53,w276,w362,w418,w449,w468],[w276,w314,w352,w418,w449,w468],[w8,w77,w276,w362,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_47 : LevelN true n54_T 5 n54_d5_47 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x20e800077890,0x2a0639c417a51,0xcbc84400000,0x29294165d73f5,0x3f60b4f902ccd9,0xfcc18214]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_48 : List (List Nat) := [[w276,w362,w409,w418,w466,w468],[w77,w276,w362,w418,w449,w468],[w77,w276,w362,w409,w418,w468],[w77,w276,w362,w418,w468],[w64,w276,w362,w418,w449,w468],[w228,w362,w409,w418,w449,w468],[w276,w314,w349,w418,w449,w468],[w40,w276,w362,w418,w449,w468],[w33,w276,w362,w418,w449,w468],[w276,w317,w362,w418,w449,w468],[w8,w118,w362,w418,w449,w468],[w8,w150,w276,w362,w418,w449]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_48 : LevelN true n54_T 5 n54_d5_48 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x120fdd0c884,0x90434241fc084,0x6c1120fe9f33f9,0x120fcc480d2,0x3ec42c09c0dbe6,0x3f8135ae00014b,0x1b1b080cbaf,0x67305286d29802,0x39a438ff1fb026]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_49 : List (List Nat) := [[w8,w79,w276,w362,w418,w468],[w276,w314,w362,w418,w449,w477],[w158,w276,w314,w362,w418,w449],[w193,w276,w362,w418,w449,w485],[w150,w193,w276,w362,w418,w449],[w118,w276,w362,w418,w449,w485],[w118,w150,w276,w362,w418,w449],[w197,w276,w362,w418,w449,w468],[w276,w323,w362,w418,w449,w468],[w118,w276,w348,w418,w449,w468],[w118,w276,w362,w405,w449,w468],[w120,w314,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_49 : LevelN true n54_T 5 n54_d5_49 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x29054074ac02a,0x2d6ea0a41563a,0x296ec37015029,0x5b0b2021bba1e,0xde1ff3fd]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_50 : List (List Nat) := [[w276,w309,w362,w418,w449,w485],[w150,w276,w309,w362,w418,w449],[w276,w309,w362,w418,w462,w468],[w120,w276,w362,w418,w449,w468],[w120,w309,w362,w418,w449,w468],[w120,w362,w418,w449,w468],[w66,w276,w309,w418,w449,w468],[w271,w314,w362,w418,w449,w468],[w150,w276,w362,w418,w449,w485],[w276,w314,w348,w418,w449,w485],[w271,w314,w362,w418,w449,w485],[w46,w276,w314,w362,w418,w485]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_50 : LevelN true n54_T 5 n54_d5_50 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x6c329ede5fe82a,0x3fe0520031fbff,0x6c40ec5408f37a,0x966ff00600640,0x643000df03b059,0x5b700ffa01401,0x37d0000981314b,0x2f04047dbf027,0x3832a236f26403,0xdd19192414c03,0x1201b6e143b6c9,0x7671c48729c03,0xfe]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_51 : List (List Nat) := [[w271,w276,w362,w418,w449,w468],[w271,w362,w418,w449,w468],[w271,w276,w362,w418,w449,w485],[w271,w362,w418,w449,w485],[w46,w276,w362,w418,w485],[w9,w150,w276,w362,w418,w449],[w269,w276,w362,w418,w449,w468],[w150,w276,w314,w348,w418,w449],[w194,w276,w362,w418,w449,w468],[w117,w150,w276,w362,w418,w449],[w150,w194,w276,w362,w418,w449],[w276,w314,w362,w405,w464,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_51 : LevelN true n54_T 5 n54_d5_51 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x252380801502a,0x2f04a0bc1782a,0x1532400a8a9025,0x15205e0bc1502a,0x2504a5481782f,0x15408e53c7f0fe,0xfe2a809412954,0x3ff2a83f87f0fe,0x29190e4b2ab8f,0xf8740895cea24,0x404]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_52 : List (List Nat) := [[w79,w276,w314,w362,w405,w468],[w66,w276,w314,w405,w449,w468],[w54,w276,w314,w362,w449,w468],[w276,w314,w348,w405,w449,w468],[w72,w276,w405,w418,w449,w468],[w228,w276,w362,w418,w464,w468],[w54,w276,w362,w418,w464,w468],[w276,w309,w362,w418,w464,w468],[w66,w276,w362,w418,w464,w468],[w276,w342,w362,w405,w418,w468],[w276,w342,w405,w418,w468],[w10,w348,w400,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_52 : LevelN true n54_T 5 n54_d5_52 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x19754ea42cba9,0xf82ee169ed81a,0x4061de554486cb,0x40810901d27884,0x37c2601644b3d4,0x3de812f587c059,0x4091f0df02c8f8,0x40a80c18e020f8,0x3df0c694368c07,0x40c78adf031863,0x6d581c18e068f8,0x630c618c31ed6,0x41000018f6b063]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_53 : List (List Nat) := [[w240,w276,w362,w418,w449,w468],[w276,w320,w362,w418,w449,w468],[w276,w320,w362,w405,w418,w468],[w5,w106,w348,w418,w449,w468],[w79,w228,w276,w362,w418,w468],[w54,w79,w276,w362,w418,w468],[w79,w276,w309,w362,w418,w468],[w66,w79,w276,w362,w418,w468],[w10,w106,w348,w418,w449,w468],[w50,w79,w276,w362,w418,w468],[w79,w240,w276,w362,w418,w468],[w60,w79,w276,w362,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_53 : LevelN true n54_T 5 n54_d5_53 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x4120002436b81a,0x597c14402c802,0x8401304c2c8f8,0x37d1f055e0a059,0x59262f560a890,0x59012f5e098f8,0x3c70b24cce0c16]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_54 : List (List Nat) := [[w79,w276,w320,w362,w418,w468],[w276,w320,w362,w418,w468],[w79,w276,w348,w362,w418,w468],[w10,w79,w276,w362,w418,w468],[w267,w276,w348,w418,w449,w468],[w276,w348,w407,w418,w449,w468],[w265,w276,w362,w405,w449,w468],[w120,w348,w362,w418,w449,w468],[w66,w276,w348,w418,w449,w468],[w120,w362,w405,w418,w449,w468],[w250,w276,w362,w418,w449,w468],[w60,w66,w276,w362,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_54 : LevelN true n54_T 5 n54_d5_54 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x41983105c483c7,0x3c90b2f1c9b937,0x836f2a0d090,0x27792001e9809,0x2782b02347bcb,0x37d8263e37101b,0x3d8]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_55 : List (List Nat) := [[w11,w66,w276,w362,w418,w468],[w216,w276,w362,w418,w449,w468],[w132,w276,w348,w362,w449,w468],[w113,w348,w362,w418,w449,w468],[w276,w322,w362,w418,w449,w468],[w212,w276,w362,w418,w449,w468],[w34,w276,w362,w418,w449,w468],[w21,w276,w362,w418,w449,w468],[w10,w78,w276,w362,w418,w468],[w276,w362,w407,w418,w465,w468],[w78,w276,w362,w418,w449,w468],[w78,w276,w362,w407,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_55 : LevelN true n54_T 5 n54_d5_55 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x280b6f6604859,0x90009376d405,0x2010165e624e,0x5983af3a0da4c,0x1e78f8]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5_56 : List (List Nat) := [[w78,w276,w362,w418,w468],[w52,w276,w362,w418,w449,w468],[w41,w276,w362,w418,w449,w468],[w20,w276,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l5_56 : LevelN true n54_T 5 n54_d5_56 :=
  levelStep_fast (nl := 710) (nx := n54_x4) (hintWords 2048 5 [0x41b10c2182c859,0x21e8059]) n54_cfg n54_l4 n54_len4 rfl (by decide +kernel)
def n54_d5 : List (List Nat) := (((((n54_d5_0 ++ (n54_d5_1 ++ n54_d5_2)) ++ ((n54_d5_3 ++ n54_d5_4) ++ (n54_d5_5 ++ n54_d5_6))) ++ ((n54_d5_7 ++ (n54_d5_8 ++ n54_d5_9)) ++ ((n54_d5_10 ++ n54_d5_11) ++ (n54_d5_12 ++ n54_d5_13)))) ++ (((n54_d5_14 ++ (n54_d5_15 ++ n54_d5_16)) ++ ((n54_d5_17 ++ n54_d5_18) ++ (n54_d5_19 ++ n54_d5_20))) ++ ((n54_d5_21 ++ (n54_d5_22 ++ n54_d5_23)) ++ ((n54_d5_24 ++ n54_d5_25) ++ (n54_d5_26 ++ n54_d5_27))))) ++ ((((n54_d5_28 ++ (n54_d5_29 ++ n54_d5_30)) ++ ((n54_d5_31 ++ n54_d5_32) ++ (n54_d5_33 ++ n54_d5_34))) ++ ((n54_d5_35 ++ (n54_d5_36 ++ n54_d5_37)) ++ ((n54_d5_38 ++ n54_d5_39) ++ (n54_d5_40 ++ n54_d5_41)))) ++ (((n54_d5_42 ++ (n54_d5_43 ++ n54_d5_44)) ++ ((n54_d5_45 ++ n54_d5_46) ++ (n54_d5_47 ++ n54_d5_48))) ++ (((n54_d5_49 ++ n54_d5_50) ++ (n54_d5_51 ++ n54_d5_52)) ++ ((n54_d5_53 ++ n54_d5_54) ++ (n54_d5_55 ++ n54_d5_56))))))
theorem n54_l5 : LevelN true n54_T 5 n54_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n54_l5_0 (LevelN_append n54_l5_1 n54_l5_2)) (LevelN_append (LevelN_append n54_l5_3 n54_l5_4) (LevelN_append n54_l5_5 n54_l5_6))) (LevelN_append (LevelN_append n54_l5_7 (LevelN_append n54_l5_8 n54_l5_9)) (LevelN_append (LevelN_append n54_l5_10 n54_l5_11) (LevelN_append n54_l5_12 n54_l5_13)))) (LevelN_append (LevelN_append (LevelN_append n54_l5_14 (LevelN_append n54_l5_15 n54_l5_16)) (LevelN_append (LevelN_append n54_l5_17 n54_l5_18) (LevelN_append n54_l5_19 n54_l5_20))) (LevelN_append (LevelN_append n54_l5_21 (LevelN_append n54_l5_22 n54_l5_23)) (LevelN_append (LevelN_append n54_l5_24 n54_l5_25) (LevelN_append n54_l5_26 n54_l5_27))))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n54_l5_28 (LevelN_append n54_l5_29 n54_l5_30)) (LevelN_append (LevelN_append n54_l5_31 n54_l5_32) (LevelN_append n54_l5_33 n54_l5_34))) (LevelN_append (LevelN_append n54_l5_35 (LevelN_append n54_l5_36 n54_l5_37)) (LevelN_append (LevelN_append n54_l5_38 n54_l5_39) (LevelN_append n54_l5_40 n54_l5_41)))) (LevelN_append (LevelN_append (LevelN_append n54_l5_42 (LevelN_append n54_l5_43 n54_l5_44)) (LevelN_append (LevelN_append n54_l5_45 n54_l5_46) (LevelN_append n54_l5_47 n54_l5_48))) (LevelN_append (LevelN_append (LevelN_append n54_l5_49 n54_l5_50) (LevelN_append n54_l5_51 n54_l5_52)) (LevelN_append (LevelN_append n54_l5_53 n54_l5_54) (LevelN_append n54_l5_55 n54_l5_56))))))
def n54_x5 := toC16 n54_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len5 : 676 = n54_d5.length := by decide +kernel
def n54_d6_0 : List (List Nat) := [[w193,w209,w276,w362,w418,w449,w468],[w193,w276,w362,w418,w449,w468],[w70,w276,w362,w404,w418,w449,w468],[w70,w276,w362,w418,w449,w468],[w202,w209,w276,w362,w418,w449,w468],[w202,w276,w362,w418,w449,w468],[w56,w276,w362,w404,w418,w449,w468],[w56,w276,w362,w418,w449,w468],[w206,w209,w276,w362,w418,w449,w468],[w206,w276,w362,w418,w449,w468],[w209,w276,w362,w418,w449,w468,w479],[w276,w362,w418,w449,w468,w479]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_0 : LevelN true n54_T 6 n54_d6_0 :=
  levelStep_fast (nl := 676) (nx := n54_x5) (hintWords 2048 5 [0x3fd2b00140e005,0x32b6ff810820,0x15d00cff802c00,0x1602bf0080d81b,0x40780c094b0825,0x304008001c08,0x16604008001965,0x40c01a084b3820,0x332b40cc0c81a,0x16c2d65a81b169,0x16e0000000016d,0x3e06656a0a413,0x3f06c0cc02804,0x3300400819807,0x17382c09412971,0x3306c0d81b033,0x330665d020833,0x17606c0d8ba833,0x48004104bb836,0x1095074bc002,0x17c0025ee0f04b,0x421032064ae802,0x252fe5f80441e,0x42784d09412980,0x18400212800801,0x130a00400801,0x3d09461825001,0x17a00012cc383d,0x1893101542a00d,0x1a0345b00697a,0xd00000007c2e,0x18b01a00000010,0xd0ab0c012825,0x550a863406854,0x5531c1542a055,0xb08002c2a18f,0x43786c6461a021,0x15f0170e020009,0x43a0320640c995,0x1b0365fa1e43b,0x93340321b43d,0x253221742e05c,0x19c000068cd80c,0x19e04267406000,0xa33e1740504b,0xa0140281280a,0x140000d05d,0x250ba1742e80a,0x140002e85d,0x2b0ba0300000a,0x1988a0962202b,0x4d0320940c825,0x1b88e0962304d,0xb0360940d825,37]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_1 : List (List Nat) := [[w5,w209,w276,w362,w418,w449,w468],[w5,w276,w362,w418,w449,w468],[w84,w276,w362,w404,w418,w449,w468],[w84,w276,w362,w418,w449,w468],[w209,w234,w362,w418,w449,w468],[w209,w263,w362,w418,w449,w468],[w209,w276,w348,w418,w449,w468],[w209,w276,w362,w404,w418,w449,w468],[w209,w276,w362,w405,w418,w449,w468],[w10,w276,w362,w404,w418,w449,w468],[w209,w276,w362,w418,w439,w449,w468],[w8,w276,w362,w404,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_1 : LevelN true n54_T 6 n54_d6_1 :=
  levelStep_fast (nl := 676) (nx := n54_x5) (hintWords 2048 5 [0x250800242e009,0x904a02c129a4,0x258920640c825,0xa04b1280d81b,0x2501669c2000b,0x4004a1002000b,0x670320640d837,0x67353120d4192,0x62c339aa,0x450034068b8c4f,0x190ce05009067,0x6b3240640c016,0x1ae03e6b433867,0x2e3601a4d781f,0x670ce19c171b1,0x670d21a434867,0x190340800d020,0x200000001001a,0x2181a0640c821,0x4310c2184c2418,0x208a669ccf99a,0x8ac0680d01a,0x45a8b26d0d9800,0x200400801045b,0x1b90e4084101b8,0x250341700d021,0x41b2ca0000001a,0x2504a66e19985,0x45e0340682e44e,0x5c0000022f9b3,0x9034170de05c,0x4a00004800,0x19c86461a0d166,0x900113412825,0x1bc0126e000461,0x1be2ba0300d009,0x1a82e0660816c,0x1c12be700df973,0x1b303259e0a9c2,0x2538612cdc800,0x46a0331a412c68,0x252ea06a3581b,0x42f3931b0bf1b1,0x258dc0940d987,0x4710371c00cc6f,0xd7025]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_2 : List (List Nat) := [[w193,w234,w276,w362,w418,w449,w468],[w128,w276,w329,w362,w418,w449,w468],[w128,w276,w362,w418,w449,w468],[w202,w276,w329,w362,w418,w449,w468],[w109,w276,w329,w362,w418,w449,w468],[w109,w276,w362,w418,w449,w468],[w228,w234,w276,w362,w418,w449,w468],[w228,w276,w362,w418,w449,w468],[w234,w276,w362,w418,w449,w468,w481],[w234,w276,w362,w418,w449,w481],[w276,w362,w418,w449,w468,w481],[w276,w362,w418,w449,w481]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_2 : LevelN true n54_T 6 n54_d6_2 :=
  levelStep_fast (nl := 676) (nx := n54_x5) (hintWords 2048 5 [0x47339c0183a806,0x38ea74200020,0x7a0340680d87a,0x7e2b87480d03e,0x1b2104754ea1d3,0x1d7000000eb07e,0x15c07c0180203e,0xf01c1f80d033,0x253b00680d03e,0x1db0fc76a3e825,0x3e07c0f83f07e,0x7e1040f8ee03e,0x1de9021f83f07e,0x48311021c00082,0x1e10025ec00c84,0x1002000259e2,0x17b0020040081a,0x1e400278c00801,0x20025ec469e5,0x100200000001,0x48a032064eb001,0x100000000808,0x2504a79c00801,0x10020042448c,0x1002234009e9,0x480027a800801,0x1ec124248241eb,0x4910402540988d,0x1ef02924830813,0x15f0227c408c94,0x4970340680d1f2,0x42202726a4cc98,0x49c03606c0d9f7,0x140292524f49d,0x1fb022278089b3,0x9e3fa7f008811,0x4a404a7bcff9fe,0x20202480409014,0x320000c812,0x14c81010203,0x1214c18502814,0x128ee0740e9d0,0x48811222642812,0x1236805252014,0xa60240480901d,0x1240c04809012,0xa602429809089,0x20941029903812,0x1211229a57a0a,0x1d024835060a6,0x1204a048090a6,0x1202404809012,0x240000c8a6,0x1d42083e59012,0x21204a8440e825,0x1a04a0681281a,0xa614c048128a6,0x24000530a6,0x4b714c05000012,0x2597022412889,0x250360940dcb9,0x120240940981b,0x1202407409012,0x12024048090a6,0x1202404809012,0x12024048090a6,0x4ba03a2980e8a6,0x1d4302240ecbb,0x1d04a0750d219,0xa614c298534bf,0xa602404809012,0x25113306600a6,0x10f089]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_3 : List (List Nat) := [[w6,w234,w276,w362,w418,w449,w468],[w6,w276,w362,w418,w449,w468],[w141,w276,w329,w362,w418,w449,w468],[w141,w276,w329,w362,w418,w449],[w141,w276,w362,w418,w449,w468],[w141,w276,w362,w418,w449],[w234,w259,w362,w418,w449,w468],[w234,w263,w362,w418,w449,w468],[w8,w234,w362,w418,w449,w468],[w234,w276,w314,w362,w449,w468],[w234,w276,w329,w362,w418,w449,w468],[w234,w276,w329,w362,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_3 : LevelN true n54_T 6 n54_d6_3 :=
  levelStep_fast (nl := 676) (nx := n54_x5) (hintWords 2048 5 [0x250240444f011,0x2502609409a1f,0x1104a8800d01a,0x2598a06c0d825,0x950b604c09012,0x22344404c12813,0x1a0362004a825,0x1f00341bc4001a,0x6f44818261a00,0x2000df32830225,0x6f0de18040080,0x453c41bc37860,0x22708a114229e5,0x450c011514ccc,0x2d05a74437860,0x6f4541bc379d4,0x600c01bc3786f,0x2d0c00b4da86f,0x6f456000001e7,0x193b01bc0600a,0x160c006a68019,0x1f003406837818,0x6045f349168c0,0x23208a8c422a30,0x6f0de1bc3786f,0x2330c06d83786f,0x600c00b66c02d,0x4da9b218030060,0x23808a1151b86f,0x2390de1bc3786f,0x600de8e81682d,0x6f0de1bc37860,0x23c47611437845,0x609c211416845,0x450c018022a3e,0x6f0de1bd1f86f,0x6f0de1bc3786f,0x2d36e1803786f,0x1919c0b430060,0x190361540c8ce,0x610000002504a,0x2063f721c0d81b,0x2030938a69ccd,0x1919c33920020,0x4e619d3940c819,0x24548890c00000,0x6149033923a46,0xce0c2338670ce,0x9e0c292867249,0x2512a0644f019,0x1208b2819,0x2504a8064842b,0x4ef040080cd4c9,0x4f00320644f09e,0x610c290e7889e,0x9e49e000004f2,0x2521ac27928a50,0x190322544a89e,0x2034e278fe019,0x1912a25529820,0x25512a9500c819,0x4ac18430a45,0x10020000,0x23646a899011fc,0x954b29604aa57,0x30322552d0d7,0x3400001800,0x1fd8f20680d020,0x209c735a67207,0x300096c01800,0x304000c10000,0x24f00636801a47,0x503200d2b803,0x25e4ba97030861,0x2624c20813025f,0x15d04098c10020,0x47e0351e8eb264,0x4ba91a06c0dc28,0x3d2000c24df,0x149000400801,0x2163b406400861,0x610fc18530a3b,0x267a154240087e,0x1a0340801050c,0x18fe0823b01a,0x4bb964820ff001,0x2699c134665a22,0x104000535001,0x100208000801,0x10fc00400801,0x25800294000801,0x26b0fc00830801,0x2620fc08136a6c,0x26f0409b810020,0x7e]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_4 : List (List Nat) := [[w31,w234,w276,w362,w418,w468],[w234,w276,w348,w362,w418,w449,w468],[w10,w234,w276,w362,w418,w449,w468],[w234,w276,w362,w405,w449,w468],[w234,w276,w362,w418,w439,w449,w468],[w8,w276,w329,w362,w418,w449,w468],[w193,w234,w362,w418,w449,w468],[w128,w276,w329,w362,w418,w468],[w202,w276,w329,w362,w418,w468],[w109,w276,w329,w362,w418,w468],[w228,w234,w362,w418,w449,w468],[w234,w362,w418,w449,w468,w481]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_4 : LevelN true n54_T 6 n54_d6_4 :=
  levelStep_fast (nl := 676) (nx := n54_x5) (hintWords 2048 5 [0x610c206c3081b,0x10c218401002,0x200040d81b061,0x20040800d01a,0x22343083d049ff,0x20408f517228,0x3600400801020,0x24a200801002,0x27004008001259,0x47ca2c9c4af836,0x19a9ae8400d166,0x203700028b800,0x26e4c60652e009,0x1a74ea0953a025,0x2770329d800000,0xb468094ee81a,0x90059c08819,0x42a00009400011,0x4c804a0950248f,0x2780223b0089b9,0x110009e408800,0x111da04524800,0x25c02296808a52,0x614f69c137a7a,0x140329f030861,0x4299169fa90c22,0x24302b3525b81b,0x614940013f800,0x52504a18540019,0x4e9a4e06a93025,0x1ea0014a00d81b,0x201e88c412801,0x21a5408294820,0x52b0c218532c18,0x28c516a2944a88,0x200414ce99531,0x30074a410020,0x538a6f4d948a90,0x29504008010020,0x2152c15810820,0x7e52e00400a67,0x1a0360f84107a,0x28507c0680d03e,0x53f5354f54c033,0x29c0fc9ac728e5,0x28507c2083f07e,0x29e53a1f83f07e,0x7e07ca855029f,0x3e5460f81f2a2,0x1002a96a407e,0x50948412953001,0x2a955152c3f07e,0x552aa2ab2a7d4e,0x154a00400d53,0x109400400801,0x4b002ac000a69,0x2b25620f41e84a,0x4a56cad55a2b3,0x1002a94252b7,0x100200424001,0x26700200400801,0x55e5735703f07e,0x1002a96b02bb,0x100200424001,0x2bd00200535001,0x2be1242482408d,0x2c3584b05602bf,0x9558a12162048,0x2004008163288,0x9eadd5b6b656b,0x610c2b2ea64f1,0x573ae55c6b8061,0x11a82a40770ee,0x2d15a158aaa811,0x2d313cb4ab9ac5,0x9e4f03bc4f2d4,0x2d00240480e81d,0x57caf75e96aad1,0x2da14cb66bd8ee,0x1d5ba0756e2db,0x53e040b816fade,0x8914c082c2820,0xa614cb8d710a6,0x2e4000298530a6,0xa60320000c800,0x89b1422572819,0x55f0c2ba5742e7,0x2d512a18575061]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_5 : List (List Nat) := [[w234,w362,w418,w449,w481],[w6,w234,w362,w418,w449,w468],[w141,w276,w329,w362,w418,w468],[w141,w276,w329,w362,w418],[w234,w314,w362,w449,w468],[w234,w329,w362,w418,w468],[w31,w234,w362,w418,w468],[w234,w348,w362,w418,w449,w468],[w10,w234,w362,w418,w449,w468],[w234,w362,w405,w449,w468],[w234,w362,w418,w439,w449,w468],[w8,w276,w329,w362,w418,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_5 : LevelN true n54_T 6 n54_d6_5 :=
  levelStep_fast (nl := 676) (nx := n54_x5) (hintWords 2048 5 [0x1d03a0740ea91,0x55602404809542,0xeeaf558c44889,0xa603abac5357c,0x1d5d94400e8a6,0x2ef5dc07576889,0xa6b2a076ca01d,0xa6112298530a6,0xa6024299790a6,0x599112bd1798a6,0x28c13cb157b089,0x955f0bdc10020,0x2f90c2186a8255,0x5b0b6298532d5,0x2fa5aab1409813,0x2fe12abf57e2fb,0x956003604aaff,0x2d760200400ab9,0x1a0361bc30080,0x2980de0680d06f,0xc059f6983f07e,0x30308a11560ab4,0x4560c11582da8,0x2cf540a4c37860,0x59fb3cb616bad6,0x3080de1bd83da0,0x6f0de1bc37b09,0x2db5e0b58506f,0x2d661a11422b0c,0x6f0c01bc402d8,0x2d61c1bc3786f,0x4556aacd8782d,0x450de115612c0,0x26d08a11437845,0x5b508a0b422b10,0x2945241bc3006f,0x6f542a7c1682d,0x6f0de1bc37b12,0x304000010020,0x2004008010000,0x11b23756aa3020,0x2fd5d6b6569567,0x20032082db5ab,0x611b41846d5b7,0x31862ec598adb8,0x31d638c6d8d319,0x2063d41810020,0x2004008010020,0x200400801031f,0x3221b57146d320,0x2004172192323,0x1a8008010020,0x2ec5b4b4c00801,0x610416d2d3afe,0x7e0fc1f83f020,0x590afd5dd4e07e,0x20040c4181da2,0x200400818f07e,0x2064a08010020,0x5c90fc08010020,0x610fc1f83f07e,0x610c218430861,0x6106c08030820,0x6106c0d81b036,0x2004018430861,0x200400810020,0x3045febb56dad4,0x2004008010311,0x2004008010020,0x3606cc981b020,0x5cc64ea201b036,0x53cba173ee75cd,0x2dc01202410295,0x12265c08196dae,0x190324880cb16,0x5d30c218651122,0x31f24408010020,0x325a2608010020,0x32d04008010020,0x1226604a091020,0x32d6654f998a8c,0x190324748e820,0x4c666847599819,0x20040cd430861,0x2dd01602d52020,0x200400801030b,0x11d0400801032d,0x12d52c4759b12c,0x66e9e2a392d,0x12aab600008b00,0x2e35c49e2b412a,0x3166716b6d6300,0x5121d8ce99c8ec,0xec64c3b4765c9,0x5df1d8cd876330,0xed0c21859e0ed,0x19032cf99e861,0xedbc83b59f819,0x3426835300a815,0x5a95ca186aa55d,0x34304128835b20,0x190d61867a020,0x3456881ac0c86b,0x610d61ac35819,0x133bd41ad9f861,0x5ea0c218433861,0x5eb558005a3061,0x1a080102f62bb,0x5ee080d240d01a,0x1bde1f83f222,0x1002af400801,0x14b000420001,0xf400200400b46,0x40642c1973002,0x20340]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_6 : List (List Nat) := [[w31,w170,w362,w418,w468],[w31,w263,w276,w362,w418,w468],[w8,w31,w276,w362,w418,w468],[w31,w276,w362,w405,w418,w468],[w10,w170,w362,w418,w449,w468],[w202,w259,w276,w362,w418,w449,w468],[w162,w259,w276,w362,w418,w449,w468],[w162,w276,w362,w418,w449,w468],[w257,w259,w276,w362,w418,w449,w468],[w257,w276,w362,w418,w449,w468],[w259,w276,w362,w418,w449,w468,w482],[w276,w362,w418,w449,w468,w482]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_6 : LevelN true n54_T 6 n54_d6_6 :=
  levelStep_fast (nl := 676) (nx := n54_x5) (hintWords 2048 5 [0x34c0044e001002,0x11c00400801002,0x3606c0d800938,0x1382704e01b036,0x20040089c138,0x200400801002,0x200400801020,0x11c2384708e11c,0x3606c4708e11c,0x1b27206c1b036,0x12724e401139,0x1a0341700134d,0x34e06c0d8ff85c,0x25100417001002,0x269a00801002,0x34d0363d07a01b,0x4003406820002,0x269e0d81b223,0x11e83d001002,0x34d00496420002,0x730e600801002,0x3500e606c9d073,0x730361cc0db51,0x3520047fc39836,0x3664c0d938002,0x1a2740689d036,0x13a034d51a993a,0xdd06c4f6fc93a,0x6d7e41b036,0x96aa0000580b,0x4c723a0640c91d,0xa2397e89c138,0x11c01602c1000b,0x11c238471aa91c,0x5fc6ae02046808,0x7002004be04a,0x17c00400025000,0x24821280104a,0x209400000002,0x196b2004be04a,0x700000aff019,0x35b00000801002,0x200580012825,0x200490025002,0x87094009ae802,0xcf19e12801242,0x171e805c43b5e,0x17e02ad85b035f,0x19844d880d01a,0x36002f81703019,0x1399ce05521818,0x1b6c606012b5f,0xcec10129b2000,0x4902c06000607,0x1604a0580b244,0x365080b016,0x1429d005800016,0x36604ad9424849,0x1a04a0681281a,0x6091142284508a,0x1904a06705025,0x14204a5080c825,0x1600005800142,0x2502e5080c000]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_7 : List (List Nat) := [[w7,w259,w276,w362,w418,w449,w468],[w7,w276,w362,w418,w449,w468],[w176,w259,w276,w362,w418,w449,w468],[w176,w276,w362,w418,w449,w468],[w259,w263,w362,w418,w449,w468],[w259,w276,w314,w362,w418,w449,w468],[w259,w276,w348,w362,w418,w449,w468],[w10,w259,w276,w362,w418,w449,w468],[w8,w263,w362,w418,w449,w468],[w206,w263,w276,w362,w418,w449,w468],[w42,w276,w362,w418,w439,w449,w468],[w42,w276,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_7 : LevelN true n54_T 6 n54_d6_7 :=
  levelStep_fast (nl := 676) (nx := n54_x5) (hintWords 2048 5 [0x36704a0549c815,0x1a0340940b825,0x60c03206412b68,0x1702c0940a825,0x1704a05d22874,0x251a43487a4e9,0x6c0b0f4,0x60d6d2d9db0018,0x35b03000000018,0x19bfeda80d01a,0x1802c00307019,0x1848c055b0000,0x1452893a80c018,0x14428813827145,0x1b04a06c9c81b,0xc050adae985,0x36904a095b1800,0x139c1e7ec2504a,0x18400d81b,0x36d28c5189ccee,0x3596dedb8ae939,0x61403691db8000,0x3732fd3adb9371,0x34619ade18,0x4ed03727c25619,0xc36095bb025,0x18740db78,0x37b04ade812800,0x40000001be025,0xdf4fe040,0x9ec44031a6b46,0x1987017006623,0x6b328d1035825,0x3800000013f1ba,0x194c4c0680d381,0x6b01e0389986b,0x2800d604c09067,0x9c0d61ada286b,0x6b28e51d2589c,0x35b83]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_8 : List (List Nat) := [[w228,w263,w276,w362,w418,w449,w468],[w35,w276,w362,w418,w439,w449,w468],[w35,w276,w362,w418,w449,w468],[w257,w263,w276,w362,w418,w449,w468],[w22,w276,w362,w418,w439,w449,w468],[w22,w276,w362,w418,w449,w468],[w263,w276,w314,w362,w418,w449,w468],[w263,w276,w348,w362,w418,w449,w468],[w10,w263,w276,w362,w418,w449,w468],[w263,w276,w362,w405,w418,w449,w468],[w10,w276,w362,w418,w439,w449,w468],[w263,w276,w362,w418,w439,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_8 : LevelN true n54_T 6 n54_d6_8 :=
  levelStep_fast (nl := 676) (nx := n54_x5) (hintWords 2048 5 [0x139c52171c2014,0x49a13c7f00a62a,0xc03ec3001281a,0x72710a4c,0x19702300fb387,0x72918b716019,0x6f180008010c0,0x5f26863000580a,0xc008c300a4b6b,0x38a18030126949,0x621292524dd8c0,0x605272061c5818,0x156c205412800,0x1a392055b0b6c,0x190329fb1801a,0x150000000be31,0x1502a00000018,0x151e80553f84c,0x15f1e89380ab8b,0x193fb895c7b8e,0x39172093c00165,0x1800004dc4,0x1bcc440031381a,0x11000094055e3,0x62e0320000a000,0x392272949c2000,0x2a06c1286f,0xc5e06c00018,0x1b6b8b]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_9 : List (List Nat) := [[w8,w276,w362,w418,w439,w449,w468],[w8,w276,w352,w362,w418,w449,w468],[w276,w352,w362,w418,w449,w468],[w8,w276,w362,w409,w418,w449,w468],[w276,w349,w362,w418,w449,w468],[w8,w276,w362,w418,w442,w449,w468],[w264,w276,w362,w418,w449,w468],[w8,w276,w314,w362,w418,w449,w468],[w8,w276,w348,w362,w418,w449,w468],[w8,w276,w362,w405,w418,w449,w468],[w193,w276,w314,w362,w418,w449,w468],[w118,w276,w314,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_9 : LevelN true n54_T 6 n54_d6_9 :=
  levelStep_fast (nl := 676) (nx := n54_x5) (hintWords 2048 5 [0xc6f406c12818,0x4008000020025,0x901200004b49,0x901200020040,0x94a610020009,0x63701609404b7a,0x1ba4d8e00c819,0x271c81b,0x527080101cb00c,0x25080100205ee,0x1fc12a0940a37b,0x1cb72e3d12a000,0x63ec7a0031e000,0x34b2907300063f,0x1972652012df3,0x718190720019,0x929000801148,0x14873c03040148,0x1482913e4a6148,0x61f26e4dc12948,0xf404a061be14c,0x1a03472c0b825,0x64403206541643,0x2e00000015,0x1739a0000b017,0x1702e4e40ba84,0xf31e64e67d025,0x257420949ce20,0x642032e580d637,0x3a304a95dd1000,0x3409406321,0x25028d0020040,0xf44b4000fe019,0x3a5238534003a4,0x3a704056c01e4a,0x303400189ba8,0x3aa75296c0195b,0x314]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_10 : List (List Nat) := [[w118,w276,w362,w418,w449,w468],[w276,w309,w314,w362,w418,w449,w468],[w276,w309,w362,w418,w449,w468],[w276,w314,w362,w418,w449,w468,w485],[w276,w314,w362,w418,w449,w485],[w276,w362,w418,w449,w468,w485],[w276,w362,w418,w449,w485],[w9,w276,w314,w362,w418,w449,w468],[w9,w276,w362,w418,w449,w468],[w150,w276,w314,w362,w418,w449,w468],[w150,w276,w314,w362,w418,w449],[w150,w276,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_10 : LevelN true n54_T 6 n54_d6_10 :=
  levelStep_fast (nl := 676) (nx := n54_x5) (hintWords 2048 5 [0x140195b,0x300000003003,0x38fc9e06c0db6f,0x303994012825,0x3006dc001875,0x1c75a0700e3a2,0x31575e00c3abae,0x65329c4f48e93d,0x15fb72ec5d80dd,0x3b47660032b000,0x316244970003b5,0x65a274ed891122,0x1b036eca0193d,0x3b1cb395f2c01b,0x5baa004e86e8dd,0x376ec5c9d13a,0x5bb1baee012bb0,0x65d0340646dbb9,0x14ecb63740d0c7,0x25d054ea4153a7,0x3ba18e31d8c0c7,0xdb1b636c63e5f,0xddc9a53ca7e4b,0xc71b636c6ebb8,0xdbb794046d8db,0xc71b636c638db,0x39018e31ddde5e,0x257780a81282a,0x25000094003bd,0x251b636c6d800,0xdb1b636c6d8db,0xdb014064638db,0xdb04a31c6d80c,0x1a18e31c638c7,0x140340480d0db,0x14f04a53f1a0c7,0x2503798412e60,0x2527a06c1281b,0xc705436c150db,0xc705431c150c7,0x3be05453c15371,0x664054094153bf,0xdb1b636c6d8db,0xdb1b636c6d8db,0xdb1b636c638db,0xc718e31c638db,0xc71b636c6d8db,0x2529f98f310c7,0x13a2444e9e014f,0x5bd7820958c8db,0x2578400000025,0x1b04a4e81293d,0xdb1b60973301b,0x2527a4f48e91d,0x191b64741293d,0x3b16343740d01a,0xdd7876f9e0bb8,0xdb1b6ee06ee67,0x3a81ba3746e8c8,0xc84bc0a5d5029,0xdd1903206431b,0x760ed9306e8dd,0xdd1903746ee4e,0xdd1bb6fe810dd,0xdd7880000038f,0x120343740600a,0x1b0378cc0d014,0xc84be4e9d8e68,0x297223206431c,0x5c0a0637414ba3,0xdd1ba3746e8dd,0xdd190320640dd,0xed91c3b635]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_11 : List (List Nat) := [[w150,w276,w362,w418,w449],[w276,w314,w348,w418,w449,w468],[w206,w276,w348,w362,w418,w449,w468],[w276,w362,w405,w418,w464,w468],[w79,w276,w362,w405,w418,w449,w468],[w79,w276,w362,w418,w449,w468],[w79,w276,w362,w405,w418,w468],[w79,w276,w362,w418,w468],[w10,w276,w348,w418,w449,w468],[w276,w309,w348,w362,w418,w449,w468],[w66,w276,w362,w405,w418,w449,w468],[w66,w276,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_11 : LevelN true n54_T 6 n54_d6_11 :=
  levelStep_fast (nl := 676) (nx := n54_x5) (hintWords 2048 5 [0xdd78c0a414bc5,0xc81ba3746e8dd,0x760ed9a46e8dd,0x291ba0a46ee6a,0x2963a321300c8,0x3721900a4640c8,0xdd1ba0a43b029,0x5041ba3746e8dd,0xdd1ba3746edc1,0xc8190320640dd,0x263cd99add6966,0x192444898f922,0x1a0320940c922,0x2577394a0581a,0x19032489e1825,0x1a0359ba50e6d,0x627000100913cb,0x4370124cb38122,0x8479c211e6b3b,0x3706ecf01ba7b,0x3d01f0f3c39873,0x737a20dde38f8,0x37cee1cc39bd2,0x3706e4cc39933,0x3706e0dc39837,0x1904a0dc1be77,0x1bd0e61ccc9b3d,0x3d4000001ba133,0x1337aa0680d272,0x6b3264cc0800e,0x13303205c0b019,0x900e6241ba933,0x1330b21cc2ca73,0x736fc4cc99933,0x737accac39933,0x3d82679ec1b837,0x1334f8241ec890,0x597b44cc99b3e,0x680266f202cbdb,0x1332664cc99933,0x90120f7499e80,0x590b2cb1efbde,0x1332664cdf0be0,0x1332661cc99933,0x133120164481c3,0x1331204cc48133,0x133120e9048392,0x597c416499859,0x1332664cc2cbe3,0x9016f9012933,0x68a04af9412800,0x32d7b8f4c0d01a,0x3e70120680d355,0x3e81bacbb3f673,0x65a2443774694c,0x32b2740940d5dc,0x3c9274ed99c873,0x384f6de8353,0x13d274ed9f5000,0x2727d64e802804,0x1b036fb00db2c,0x13a0160286ee91,0x33a23a9e813827,0x13a2744748e91d,0x3e86a81689d13a,0x13a]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6_12 : List (List Nat) := [[w228,w276,w362,w405,w418,w449,w468],[w54,w276,w362,w405,w418,w449,w468],[w54,w276,w362,w418,w449,w468],[w276,w348,w362,w405,w418,w449,w468],[w10,w276,w362,w405,w418,w449,w468],[w10,w267,w276,w362,w418,w449,w468],[w267,w276,w362,w418,w449,w468],[w10,w276,w362,w407,w418,w449,w468],[w276,w350,w362,w418,w449,w468],[w10,w276,w362,w418,w441,w449,w468],[w265,w276,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l6_12 : LevelN true n54_T 6 n54_d6_12 :=
  levelStep_fast (nl := 676) (nx := n54_x5) (hintWords 2048 5 [0x73c5c0034913a,0x2783e204477693,0x1104a001ec3cd,0x3d979c9e4089f1,0x1a034708089f1,0x1100000009e94,0x14d2a06c0db74,0x2602204400000,0x3ca022e1008895,0x686022d4997895,0x1a1ba0689d330,0x3cb7d006b46019,0x251baf88a65d4,0x7c65259b019,0xb04af9005825,0x27501600000009,0x1bc37a580c819,0xa0160034b81b,0xb4ec02c2e000,0x5c04a02c05b78,0xdd7ca171f205c,0x3f4292ccc8e825,0x69a001a64001c5,0x13d38c0034e69b,0x13a27a09491122,0x1ba324f402804,0xdb27a0274e81b,0x51b27a4f49100c,0x2527a4f49edd8,0x250dfa2891689,0x1a38a04c12949,0x474f01a,0x69f03606dbb813,0x1c700004809800,0x136f204c4f013,0x3e66ad76412813,0x9e]) n54_cfg n54_l5 n54_len5 rfl (by decide +kernel)
def n54_d6 : List (List Nat) := (((n54_d6_0 ++ (n54_d6_1 ++ n54_d6_2)) ++ (n54_d6_3 ++ (n54_d6_4 ++ n54_d6_5))) ++ ((n54_d6_6 ++ (n54_d6_7 ++ n54_d6_8)) ++ ((n54_d6_9 ++ n54_d6_10) ++ (n54_d6_11 ++ n54_d6_12))))
theorem n54_l6 : LevelN true n54_T 6 n54_d6 := (LevelN_append (LevelN_append (LevelN_append n54_l6_0 (LevelN_append n54_l6_1 n54_l6_2)) (LevelN_append n54_l6_3 (LevelN_append n54_l6_4 n54_l6_5))) (LevelN_append (LevelN_append n54_l6_6 (LevelN_append n54_l6_7 n54_l6_8)) (LevelN_append (LevelN_append n54_l6_9 n54_l6_10) (LevelN_append n54_l6_11 n54_l6_12))))
def n54_x6 := toC16 n54_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len6 : 155 = n54_d6.length := by decide +kernel
def n54_d7_0 : List (List Nat) := [[w209,w276,w362,w418,w449,w468],[w234,w276,w362,w418,w449,w468],[w234,w362,w418,w449,w468],[w31,w276,w362,w418,w468],[w259,w276,w362,w418,w449,w468],[w263,w276,w362,w418,w449,w468],[w8,w276,w362,w418,w449,w468],[w276,w314,w362,w418,w449,w468],[w276,w348,w362,w418,w449,w468],[w10,w276,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l7_0 : LevelN true n54_T 7 n54_d7_0 :=
  levelStep_fast (nl := 155) (nx := n54_x6) (hintWords 1024 6 [0x6800,0x64210642156558,0x6c4b5755c7d9f5,0x585607e9f906c4b,0x80a015956458d62,0x1a0000000000,0x16800000,0,0x68000000000169,0x681a0681a0681a,0x696a0681a0681a,0x12c215ac1a0681a,0x5b821820215b021,0x190004b8284b,0x68200682056570,0x83800000008360c,0x83c1b1841b185f8,0x5e9795e1775da10,0x86e1a8657d5f17b,0x1680021c,32,0x6400,0x184000000060800,0x60c0000000,0x614190000061000,0x61d860801906420,0x81890818818420,0x6419064190818a,0x641962c1906461,0x186281858c06419,0x8a8200818e,0x64a2c184618ac00,0x66328c59565193,0x888200641908198,0x66c206686108199,0x64190642067020,0x659d0641918419,0x8e8616781906419,0x6c0206c0206c61,0xd81b0681b0681b,0x6c1b06c1b06c36,0x669880081a0081a,0x9a1680020d802,0x681a0681a009a2,0xd9a30681a0681a,0x6940006c000da3f,0x6981a1281a1295d,0x33819339f8901a7,0x24290419,0x6b5ac6adaa6a5a8,0x6bdae,0x608000004a,0,0x1b0000000001b,0x3384a6c40000000,0x6c1b12a1d06c4a,0x6c4a6cc4a6c84a,0x934ce3381b338ce,0x6e4b06cce938ce,0x1b40001b06c1b,0x685c0685c585b5,0x649e5ddb894a51,0x6a5bb956540649e,0x9625706d3906d39,0x1690000000000,0x1830000000000,0x1b00000000000,0,0x171be000006d000,0x4e45c8e6271709e,0x171c0171bf171a1,0x279c12793927a09,0x4e65f4e5c327a5d,0x10165094006d000,0x95c67141a1001a,0x71c19254192557d,0x3d01b3d1ad09663,0x2657241b,0x400000000000,0x61000,0x6d0000000000000,0x72c000000000000,0x1019f6344025440,0x944073040688f4,0x734953d0955bc40,0x94f47109509495,0x73c0000d59738f4,0x68030680000dd0,0xd980658506403,0xdb10640306419,0xdcb00dbe00d4e,0x681a0681a0641a,0x6d4e06d4e7d269,0x751d3749d19ae6a,0x769d9761d7759d5,0x681a0681a771db,0x8801a0681a06819,0x681a0681a06a33,0x681a0681a7741a,0x9e0190641906419,0x53a590641906419,0x9585de53a66,0x9fa7d9f27b0027a,0x68095a81a00009,0x4880966d890241a,0x254c025b28f809,0x7901a025cc025bf,0x48819489d27941a,0x53212a0e82a0419,0x6a85a101b5301b,0x681a7741a0681a,0x8e2260681a0681a,0x681a0681a0681a,0x681a7901a0681a,0x489eb4894c48a07,0x532685325c48a87,0xb0000b59425,0x941a7901a7b9ed,0x7bc1947419475d8,0x5241b526180968b,0x681a06a8d7c41b,0x6718a02c1a02c1a,0x2db36900b4740b,0x2c2502dc002d49,0x681a0681a0681a,0x7901a0681a0681a,0x5b41a0681a0681a,0x951d7b11d5251d,0x149095497091d]) n54_cfg n54_l6 n54_len6 rfl (by decide +kernel)
def n54_d7 : List (List Nat) := n54_d7_0
theorem n54_l7 : LevelN true n54_T 7 n54_d7 := n54_l7_0
def n54_x7 := toC16 n54_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len7 : 10 = n54_d7.length := by decide +kernel
def n54_d8_0 : List (List Nat) := [[w276,w362,w418,w449,w468]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_l8_0 : LevelN true n54_T 8 n54_d8_0 :=
  levelStep_fast (nl := 10) (nx := n54_x7) (hintWords 512 7 [0x2b559000680158,0x3600ae5940019,0x64355f00578015d,0x6ab61b0d592c61a,0x6c33620d5843560,0x6ece19b5866d419,0x3768]) n54_cfg n54_l7 n54_len7 rfl (by decide +kernel)
def n54_d8 : List (List Nat) := n54_d8_0
theorem n54_l8 : LevelN true n54_T 8 n54_d8 := n54_l8_0
def n54_x8 := toC16 n54_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_len8 : 1 = n54_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54_L : LowN true n54_R n54_T 9 :=
  lowSearch n54_B n54_l8 (by decide +kernel)

def n63_T : Nat := 0x13131f1fb380ff00
def n63_R : List Nat := [0,1,2,3,4,5]
def n63_E : List (Nat × Nat × Nat) := [(0,22,23),(1,21,23),(2,19,23),(3,0,8),(4,7,23),(5,0,32)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0xff00ff00ff00ff,9,[0,1,2,4,5],false) :=
  mkSlice (w := 0) n63_B n54_B n54_L (by decide +kernel)
def n63_Z : List SliceD := [(0xff00ff00ff00ff,9,[0,1,2,4,5],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n63_s0
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(0,1,3)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(0,[(1,0,4)]),(0,[(2,0,4)]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(1,1,4)]),(0,[(2,1,4)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(1,0,1)]),(0,[(1,0,2)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(0,0,4)]),(0,[(3,0,4)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(0,1,4)]),(0,[(3,1,4)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(0,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(0,[(3,3,4)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[],[8,10,11,13,14,15,23,24,25,31,32,34,35,36,49,52],[0,1,2,3,4,7,16,17,19,21,22,27,30,45,46,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [0x100,0x400,0x800,0x2000,0x4000,0x8000,0x800000,0x1000000,0x2000000,0x80000000,0x100000000,0x400000000,0x800000000,0x1000000000,0x2000000000000,0x10000000000000]
def n63_QM : List Nat := [1,2,4,8,16,0x80,0x10000,0x20000,0x80000,0x200000,0x400000,0x8000000,0x40000000,0x200000000000,0x400000000000,0x2000000000000000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 41 41 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d9_0 : List (List Nat) := [[w276,w362,w418,w449,w468,w492]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l9_0 : LevelN true n63_T 9 n63_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x441030d8000000,0x555186145641041,0x25c2086da1c7555,0x7cc31e2cb74a289,0x360082082555555,0x5624103cf84e38d,0x9524a48d1455555,0x5555555665144d3,0x5d75969d5555555,40]) n63_cfg (LevelN_nil true n63_T 8) rfl rfl (by decide +kernel)
def n63_d9 : List (List Nat) := n63_d9_0
theorem n63_l9 : LevelN true n63_T 9 n63_d9 := n63_l9_0
def n63_x9 := toC16 n63_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len9 : 1 = n63_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 10 :=
  lowSearch n63_B n63_l9 (by decide +kernel)


def raw : Nat := 1374476532294156032
def wit : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [2, 0]⟩, ⟨.not, [7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [14, 13]⟩, ⟨.and, [16, 15]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n63_T) (V := 12) (p0 := 8) (p1 := 26) (p2 := 31) (p3 := 63)
    (by decide +kernel) (by decide +kernel) n63_B n63_L h hlt

end PEqualNP.Outside.V_meta_127993__k12

theorem PEqualNP.Outside.V_meta_127993__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1374476532294156032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1374476532294156032 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127993__k12.upper, PEqualNP.Outside.V_meta_127993__k12.lower⟩
