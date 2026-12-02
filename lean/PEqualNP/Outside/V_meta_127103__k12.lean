import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127103__k12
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

def w0 : Nat := 0xcc000000cc

def w1 : Nat := 0xc0c00000c0c

def w2 : Nat := 0x444400004444

def w3 : Nat := 0xc0c00000c0c0

def w4 : Nat := 0xcccc0000cccc

def w5 : Nat := 0xf0f00000f0f0

def w6 : Nat := 0xf0fc0000f0fc

def w7 : Nat := 0xffaa0000ffaa

def w8 : Nat := 0xffae0000ffae

def w9 : Nat := 0xc000c000c000c

def w10 : Nat := 0x44004400440044

def w11 : Nat := 0x44cccc0044cccc

def w12 : Nat := 0x55000000550000

def w13 : Nat := 0x55005000550050

def w14 : Nat := 0x55f0f00055f0f0

def w15 : Nat := 0x55ffaa0055ffaa

def w16 : Nat := 0x8800cc008800cc

def w17 : Nat := 0xaa00aa00aa00aa

def w18 : Nat := 0xaa00ee00aa00ee

def w19 : Nat := 0xaac0ea00aac0ea

def w20 : Nat := 0xaaf0fa00aaf0fa

def w21 : Nat := 0xae00ae00ae00ae

def w22 : Nat := 0xc800c800c800c8

def w23 : Nat := 0xcc000000cc0000

def w24 : Nat := 0xcc000c00cc000c

def w25 : Nat := 0xcc008800cc0088

def w26 : Nat := 0xcc00c000cc00c0

def w27 : Nat := 0xcc00cc00cc00cc

def w28 : Nat := 0xee00aa00ee00aa

def w29 : Nat := 0xf000f000f000f0

def w30 : Nat := 0xfa00fa00fa00fa

def w31 : Nat := 0xfc00f000fc00f0

def w32 : Nat := 0xff000000ff0000

def w33 : Nat := 0xff000c00ff000c

def w34 : Nat := 0xff00aa00ff00aa

def w35 : Nat := 0xff00f000ff00f0

def w36 : Nat := 0x404040404040404

def w37 : Nat := 0x8080c0c08080c0c

def w38 : Nat := 0xa0a0a0a0a0a0a0a

def w39 : Nat := 0xa0a0e0e0a0a0e0e

def w40 : Nat := 0xc000c0c0c000c0c

def w41 : Nat := 0xc0c0c0c0c0c0c0c

def w42 : Nat := 0xc400c400c400c40

def w43 : Nat := 0xc5d0c0c0c5d0c0c

def w44 : Nat := 0xcff0c0c0cff0c0c

def w45 : Nat := 0xcff0cae0cff0cae

def w46 : Nat := 0xf000f0c0f000f0c

def w47 : Nat := 0xf040f040f040f04

def w48 : Nat := 0xf0a0f0a0f0a0f0a

def w49 : Nat := 0xf0a0f0e0f0a0f0e

def w50 : Nat := 0xf0f00000f0f0000

def w51 : Nat := 0x2222222222222222

def w52 : Nat := 0x22222a2a22222a2a

def w53 : Nat := 0x2222a2a22222a2a2

def w54 : Nat := 0x22aa2aaa22aa2aaa

def w55 : Nat := 0x22aaa2aa22aaa2aa

def w56 : Nat := 0x3030303030303030

def w57 : Nat := 0x3030f0f03030f0f0

def w58 : Nat := 0x3232fafa3232fafa

def w59 : Nat := 0x33003f0033003f00

def w60 : Nat := 0x3300f3003300f300

def w61 : Nat := 0x3322332233223322

def w62 : Nat := 0x3322f3f23322f3f2

def w63 : Nat := 0x3322ffaa3322ffaa

def w64 : Nat := 0x3330fff03330fff0

def w65 : Nat := 0x3333f0f03333f0f0

def w66 : Nat := 0x33aa33aa33aa33aa

def w67 : Nat := 0x4400444444004444

def w68 : Nat := 0x4440444044404440

def w69 : Nat := 0x4444000044440000

def w70 : Nat := 0x4444040444440404

def w71 : Nat := 0x4444404044444040

def w72 : Nat := 0x4444440044444400

def w73 : Nat := 0x4444444444444444

def w74 : Nat := 0x44ff444444ff4444

def w75 : Nat := 0x5454505054545050

def w76 : Nat := 0x5500550055005500

def w77 : Nat := 0x5500554455005544

def w78 : Nat := 0x5500ddcc5500ddcc

def w79 : Nat := 0x5504550455045504

def w80 : Nat := 0x5544550055445500

def w81 : Nat := 0x5550555055505550

def w82 : Nat := 0x5555000055550000

def w83 : Nat := 0x5555040455550404

def w84 : Nat := 0x5555505055555050

def w85 : Nat := 0x5555550055555500

def w86 : Nat := 0x55dd00cc55dd00cc

def w87 : Nat := 0x5d5d0c0c5d5d0c0c

def w88 : Nat := 0x77007f0077007f00

def w89 : Nat := 0x8080c0c08080c0c0

def w90 : Nat := 0x8888080888880808

def w91 : Nat := 0x8888808088888080

def w92 : Nat := 0x888888cc888888cc

def w93 : Nat := 0x88888c8c88888c8c

def w94 : Nat := 0x8888cccc8888cccc

def w95 : Nat := 0x888c888c888c888c

def w96 : Nat := 0x88aa08aa88aa08aa

def w97 : Nat := 0x88aa80aa88aa80aa

def w98 : Nat := 0x88cc888888cc8888

def w99 : Nat := 0xa0a0a0a0a0a0a0a0

def w100 : Nat := 0xa2a2a2a2a2a2a2a2

def w101 : Nat := 0xa8a8a8a8a8a8a8a8

def w102 : Nat := 0xaa00aa00aa00aa00

def w103 : Nat := 0xaa00eeccaa00eecc

def w104 : Nat := 0xaaa0fff0aaa0fff0

def w105 : Nat := 0xaaaaaaaaaaaaaaaa

def w106 : Nat := 0xaaaaeeeeaaaaeeee

def w107 : Nat := 0xaaeeaaeeaaeeaaee

def w108 : Nat := 0xaaffaaaaaaffaaaa

def w109 : Nat := 0xaaffaafaaaffaafa

def w110 : Nat := 0xaeaeaeaeaeaeaeae

def w111 : Nat := 0xbbaabfaabbaabfaa

def w112 : Nat := 0xbbaafbaabbaafbaa

def w113 : Nat := 0xbbb0bbb0bbb0bbb0

def w114 : Nat := 0xbbbb0000bbbb0000

def w115 : Nat := 0xbbbb4444bbbb4444

def w116 : Nat := 0xbbbbb0b0bbbbb0b0

def w117 : Nat := 0xbbbbbb00bbbbbb00

def w118 : Nat := 0xc000c0c0c000c0c0

def w119 : Nat := 0xc0c0c0c0c0c0c0c0

def w120 : Nat := 0xc0c4c0c0c0c4c0c0

def w121 : Nat := 0xc0c4c0c4c0c4c0c4

def w122 : Nat := 0xc0ccc0c0c0ccc0c0

def w123 : Nat := 0xc0d5c0c0c0d5c0c0

def w124 : Nat := 0xc0ffc0c0c0ffc0c0

def w125 : Nat := 0xc4c4c0c0c4c4c0c0

def w126 : Nat := 0xc8c8c8c8c8c8c8c8

def w127 : Nat := 0xcc000c00cc000c00

def w128 : Nat := 0xcc000c0ccc000c0c

def w129 : Nat := 0xcc00c000cc00c000

def w130 : Nat := 0xcc00cc00cc00cc00

def w131 : Nat := 0xcc00cc0ccc00cc0c

def w132 : Nat := 0xcc00cc44cc00cc44

def w133 : Nat := 0xcc00cccccc00cccc

def w134 : Nat := 0xcc04cc04cc04cc04

def w135 : Nat := 0xcc44cc00cc44cc00

def w136 : Nat := 0xcc44cc44cc44cc44

def w137 : Nat := 0xcc88cc88cc88cc88

def w138 : Nat := 0xcc88cccccc88cccc

def w139 : Nat := 0xccc0ccc0ccc0ccc0

def w140 : Nat := 0xccc8c0c0ccc8c0c0

def w141 : Nat := 0xccc8ccc8ccc8ccc8

def w142 : Nat := 0xcccc0000cccc0000

def w143 : Nat := 0xcccc0044cccc0044

def w144 : Nat := 0xcccc0c00cccc0c00

def w145 : Nat := 0xcccc0c0ccccc0c0c

def w146 : Nat := 0xcccc8888cccc8888

def w147 : Nat := 0xccccc0c0ccccc0c0

def w148 : Nat := 0xcccccc00cccccc00

def w149 : Nat := 0xcccccc88cccccc88

def w150 : Nat := 0xcccccccccccccccc

def w151 : Nat := 0xccddcc00ccddcc00

def w152 : Nat := 0xcececececececece

def w153 : Nat := 0xd5d5c0c0d5d5c0c0

def w154 : Nat := 0xdd005d00dd005d00

def w155 : Nat := 0xddccddccddccddcc

def w156 : Nat := 0xeeaaaeaaeeaaaeaa

def w157 : Nat := 0xeeaaeaaaeeaaeaaa

def w158 : Nat := 0xeeaaeeeeeeaaeeee

def w159 : Nat := 0xeeeaeeeaeeeaeeea

def w160 : Nat := 0xeeee0e0eeeee0e0e

def w161 : Nat := 0xeeeeaaaaeeeeaaaa

def w162 : Nat := 0xeeeeaeaeeeeeaeae

def w163 : Nat := 0xeeeeeaeaeeeeeaea

def w164 : Nat := 0xeeeeee00eeeeee00

def w165 : Nat := 0xeeeeeeaaeeeeeeaa

def w166 : Nat := 0xeeeeeeeeeeeeeeee

def w167 : Nat := 0xf040f040f040f040

def w168 : Nat := 0xf050f050f050f050

def w169 : Nat := 0xf0a0f0a0f0a0f0a0

def w170 : Nat := 0xf0f0f0f0f0f0f0f0

def w171 : Nat := 0xf0f5f0f0f0f5f0f0

def w172 : Nat := 0xf0faf0faf0faf0fa

def w173 : Nat := 0xf0fc0000f0fc0000

def w174 : Nat := 0xf0fcf0f0f0fcf0f0

def w175 : Nat := 0xf0fcf0fcf0fcf0fc

def w176 : Nat := 0xf0fff0f0f0fff0f0

def w177 : Nat := 0xf0fff0faf0fff0fa

def w178 : Nat := 0xf3a2f3a2f3a2f3a2

def w179 : Nat := 0xf3f30000f3f30000

def w180 : Nat := 0xf3f3a2a2f3f3a2a2

def w181 : Nat := 0xf3f3f300f3f3f300

def w182 : Nat := 0xf4f4f0f0f4f4f0f0

def w183 : Nat := 0xf4f4f4f4f4f4f4f4

def w184 : Nat := 0xf5f5f0f0f5f5f0f0

def w185 : Nat := 0xfa00fafafa00fafa

def w186 : Nat := 0xfa32fa32fa32fa32

def w187 : Nat := 0xfafafafafafafafa

def w188 : Nat := 0xfbfbaaaafbfbaaaa

def w189 : Nat := 0xfbfbf0f0fbfbf0f0

def w190 : Nat := 0xfcfcf0f0fcfcf0f0

def w191 : Nat := 0xfcfcfcfcfcfcfcfc

def w192 : Nat := 0xff00ff00ff00ff00

def w193 : Nat := 0xff00ff0cff00ff0c

def w194 : Nat := 0xff00ff44ff00ff44

def w195 : Nat := 0xff00ffccff00ffcc

def w196 : Nat := 0xff0cff0cff0cff0c

def w197 : Nat := 0xff22ffa2ff22ffa2

def w198 : Nat := 0xff330000ff330000

def w199 : Nat := 0xff3300ccff3300cc

def w200 : Nat := 0xff33aa22ff33aa22

def w201 : Nat := 0xff33f030ff33f030

def w202 : Nat := 0xff440f04ff440f04

def w203 : Nat := 0xff44f040ff44f040

def w204 : Nat := 0xff44ff44ff44ff44

def w205 : Nat := 0xff55ff00ff55ff00

def w206 : Nat := 0xff55ff50ff55ff50

def w207 : Nat := 0xff88ff80ff88ff80

def w208 : Nat := 0xff88ffccff88ffcc

def w209 : Nat := 0xffaa0000ffaa0000

def w210 : Nat := 0xffaa3322ffaa3322

def w211 : Nat := 0xffaa3f2affaa3f2a

def w212 : Nat := 0xffaaf0a0ffaaf0a0

def w213 : Nat := 0xffaaffaaffaaffaa

def w214 : Nat := 0xffaaffeaffaaffea

def w215 : Nat := 0xffaaffeeffaaffee

def w216 : Nat := 0xffae0000ffae0000

def w217 : Nat := 0xffae0c0cffae0c0c

def w218 : Nat := 0xffaeffaeffaeffae

def w219 : Nat := 0xffc8ffc8ffc8ffc8

def w220 : Nat := 0xffccff00ffccff00

def w221 : Nat := 0xffccff0cffccff0c

def w222 : Nat := 0xffccff88ffccff88

def w223 : Nat := 0xffccffc0ffccffc0

def w224 : Nat := 0xffccffccffccffcc

def w225 : Nat := 0xffccfff0ffccfff0

def w226 : Nat := 0xffeac0c0ffeac0c0

def w227 : Nat := 0xffee0f0effee0f0e

def w228 : Nat := 0xffeeffaaffeeffaa

def w229 : Nat := 0xffeeffeeffeeffee

def w230 : Nat := 0xfff0fff0fff0fff0

def w231 : Nat := 0xfff3f0f0fff3f0f0

def w232 : Nat := 0xfff3ff00fff3ff00

def w233 : Nat := 0xfffaf0f0fffaf0f0

def w234 : Nat := 0xfffaf3f2fffaf3f2

def w235 : Nat := 0xfffafffafffafffa

def w236 : Nat := 0xffff0000ffff0000

def w237 : Nat := 0xffff00ccffff00cc

def w238 : Nat := 0xffff0c0cffff0c0c

def w239 : Nat := 0xffff4444ffff4444

def w240 : Nat := 0xffffaaaaffffaaaa

def w241 : Nat := 0xffffc0c0ffffc0c0

def w242 : Nat := 0xfffff0f0fffff0f0

def w243 : Nat := 0xffffff00ffffff00

def w244 : Nat := 0xffffffaaffffffaa

def w245 : Nat := 0xffffffff00000000

def n4_T : Nat := 0xd8d8d8d8d8d8d8d8
def n4_R : List Nat := [0,1,2]
def n4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[],[3,4,6,7],[0,1,2,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t :=
  mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [8,16,64,0x80]
def n4_QM : List Nat := [1,2,4,32]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 15 4 4 16 0x1111 0xffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_d2_0 : List (List Nat) := [[w105,w150,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l2_0 : LevelN true n4_T 2 n4_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n4_cfg (LevelN_nil true n4_T 1) rfl rfl (by decide +kernel)
def n4_d2 : List (List Nat) := n4_d2_0
theorem n4_l2 : LevelN true n4_T 2 n4_d2 := n4_l2_0
def n4_x2 := toC16 n4_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_len2 : 1 = n4_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 3 :=
  lowSearch n4_B n4_l2 (by decide +kernel)

def n7_T : Nat := 0x3a3a3a3a3a3a3a3a
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := []
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by simp [n7_Z]
def n7_C : List (Nat × List (Nat × Nat × Nat)) := []
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[],[1,3,4,5],[0,2,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t :=
  mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [2,8,16,32]
def n7_QM : List Nat := [1,4,64,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 0 0 15 4 4 16 0x1111 0xffff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_d2_0 : List (List Nat) := [[w105,w150,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l2_0 : LevelN true n7_T 2 n7_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n7_cfg (LevelN_nil true n7_T 1) rfl rfl (by decide +kernel)
def n7_d2 : List (List Nat) := n7_d2_0
theorem n7_l2 : LevelN true n7_T 2 n7_d2 := n7_l2_0
def n7_x2 := toC16 n7_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_len2 : 1 = n7_d2.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 3 :=
  lowSearch n7_B n7_l2 (by decide +kernel)

def n10_T : Nat := 0xf3eaf3eaf3eaf3ea
def n10_R : List Nat := [0,1,2,3]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s0 : SliceProp true n10_R n10_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n10_B n4_B n4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_s1 : SliceProp true n10_R n10_T (0xf0f,3,[0,1,3],false) :=
  mkSlice (w := 0) n10_B n7_B n7_L (by decide +kernel)
def n10_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl
  · exact n10_s0
  · exact n10_s1
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[1,3,5,6,7,8,9,12,13,14,15],[0,2,4,10,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t :=
  mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x1000,0x2000,0x4000,0x8000]
def n10_QM : List Nat := [1,4,16,0x400,0x800]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 2 2 31 11 5 32 0x4210842108421 0x7fffffffffffff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_d3_0 : List (List Nat) := [[w150,w170,w192,w213],[w41,w105,w150,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
def n10_x3 := toC16 n10_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len3 : 2 = n10_d3.length := by decide +kernel
def n10_d4_0 : List (List Nat) := [[w105,w150,w170,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l4_0 : LevelN true n10_T 4 n10_d4_0 :=
  levelStep_fast (nl := 2) (nx := n10_x3) (hintWords 4 32 [0xd2]) n10_cfg n10_l3 n10_len3 rfl (by decide +kernel)
def n10_d4 : List (List Nat) := n10_d4_0
theorem n10_l4 : LevelN true n10_T 4 n10_d4 := n10_l4_0
def n10_x4 := toC16 n10_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_len4 : 1 = n10_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 5 :=
  lowSearch n10_B n10_l4 (by decide +kernel)

def n12_T : Nat := 0x6464646464646464
def n12_R : List Nat := [0,1,2]
def n12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,1,5)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := []
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by simp [n12_Z]
def n12_C : List (Nat × List (Nat × Nat × Nat)) := []
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[2,5,6],[0,1,3,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t :=
  mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [4,32,64]
def n12_QM : List Nat := [1,2,8,16,0x80]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 0 0 31 3 5 32 0x421 0x7fff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_d1_0 : List (List Nat) := [[w105,w152],[w101,w150]]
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
def n12_d2_0 : List (List Nat) := [[w99,w105,w150],[w38,w105,w150],[w105,w150,w191],[w56,w105,w150]]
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
def n12_d3_0 : List (List Nat) := [[w105,w150,w170]]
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

def n17_T : Nat := 0x6e6e6e6e6e6e6e6e
def n17_R : List Nat := [0,1,2]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t :=
  mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,4,8,32,64]
def n17_QM : List Nat := [1,16,0x80]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 7 5 3 8 0x1249 0x7fff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_d1_0 : List (List Nat) := [[w100,w150]]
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
def n17_d2_0 : List (List Nat) := [[w99,w105,w150],[w38,w105,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l2_0 : LevelN true n17_T 2 n17_d2_0 :=
  levelStep_fast (nl := 1) (nx := n17_x1) (hintWords 2 64 [1]) n17_cfg n17_l1 n17_len1 rfl (by decide +kernel)
def n17_d2 : List (List Nat) := n17_d2_0
theorem n17_l2 : LevelN true n17_T 2 n17_d2 := n17_l2_0
def n17_x2 := toC16 n17_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_len2 : 2 = n17_d2.length := by decide +kernel
def n17_d3_0 : List (List Nat) := [[w105,w150,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 :=
  levelStep_fast (nl := 2) (nx := n17_x2) (hintWords 4 32 [0xe4]) n17_cfg n17_l2 n17_len2 rfl (by decide +kernel)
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

def n23_T : Nat := 0x5ad85ad85ad85ad8
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s0 : SliceProp true n23_R n23_T (0xaaaa,3,[1,2,3],false) :=
  mkSlice (w := 1) n23_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s1 : SliceProp true n23_R n23_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n23_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s2 : SliceProp true n23_R n23_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n23_B n17_B n17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_s3 : SliceProp true n23_R n23_T (0xff,3,[0,1,2],false) :=
  mkSlice (w := 0) n23_B n4_B n4_L (by decide +kernel)
def n23_Z : List SliceD := [(0xaaaa,3,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xff,3,[0,1,2],false)]
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact n23_s0
  · exact n23_s1
  · exact n23_s2
  · exact n23_s3
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(1,[(0,0,2)]),(1,[(2,0,2)]),(2,[]),(0,[]),(3,[]),(2,[(0,0,2)]),(1,[(2,0,2),(1,1,3)]),(2,[(2,0,2),(2,1,3)]),(2,[(2,0,2)]),(1,[(1,1,2)]),(2,[(2,1,2)])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[3,4,6,7,9,11,12,14],[0,1,2,5,8,10,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t :=
  mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,16,64,0x80,0x200,0x800,0x1000,0x4000]
def n23_QM : List Nat := [1,2,4,32,0x100,0x400,0x2000,0x8000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 12 12 255 8 8 256 0x101010101010101 0xffffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_d3_0 : List (List Nat) := [[w105,w150,w172,w192],[w105,w150,w168,w192],[w17,w105,w150,w172],[w17,w105,w150,w168]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l3_0 : LevelN true n23_T 3 n23_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 16 16 [0x8787]) n23_cfg (LevelN_nil true n23_T 2) rfl rfl (by decide +kernel)
def n23_d3 : List (List Nat) := n23_d3_0
theorem n23_l3 : LevelN true n23_T 3 n23_d3 := n23_l3_0
def n23_x3 := toC16 n23_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len3 : 4 = n23_d3.length := by decide +kernel
def n23_d4_0 : List (List Nat) := [[w99,w105,w150,w170,w192],[w38,w105,w150,w170,w192],[w102,w105,w150,w170],[w17,w105,w150,w170,w192],[w17,w105,w150,w170],[w105,w150,w170,w192,w230],[w29,w105,w150,w170,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 :=
  levelStep_fast (nl := 4) (nx := n23_x3) (hintWords 16 16 [0x215295dc30611625,0xba92fe9]) n23_cfg n23_l3 n23_len3 rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len4 : 7 = n23_d4.length := by decide +kernel
def n23_d5_0 : List (List Nat) := [[w105,w150,w170,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_0 : LevelN true n23_T 5 n23_d5_0 :=
  levelStep_fast (nl := 7) (nx := n23_x4) (hintWords 32 12 [0x7148d2300300000,0xc0000000241e4,0xb289400]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5 : List (List Nat) := n23_d5_0
theorem n23_l5 : LevelN true n23_T 5 n23_d5 := n23_l5_0
def n23_x5 := toC16 n23_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_len5 : 1 = n23_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 6 :=
  lowSearch n23_B n23_l5 (by decide +kernel)

def n38_T : Nat := 0x1212121212121212
def n38_R : List Nat := [0,1,2]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := []
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by simp [n38_Z]
def n38_C : List (Nat × List (Nat × Nat × Nat)) := []
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[],[1,0,1]],[1,4],[0,2,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t :=
  mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,16]
def n38_QM : List Nat := [1,4,8,32,64,0x80]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 0 0 63 2 6 64 65 0xfff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_d1_0 : List (List Nat) := [[w166,w191],[w51,w56]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l1_0 : LevelN true n38_T 1 n38_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n38_cfg (LevelN_nil true n38_T 0) rfl rfl (by decide +kernel)
def n38_d1 : List (List Nat) := n38_d1_0
theorem n38_l1 : LevelN true n38_T 1 n38_d1 := n38_l1_0
def n38_x1 := toC16 n38_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len1 : 2 = n38_d1.length := by decide +kernel
def n38_d2_0 : List (List Nat) := [[w105,w150,w191],[w51,w150,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l2_0 : LevelN true n38_T 2 n38_d2_0 :=
  levelStep_fast (nl := 2) (nx := n38_x1) (hintWords 2 64 [2]) n38_cfg n38_l1 n38_len1 rfl (by decide +kernel)
def n38_d2 : List (List Nat) := n38_d2_0
theorem n38_l2 : LevelN true n38_T 2 n38_d2 := n38_l2_0
def n38_x2 := toC16 n38_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_len2 : 2 = n38_d2.length := by decide +kernel
def n38_d3_0 : List (List Nat) := [[w105,w150,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l3_0 : LevelN true n38_T 3 n38_d3_0 :=
  levelStep_fast (nl := 2) (nx := n38_x2) (hintWords 4 32 [0xc6]) n38_cfg n38_l2 n38_len2 rfl (by decide +kernel)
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

def n44_T : Nat := 0x5e5e5e5e5e5e5e5e
def n44_R : List Nat := [0,1,2]
def n44_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_B : baseOK n44_T n44_R n44_E = true := by decide +kernel
def n44_Z : List SliceD := []
theorem n44_Z_ok : ∀ s ∈ n44_Z, SliceProp true n44_R n44_T s := by simp [n44_Z]
def n44_C : List (Nat × List (Nat × Nat × Nat)) := []
def n44_t : Tabs := (n44_C.map (mkCut true n44_Z),[],[[],[1,0,1]],[1,2,3,4,6],[0,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_tp : TabsP true n44_R n44_T n44_t :=
  mkTabsP (cutsGood n44_Z_ok (by decide +kernel)) (by decide +kernel)
def n44_PM : List Nat := [2,4,8,16,64]
def n44_QM : List Nat := [1,32,0x80]
def n44_C16 := toC16 n44_t.cuts
def n44_K16 := toC16 (n44_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_cfg : DagCfg true n44_R n44_T n44_E n44_t 0 0 7 5 3 8 0x1249 0x7fff n44_PM n44_QM n44_C16 n44_K16 := mkDagCfg n44_B n44_tp (by decide +kernel)
def n44_d1_0 : List (List Nat) := [[w105,w183]]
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
def n44_d2_0 : List (List Nat) := [[w105,w166,w170],[w41,w105,w170]]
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
def n44_d3_0 : List (List Nat) := [[w105,w150,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44_l3_0 : LevelN true n44_T 3 n44_d3_0 :=
  levelStep_fast (nl := 2) (nx := n44_x2) (hintWords 4 32 [0x6c]) n44_cfg n44_l2 n44_len2 rfl (by decide +kernel)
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

def n46_T : Nat := 0x5ce05ce05ce05ce
def n46_R : List Nat := [0,1,2,3]
def n46_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_B : baseOK n46_T n46_R n46_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s0 : SliceProp true n46_R n46_T (0x5555,3,[1,2,3],false) :=
  mkSlice (w := 0) n46_B n7_B n7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s1 : SliceProp true n46_R n46_T (0x3333,4,[0,2,3],false) :=
  mkSlice (w := 0) n46_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_s2 : SliceProp true n46_R n46_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n46_B n44_B n44_L (by decide +kernel)
def n46_Z : List SliceD := [(0x5555,3,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n46_Z_ok : ∀ s ∈ n46_Z, SliceProp true n46_R n46_T s := by
  simp only [n46_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n46_s0
  · exact n46_s1
  · exact n46_s2
def n46_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(0,[]),(2,[(1,1,2)])]
def n46_t : Tabs := (n46_C.map (mkCut true n46_Z),[],[[]],[1,2,3,6,7,8,10],[0,4,5,9,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_tp : TabsP true n46_R n46_T n46_t :=
  mkTabsP (cutsGood n46_Z_ok (by decide +kernel)) (by decide +kernel)
def n46_PM : List Nat := [2,4,8,64,0x80,0x100,0x400]
def n46_QM : List Nat := [1,16,32,0x200,0x800,0x1000,0x2000,0x4000,0x8000]
def n46_C16 := toC16 n46_t.cuts
def n46_K16 := toC16 (n46_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_cfg : DagCfg true n46_R n46_T n46_E n46_t 4 4 511 7 9 512 0x40201008040201 0x7fffffffffffffff n46_PM n46_QM n46_C16 n46_K16 := mkDagCfg n46_B n46_tp (by decide +kernel)
def n46_d3_0 : List (List Nat) := [[w48,w105,w150,w192],[w105,w155,w170,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l3_0 : LevelN true n46_T 3 n46_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n46_cfg (LevelN_nil true n46_T 2) rfl rfl (by decide +kernel)
def n46_d3 : List (List Nat) := n46_d3_0
theorem n46_l3 : LevelN true n46_T 3 n46_d3 := n46_l3_0
def n46_x3 := toC16 n46_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len3 : 2 = n46_d3.length := by decide +kernel
def n46_d4_0 : List (List Nat) := [[w105,w150,w170,w192,w213],[w76,w105,w150,w170,w192],[w105,w170,w192,w224]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l4_0 : LevelN true n46_T 4 n46_d4_0 :=
  levelStep_fast (nl := 2) (nx := n46_x3) (hintWords 8 21 [0x1b161]) n46_cfg n46_l3 n46_len3 rfl (by decide +kernel)
def n46_d4 : List (List Nat) := n46_d4_0
theorem n46_l4 : LevelN true n46_T 4 n46_d4 := n46_l4_0
def n46_x4 := toC16 n46_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len4 : 3 = n46_d4.length := by decide +kernel
def n46_d5_0 : List (List Nat) := [[w105,w150,w170,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_l5_0 : LevelN true n46_T 5 n46_d5_0 :=
  levelStep_fast (nl := 3) (nx := n46_x4) (hintWords 8 21 [0x600002a889249000,0x49200]) n46_cfg n46_l4 n46_len4 rfl (by decide +kernel)
def n46_d5 : List (List Nat) := n46_d5_0
theorem n46_l5 : LevelN true n46_T 5 n46_d5 := n46_l5_0
def n46_x5 := toC16 n46_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_len5 : 1 = n46_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46_L : LowN true n46_R n46_T 6 :=
  lowSearch n46_B n46_l5 (by decide +kernel)

def n50_T : Nat := 0x6a6a6a6a6a6a6a6a
def n50_R : List Nat := [0,1,2]
def n50_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_B : baseOK n50_T n50_R n50_E = true := by decide +kernel
def n50_Z : List SliceD := []
theorem n50_Z_ok : ∀ s ∈ n50_Z, SliceProp true n50_R n50_T s := by simp [n50_Z]
def n50_C : List (Nat × List (Nat × Nat × Nat)) := []
def n50_t : Tabs := (n50_C.map (mkCut true n50_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_tp : TabsP true n50_R n50_T n50_t :=
  mkTabsP (cutsGood n50_Z_ok (by decide +kernel)) (by decide +kernel)
def n50_PM : List Nat := [2,8,32,64]
def n50_QM : List Nat := [1,4,16,0x80]
def n50_C16 := toC16 n50_t.cuts
def n50_K16 := toC16 (n50_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_cfg : DagCfg true n50_R n50_T n50_E n50_t 0 0 15 4 4 16 0x1111 0xffff n50_PM n50_QM n50_C16 n50_K16 := mkDagCfg n50_B n50_tp (by decide +kernel)
def n50_d1_0 : List (List Nat) := [[w105,w119]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l1_0 : LevelN true n50_T 1 n50_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n50_cfg (LevelN_nil true n50_T 0) rfl rfl (by decide +kernel)
def n50_d1 : List (List Nat) := n50_d1_0
theorem n50_l1 : LevelN true n50_T 1 n50_d1 := n50_l1_0
def n50_x1 := toC16 n50_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len1 : 1 = n50_d1.length := by decide +kernel
def n50_d2_0 : List (List Nat) := [[w105,w119,w150],[w105,w119],[w41,w105,w150]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l2_0 : LevelN true n50_T 2 n50_d2_0 :=
  levelStep_fast (nl := 1) (nx := n50_x1) (hintWords 2 64 [0]) n50_cfg n50_l1 n50_len1 rfl (by decide +kernel)
def n50_d2 : List (List Nat) := n50_d2_0
theorem n50_l2 : LevelN true n50_T 2 n50_d2 := n50_l2_0
def n50_x2 := toC16 n50_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len2 : 3 = n50_d2.length := by decide +kernel
def n50_d3_0 : List (List Nat) := [[w105,w150,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_l3_0 : LevelN true n50_T 3 n50_d3_0 :=
  levelStep_fast (nl := 3) (nx := n50_x2) (hintWords 8 21 [0x5458]) n50_cfg n50_l2 n50_len2 rfl (by decide +kernel)
def n50_d3 : List (List Nat) := n50_d3_0
theorem n50_l3 : LevelN true n50_T 3 n50_d3 := n50_l3_0
def n50_x3 := toC16 n50_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_len3 : 1 = n50_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50_L : LowN true n50_R n50_T 4 :=
  lowSearch n50_B n50_l3 (by decide +kernel)

def n52_T : Nat := 0x3636363636363636
def n52_R : List Nat := [0,1,2]
def n52_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_B : baseOK n52_T n52_R n52_E = true := by decide +kernel
def n52_Z : List SliceD := []
theorem n52_Z_ok : ∀ s ∈ n52_Z, SliceProp true n52_R n52_T s := by simp [n52_Z]
def n52_C : List (Nat × List (Nat × Nat × Nat)) := []
def n52_t : Tabs := (n52_C.map (mkCut true n52_Z),[],[[],[1,0,1]],[1,2,4,5],[0,3,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_tp : TabsP true n52_R n52_T n52_t :=
  mkTabsP (cutsGood n52_Z_ok (by decide +kernel)) (by decide +kernel)
def n52_PM : List Nat := [2,4,16,32]
def n52_QM : List Nat := [1,8,64,0x80]
def n52_C16 := toC16 n52_t.cuts
def n52_K16 := toC16 (n52_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_cfg : DagCfg true n52_R n52_T n52_E n52_t 0 0 15 4 4 16 0x1111 0xffff n52_PM n52_QM n52_C16 n52_K16 := mkDagCfg n52_B n52_tp (by decide +kernel)
def n52_d1_0 : List (List Nat) := [[w150,w187]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l1_0 : LevelN true n52_T 1 n52_d1_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 2 64 []) n52_cfg (LevelN_nil true n52_T 0) rfl rfl (by decide +kernel)
def n52_d1 : List (List Nat) := n52_d1_0
theorem n52_l1 : LevelN true n52_T 1 n52_d1 := n52_l1_0
def n52_x1 := toC16 n52_d1
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len1 : 1 = n52_d1.length := by decide +kernel
def n52_d2_0 : List (List Nat) := [[w105,w150,w187],[w150,w187],[w38,w150,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l2_0 : LevelN true n52_T 2 n52_d2_0 :=
  levelStep_fast (nl := 1) (nx := n52_x1) (hintWords 2 64 [0]) n52_cfg n52_l1 n52_len1 rfl (by decide +kernel)
def n52_d2 : List (List Nat) := n52_d2_0
theorem n52_l2 : LevelN true n52_T 2 n52_d2 := n52_l2_0
def n52_x2 := toC16 n52_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len2 : 3 = n52_d2.length := by decide +kernel
def n52_d3_0 : List (List Nat) := [[w105,w150,w170]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_l3_0 : LevelN true n52_T 3 n52_d3_0 :=
  levelStep_fast (nl := 3) (nx := n52_x2) (hintWords 8 21 [0x5458]) n52_cfg n52_l2 n52_len2 rfl (by decide +kernel)
def n52_d3 : List (List Nat) := n52_d3_0
theorem n52_l3 : LevelN true n52_T 3 n52_d3 := n52_l3_0
def n52_x3 := toC16 n52_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_len3 : 1 = n52_d3.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52_L : LowN true n52_R n52_T 4 :=
  lowSearch n52_B n52_l3 (by decide +kernel)

def n53_T : Nat := 0x363a363a363a363a
def n53_R : List Nat := [0,1,2,3]
def n53_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_B : baseOK n53_T n53_R n53_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s0 : SliceProp true n53_R n53_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n53_B n12_B n12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s1 : SliceProp true n53_R n53_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n53_B n38_B n38_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_s2 : SliceProp true n53_R n53_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n53_B n50_B n50_L (by decide +kernel)
def n53_Z : List SliceD := [(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
theorem n53_Z_ok : ∀ s ∈ n53_Z, SliceProp true n53_R n53_T s := by
  simp only [n53_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n53_s0
  · exact n53_s1
  · exact n53_s2
def n53_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def n53_t : Tabs := (n53_C.map (mkCut true n53_Z),[],[],[1,3,4,5,9,10,12,13],[0,2,6,7,8,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_tp : TabsP true n53_R n53_T n53_t :=
  mkTabsP (cutsGood n53_Z_ok (by decide +kernel)) (by decide +kernel)
def n53_PM : List Nat := [2,8,16,32,0x200,0x400,0x1000,0x2000]
def n53_QM : List Nat := [1,4,64,0x80,0x100,0x800,0x4000,0x8000]
def n53_C16 := toC16 n53_t.cuts
def n53_K16 := toC16 (n53_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_cfg : DagCfg true n53_R n53_T n53_E n53_t 3 3 255 8 8 256 0x101010101010101 0xffffffffffffffff n53_PM n53_QM n53_C16 n53_K16 := mkDagCfg n53_B n53_tp (by decide +kernel)
def n53_d5_0 : List (List Nat) := [[w105,w150,w170,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_l5_0 : LevelN true n53_T 5 n53_d5_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x555aaaaa0001000]) n53_cfg (LevelN_nil true n53_T 4) rfl rfl (by decide +kernel)
def n53_d5 : List (List Nat) := n53_d5_0
theorem n53_l5 : LevelN true n53_T 5 n53_d5 := n53_l5_0
def n53_x5 := toC16 n53_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_len5 : 1 = n53_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53_L : LowN true n53_R n53_T 6 :=
  lowSearch n53_B n53_l5 (by decide +kernel)

def n58_T : Nat := 0x36fe36fe36fe36fe
def n58_R : List Nat := [0,1,2,3]
def n58_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_B : baseOK n58_T n58_R n58_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_s0 : SliceProp true n58_R n58_T (0x5555,4,[1,2,3],false) :=
  mkSlice (w := 0) n58_B n17_B n17_L (by decide +kernel)
def n58_Z : List SliceD := [(0x5555,4,[1,2,3],false)]
theorem n58_Z_ok : ∀ s ∈ n58_Z, SliceProp true n58_R n58_T s := by
  simp only [n58_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n58_s0
def n58_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,2)]),(0,[(2,0,2)])]
def n58_t : Tabs := (n58_C.map (mkCut true n58_Z),[],[],[1,2,3,4,5,6,7,9,10,12,13],[0,8,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_tp : TabsP true n58_R n58_T n58_t :=
  mkTabsP (cutsGood n58_Z_ok (by decide +kernel)) (by decide +kernel)
def n58_PM : List Nat := [2,4,8,16,32,64,0x80,0x200,0x400,0x1000,0x2000]
def n58_QM : List Nat := [1,0x100,0x800,0x4000,0x8000]
def n58_C16 := toC16 n58_t.cuts
def n58_K16 := toC16 (n58_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_cfg : DagCfg true n58_R n58_T n58_E n58_t 3 3 31 11 5 32 0x4210842108421 0x7fffffffffffff n58_PM n58_QM n58_C16 n58_K16 := mkDagCfg n58_B n58_tp (by decide +kernel)
def n58_d4_0 : List (List Nat) := [[w105,w150,w170,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_l4_0 : LevelN true n58_T 4 n58_d4_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 4 32 [0x2400]) n58_cfg (LevelN_nil true n58_T 3) rfl rfl (by decide +kernel)
def n58_d4 : List (List Nat) := n58_d4_0
theorem n58_l4 : LevelN true n58_T 4 n58_d4 := n58_l4_0
def n58_x4 := toC16 n58_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_len4 : 1 = n58_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n58_L : LowN true n58_R n58_T 5 :=
  lowSearch n58_B n58_l4 (by decide +kernel)

def n60_T : Nat := 0x66ea66ea66ea66ea
def n60_R : List Nat := [0,1,2,3]
def n60_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_B : baseOK n60_T n60_R n60_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s0 : SliceProp true n60_R n60_T (0xcccc,4,[0,2,3],false) :=
  mkSlice (w := 2) n60_B n44_B n44_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s1 : SliceProp true n60_R n60_T (0xf0f,4,[0,1,3],false) :=
  mkSlice (w := 0) n60_B n50_B n50_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_s2 : SliceProp true n60_R n60_T (0xf0f0,4,[0,1,3],false) :=
  mkSlice (w := 4) n60_B n17_B n17_L (by decide +kernel)
def n60_Z : List SliceD := [(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false)]
theorem n60_Z_ok : ∀ s ∈ n60_Z, SliceProp true n60_R n60_T s := by
  simp only [n60_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl
  · exact n60_s0
  · exact n60_s1
  · exact n60_s2
def n60_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(0,0,2)]),(2,[(2,0,2),(2,1,3)]),(2,[(2,0,2)])]
def n60_t : Tabs := (n60_C.map (mkCut true n60_Z),[],[[]],[1,3,5,6,7,9,10,13,14],[0,2,4,8,11,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_tp : TabsP true n60_R n60_T n60_t :=
  mkTabsP (cutsGood n60_Z_ok (by decide +kernel)) (by decide +kernel)
def n60_PM : List Nat := [2,8,32,64,0x80,0x200,0x400,0x2000,0x4000]
def n60_QM : List Nat := [1,4,16,0x100,0x800,0x1000,0x8000]
def n60_C16 := toC16 n60_t.cuts
def n60_K16 := toC16 (n60_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_cfg : DagCfg true n60_R n60_T n60_E n60_t 6 6 127 9 7 128 0x102040810204081 0x7fffffffffffffff n60_PM n60_QM n60_C16 n60_K16 := mkDagCfg n60_B n60_tp (by decide +kernel)
def n60_d3_0 : List (List Nat) := [[w105,w136,w170,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l3_0 : LevelN true n60_T 3 n60_d3_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 8 21 [4]) n60_cfg (LevelN_nil true n60_T 2) rfl rfl (by decide +kernel)
def n60_d3 : List (List Nat) := n60_d3_0
theorem n60_l3 : LevelN true n60_T 3 n60_d3 := n60_l3_0
def n60_x3 := toC16 n60_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len3 : 1 = n60_d3.length := by decide +kernel
def n60_d4_0 : List (List Nat) := [[w102,w105,w150,w170,w192],[w105,w150,w170,w192,w213],[w17,w105,w150,w170,w192],[w76,w105,w150,w170,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l4_0 : LevelN true n60_T 4 n60_d4_0 :=
  levelStep_fast (nl := 1) (nx := n60_x3) (hintWords 8 21 [0x2a95814ca]) n60_cfg n60_l3 n60_len3 rfl (by decide +kernel)
def n60_d4 : List (List Nat) := n60_d4_0
theorem n60_l4 : LevelN true n60_T 4 n60_d4 := n60_l4_0
def n60_x4 := toC16 n60_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len4 : 4 = n60_d4.length := by decide +kernel
def n60_d5_0 : List (List Nat) := [[w105,w150,w170,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_l5_0 : LevelN true n60_T 5 n60_d5_0 :=
  levelStep_fast (nl := 4) (nx := n60_x4) (hintWords 16 16 [0x98761112110000,0x1112110000000000]) n60_cfg n60_l4 n60_len4 rfl (by decide +kernel)
def n60_d5 : List (List Nat) := n60_d5_0
theorem n60_l5 : LevelN true n60_T 5 n60_d5 := n60_l5_0
def n60_x5 := toC16 n60_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_len5 : 1 = n60_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n60_L : LowN true n60_R n60_T 6 :=
  lowSearch n60_B n60_l5 (by decide +kernel)

def n63_T : Nat := 0x3366f3ea3366f3ea
def n63_R : List Nat := [0,1,2,3,4]
def n63_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,2,18)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_B : baseOK n63_T n63_R n63_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s0 : SliceProp true n63_R n63_T (0x55555555,6,[1,2,3,4],false) :=
  mkSlice (w := 0) n63_B n23_B n23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s1 : SliceProp true n63_R n63_T (0xcccccccc,6,[0,2,3,4],false) :=
  mkSlice (w := 2) n63_B n46_B n46_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s2 : SliceProp true n63_R n63_T (0xf0f0f0f,6,[0,1,3,4],false) :=
  mkSlice (w := 0) n63_B n53_B n53_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s3 : SliceProp true n63_R n63_T (0xf0f0f0f0,5,[0,1,3,4],false) :=
  mkSlice (w := 4) n63_B n58_B n58_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s4 : SliceProp true n63_R n63_T (0xff00ff,6,[0,1,2,4],false) :=
  mkSlice (w := 0) n63_B n60_B n60_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s5 : SliceProp true n63_R n63_T (0xffff,5,[0,1,2,3],false) :=
  mkSlice (w := 0) n63_B n10_B n10_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_s6 : SliceProp true n63_R n63_T (0xf0f0000,4,[0,1,3],false) :=
  mkSlice (w := 16) n63_B n52_B n52_L (by decide +kernel)
def n63_Z : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff,5,[0,1,2,3],false),(0xf0f0000,4,[0,1,3],false)]
theorem n63_Z_ok : ∀ s ∈ n63_Z, SliceProp true n63_R n63_T s := by
  simp only [n63_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact n63_s0
  · exact n63_s1
  · exact n63_s2
  · exact n63_s3
  · exact n63_s4
  · exact n63_s5
  · exact n63_s6
def n63_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,3)]),(0,[(2,0,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(1,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(4,[]),(1,[]),(2,[]),(4,[(1,2,3)]),(1,[(1,1,3)]),(2,[(3,0,1)]),(3,[]),(1,[(3,0,1)]),(4,[(3,0,1)]),(1,[(2,0,2)]),(1,[(2,0,2),(1,0,2)]),(0,[(1,0,2),(3,1,4)]),(3,[(1,0,2)]),(6,[(1,0,2)]),(0,[(1,0,2),(0,1,4)]),(0,[(2,0,3),(1,2,4)]),(5,[]),(6,[]),(1,[(3,0,2)]),(1,[(1,0,2)]),(1,[(1,0,3)]),(1,[(3,0,3)]),(2,[(1,0,2)]),(5,[(1,0,3)]),(1,[(2,1,3)]),(0,[(0,0,3),(1,1,4)]),(0,[(3,0,3),(1,1,4)]),(0,[(2,1,3),(2,0,4)]),(4,[(2,2,3)]),(4,[(1,0,2),(0,1,4)]),(4,[(1,0,2)]),(4,[(0,1,3),(1,0,2)]),(1,[(0,1,2),(1,0,4)]),(4,[(2,1,3),(1,0,2)]),(2,[(1,0,2),(2,0,2)]),(2,[(2,0,2),(1,0,2)]),(1,[(1,0,1)]),(2,[(0,0,1)]),(0,[(0,0,3),(2,1,4)]),(0,[(3,0,1),(2,3,4)]),(3,[(0,1,3)]),(2,[(0,1,3)]),(4,[(0,1,3)]),(2,[(2,1,3)]),(3,[(2,1,3)]),(4,[(2,1,3)]),(2,[(2,0,2)]),(0,[(3,2,3),(2,1,4)]),(2,[(3,2,3)]),(1,[(0,2,3),(1,0,4)]),(4,[(1,0,3)]),(3,[(0,1,3),(1,0,2)]),(0,[(3,2,3),(2,1,3)]),(3,[(1,0,2),(0,3,4)]),(4,[(3,0,3)]),(4,[(3,0,3),(1,2,4)]),(4,[(0,1,2)]),(1,[(2,2,3),(1,0,4)]),(4,[(2,1,2)]),(2,[(2,1,2),(1,0,2)]),(2,[(2,1,3),(1,0,2)]),(0,[(0,0,1),(1,3,4)]),(5,[(0,1,2)]),(1,[(3,1,2),(1,0,4)]),(4,[(2,1,2),(1,0,4)]),(0,[(3,0,2),(1,1,4)]),(5,[(2,1,2)]),(0,[(2,0,1),(1,3,4)]),(0,[(1,1,3),(2,0,4)]),(4,[(0,0,1)]),(1,[(1,1,3),(1,0,2)]),(1,[(2,1,3),(1,0,2)]),(4,[(1,0,1)]),(0,[(1,0,2),(0,3,4)]),(0,[(3,0,2),(2,3,4)]),(0,[(2,0,3),(0,0,3)]),(0,[(0,0,3),(1,1,3)]),(0,[(2,1,3),(0,0,3)]),(2,[(1,0,2),(1,2,3)]),(2,[(0,1,3),(1,0,2)]),(0,[(1,0,2),(3,3,4)]),(0,[(2,0,3),(2,2,4)]),(0,[(3,0,2),(1,3,4)]),(0,[(2,0,3),(1,1,3)]),(0,[(2,0,3),(2,1,3)]),(0,[(2,0,3),(0,1,4)]),(0,[(2,0,3),(3,1,4)]),(1,[(1,0,2),(1,1,2)]),(4,[(3,0,2)]),(2,[(2,2,3),(1,0,4)]),(4,[(1,2,3),(3,0,4)]),(2,[(0,2,3),(1,0,4)]),(0,[(0,2,3),(1,1,4)]),(0,[(3,2,3),(1,1,4)]),(0,[(2,1,2),(1,3,4)]),(1,[(1,0,2),(1,1,3)]),(0,[(1,1,3),(0,0,4)]),(4,[(1,2,3),(0,1,4)]),(0,[(0,2,3),(1,1,3)]),(0,[(1,1,3),(2,2,3)]),(0,[(1,1,3),(0,2,3)]),(0,[(2,2,3),(1,1,3)]),(0,[(1,2,3),(2,1,3)]),(2,[(1,2,3),(1,0,2)]),(0,[(2,1,3),(1,2,3)]),(1,[(1,0,2),(1,2,3)]),(1,[(1,2,3),(1,0,2)]),(4,[(0,1,2),(1,3,4)]),(1,[(1,0,2),(2,1,3)]),(1,[(1,0,2),(2,2,3)]),(1,[(1,0,2),(3,1,2)]),(2,[(1,0,2),(0,1,3)]),(3,[(1,0,2),(3,3,4)]),(4,[(2,1,2),(1,3,4)]),(4,[(1,2,3),(2,1,4)]),(2,[(1,0,2),(2,1,2)]),(4,[(2,2,3),(2,1,3)]),(4,[(2,2,3),(0,1,3)]),(4,[(0,1,3),(1,2,4)]),(4,[(0,1,3),(2,2,3)]),(4,[(0,1,3),(2,1,3)]),(4,[(2,1,3),(0,1,3)]),(4,[(0,1,3),(1,2,3)]),(4,[(1,2,3),(0,1,3)]),(4,[(3,1,3)]),(4,[(0,1,3),(2,2,4)]),(3,[(1,0,2),(0,1,3)]),(4,[(0,1,3),(0,1,2)]),(4,[(1,2,3),(2,1,3)]),(3,[(1,0,2),(2,1,3)]),(1,[(1,1,3),(2,0,2)]),(3,[(2,1,3),(1,0,2)]),(4,[(2,1,3),(1,2,3)]),(2,[(1,0,2),(2,1,3)]),(6,[(2,0,2)]),(1,[(2,1,3),(2,0,2)]),(4,[(2,1,3),(0,2,4)]),(4,[(2,1,3),(3,2,4)]),(1,[(1,1,2),(1,0,2)]),(2,[(0,1,2),(1,0,2)]),(2,[(1,0,2),(2,2,3)]),(4,[(2,0,2)]),(4,[(0,0,3),(1,2,3)]),(4,[(0,0,3),(1,2,4)]),(4,[(1,2,3),(0,0,3)]),(4,[(1,2,3),(2,0,3)]),(4,[(2,0,3),(1,2,3)]),(4,[(2,2,3),(2,1,4)]),(2,[(1,0,2),(0,1,2)]),(4,[(3,2,3)]),(4,[(2,0,3)]),(4,[(0,0,3)]),(4,[(2,0,3),(2,1,4)]),(1,[(2,0,2),(1,1,3)]),(0,[(0,0,1),(3,3,4)]),(3,[(2,0,2)]),(5,[(2,0,3)]),(1,[(2,0,2),(2,1,3)]),(2,[(2,0,2),(0,1,3)]),(0,[(0,0,3),(2,0,3)]),(0,[(1,1,3),(2,0,3)]),(0,[(0,0,3),(2,1,3)]),(0,[(2,1,3),(2,0,3)]),(1,[(2,0,2),(3,2,3)]),(2,[(2,1,3),(2,0,2)]),(0,[(1,1,3),(0,0,3)]),(2,[(2,0,2),(2,1,3)]),(2,[(1,0,3)]),(1,[(2,0,3)]),(1,[(1,0,3),(3,2,4)]),(2,[(3,0,3)]),(1,[(3,0,3),(1,1,4)]),(0,[(1,0,3),(3,1,4)]),(1,[(3,0,3),(2,1,4)]),(2,[(2,1,2)]),(1,[(0,0,3)]),(1,[(3,2,3),(1,1,4)]),(1,[(3,2,3)]),(1,[(1,2,3)]),(1,[(0,2,3)]),(2,[(1,0,1)]),(1,[(2,1,2)]),(2,[(1,1,2)]),(1,[(1,1,2)]),(1,[(0,1,2)]),(1,[(0,2,3),(2,1,4)]),(2,[(1,1,3)]),(1,[(0,1,3)]),(1,[(3,2,3),(2,1,4)]),(1,[(2,1,3),(3,2,3)]),(1,[(2,1,3),(1,2,3)]),(1,[(3,2,3),(2,1,3)]),(2,[(3,1,3)]),(1,[(3,1,3)]),(1,[(1,2,3),(2,1,3)]),(2,[(1,2,3)]),(2,[(1,2,3),(3,1,4)]),(1,[(2,2,3)]),(2,[(1,2,3),(2,1,4)]),(2,[(0,1,3),(3,2,4)]),(1,[(0,2,3),(1,1,4)]),(2,[(0,1,3),(1,2,4)]),(2,[(0,1,3),(2,1,3)]),(2,[(2,1,3),(0,1,3)]),(2,[(1,2,3),(0,1,4)]),(2,[(0,1,2),(0,1,3)]),(1,[(1,1,3),(2,1,3)]),(1,[(2,1,3),(1,1,3)]),(4,[(0,1,2),(0,1,3)]),(1,[(3,1,2)]),(2,[(2,1,3),(1,2,4)]),(6,[(3,0,2)]),(4,[(2,1,3),(2,2,3)]),(4,[(1,1,3)]),(2,[(3,0,2)]),(2,[(0,1,2)]),(2,[(3,2,3),(2,1,4)]),(2,[(2,0,3)]),(2,[(2,2,3)]),(1,[(2,1,3),(1,0,4)]),(1,[(2,1,3),(1,2,4)]),(0,[(2,1,3),(3,2,3)])]
def n63_t : Tabs := (n63_C.map (mkCut true n63_Z),[],[[]],[1,3,5,6,7,8,9,12,14,15,17,18,21,22,24,28],[0,2,4,10,11,16,19,20,23,26,27,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_tp : TabsP true n63_R n63_T n63_t :=
  mkTabsP (cutsGood n63_Z_ok (by decide +kernel)) (by decide +kernel)
def n63_PM : List Nat := [2,8,32,64,0x80,0x100,0x200,0x1000,0x4000,0x8000,0x20000,0x40000,0x200000,0x400000,0x1000000,0x10000000]
def n63_QM : List Nat := [1,4,16,0x400,0x800,0x10000,0x80000,0x100000,0x800000,0x4000000,0x8000000,0x40000000,0x80000000]
def n63_C16 := toC16 n63_t.cuts
def n63_K16 := toC16 (n63_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_cfg : DagCfg true n63_R n63_T n63_E n63_t 247 247 8191 16 13 8192 0x8004002001000800400200100080040020010008004002001 0xffffffffffffffffffffffffffffffffffffffffffffffffffff n63_PM n63_QM n63_C16 n63_K16 := mkDagCfg n63_B n63_tp (by decide +kernel)
def n63_d2_0 : List (List Nat) := [[w17,w147,w210],[w42,w142,w213],[w145,w213,w223],[w150,w211,w223],[w66,w147,w209],[w55,w145,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l2_0 : LevelN true n63_T 2 n63_d2_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x9a6]) n63_cfg (LevelN_nil true n63_T 1) rfl rfl (by decide +kernel)
def n63_d2 : List (List Nat) := n63_d2_0
theorem n63_l2 : LevelN true n63_T 2 n63_d2 := n63_l2_0
def n63_x2 := toC16 n63_d2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len2 : 6 = n63_d2.length := by decide +kernel
def n63_d3_0 : List (List Nat) := [[w145,w204,w213,w236],[w150,w202,w213,w236],[w32,w105,w145,w204],[w73,w145,w213,w243],[w5,w73,w148,w213],[w132,w142,w170,w213],[w17,w150,w210,w242],[w105,w147,w192,w210],[w4,w17,w147,w213],[w4,w17,w145,w213],[w1,w17,w150,w210],[w145,w166,w213,w243]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_0 : LevelN true n63_T 3 n63_d3_0 :=
  levelStep_fast (nl := 6) (nx := n63_x2) (hintWords 256 8 [0x26f726f7f7f726]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_1 : List (List Nat) := [[w150,w160,w213,w243],[w5,w148,w166,w213],[w5,w150,w164,w213],[w150,w213,w217,w243],[w23,w27,w145,w213],[w0,w27,w145,w213],[w1,w27,w145,w213],[w10,w145,w213,w243],[w5,w10,w148,w213],[w3,w150,w213,w220],[w145,w150,w213,w220],[w5,w150,w213,w225]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_1 : LevelN true n63_T 3 n63_d3_1 :=
  levelStep_fast (nl := 6) (nx := n63_x2) (hintWords 64 10 [0x259a69a6]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_2 : List (List Nat) := [[w5,w139,w142,w213],[w57,w139,w142,w213],[w139,w142,w169,w213],[w147,w192,w210,w213],[w4,w147,w213,w223],[w4,w59,w147,w213],[w145,w192,w195,w213],[w4,w127,w145,w213],[w4,w24,w145,w213],[w5,w150,w213,w223],[w3,w150,w213,w223],[w130,w147,w209,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_2 : LevelN true n63_T 3 n63_d3_2 :=
  levelStep_fast (nl := 6) (nx := n63_x2) (hintWords 256 8 [0x269f269af7f84c25,0xfb9cfaf925f9]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_3 : List (List Nat) := [[w11,w147,w192,w213],[w7,w130,w147,w213],[w130,w143,w213,w242],[w144,w145,w150,w213],[w145,w213,w229,w243],[w145,w148,w150,w213],[w150,w213,w227,w243],[w5,w148,w213,w229],[w62,w150,w213,w243],[w5,w150,w151,w213],[w11,w148,w170,w213],[w17,w20,w150,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_3 : LevelN true n63_T 3 n63_d3_3 :=
  levelStep_fast (nl := 6) (nx := n63_x2) (hintWords 64 10 [0x269a69a69a6]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_4 : List (List Nat) := [[w17,w145,w150,w195],[w17,w145,w195],[w17,w145,w192,w195],[w19,w150,w192,w195],[w19,w150,w195],[w4,w19,w150,w214],[w17,w19,w150,w195],[w17,w145,w150,w193],[w27,w105,w145,w193],[w102,w105,w145,w195],[w17,w105,w145,w195],[w105,w127,w145,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_4 : LevelN true n63_T 3 n63_d3_4 :=
  levelStep_fast (nl := 6) (nx := n63_x2) (hintWords 256 8 [0xfcec9f]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_5 : List (List Nat) := [[w24,w105,w145,w195],[w20,w105,w150,w195],[w4,w105,w147,w207],[w4,w88,w105,w147],[w4,w147,w157,w192],[w4,w54,w147,w192],[w4,w111,w147,w192],[w4,w97,w147,w192],[w4,w105,w145,w197],[w4,w105,w145,w154],[w103,w105,w145,w192],[w78,w105,w145,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_5 : LevelN true n63_T 3 n63_d3_5 :=
  levelStep_fast (nl := 6) (nx := n63_x2) (hintWords 2 64 []) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3_6 : List (List Nat) := [[w4,w145,w156,w192],[w4,w55,w145,w192],[w4,w112,w145,w192],[w4,w96,w145,w192],[w19,w105,w150,w195],[w133,w145,w192,w213],[w17,w133,w145,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l3_6 : LevelN true n63_T 3 n63_d3_6 :=
  levelStep_fast (nl := 6) (nx := n63_x2) (hintWords 256 8 [0x9f26fc]) n63_cfg n63_l2 n63_len2 rfl (by decide +kernel)
def n63_d3 : List (List Nat) := ((n63_d3_0 ++ (n63_d3_1 ++ n63_d3_2)) ++ ((n63_d3_3 ++ n63_d3_4) ++ (n63_d3_5 ++ n63_d3_6)))
theorem n63_l3 : LevelN true n63_T 3 n63_d3 := (LevelN_append (LevelN_append n63_l3_0 (LevelN_append n63_l3_1 n63_l3_2)) (LevelN_append (LevelN_append n63_l3_3 n63_l3_4) (LevelN_append n63_l3_5 n63_l3_6)))
def n63_x3 := toC16 n63_d3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len3 : 79 = n63_d3.length := by decide +kernel
def n63_d4_0 : List (List Nat) := [[w47,w73,w150,w213,w236],[w137,w170,w204,w213,w236],[w150,w167,w204,w213,w236],[w47,w150,w204,w213,w236],[w150,w204,w213,w236,w242],[w5,w150,w204,w213,w236],[w105,w150,w192,w203,w236],[w105,w145,w192,w204,w236],[w105,w150,w192,w202,w236],[w5,w32,w105,w150,w204],[w10,w105,w145,w192,w236],[w105,w115,w150,w170,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_0 : LevelN true n63_T 4 n63_d4_0 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 256 8 [0xf9f8f9f7f8f72524]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_1 : List (List Nat) := [[w73,w145,w192,w213,w236],[w5,w73,w150,w213,w243],[w73,w148,w170,w213,w236],[w73,w145,w162,w192,w236],[w1,w73,w105,w145,w192],[w73,w105,w145,w192,w243],[w32,w73,w105,w145,w192],[w5,w73,w105,w148,w192],[w22,w150,w170,w213,w236],[w30,w142,w150,w170,w213],[w4,w30,w150,w170,w213],[w134,w150,w170,w213,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_1 : LevelN true n63_T 4 n63_d4_1 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 256 8 [0xf9fafb00fbfafaf7,0x2040300fb]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_2 : List (List Nat) := [[w34,w41,w150,w213,w236],[w25,w150,w170,w213,w236],[w34,w142,w150,w170,w213],[w132,w150,w170,w213,w236],[w34,w150,w177,w213,w236],[w34,w150,w170,w209,w213],[w16,w150,w170,w213,w236],[w125,w150,w192,w213,w236],[w27,w150,w184,w213,w236],[w4,w150,w184,w192,w213],[w7,w150,w184,w192,w213],[w119,w150,w205,w213,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_2 : LevelN true n63_T 4 n63_d4_2 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 256 8 [0x4e4dfc254cfc2525]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_3 : List (List Nat) := [[w41,w150,w205,w213,w236],[w135,w150,w170,w213,w236],[w4,w150,w170,w205,w213],[w7,w150,w170,w205,w213],[w150,w153,w192,w213,w236],[w87,w150,w192,w213,w236],[w86,w150,w170,w213,w236],[w104,w150,w170,w213,w236],[w21,w150,w170,w213,w236],[w21,w41,w150,w213,w236],[w27,w105,w145,w213,w236],[w105,w137,w147,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_3 : LevelN true n63_T 4 n63_d4_3 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 64 10 [0xaa6]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_4 : List (List Nat) := [[w28,w150,w170,w213,w236],[w5,w105,w150,w213,w220],[w63,w105,w150,w192,w242],[w28,w142,w150,w170,w213],[w63,w105,w150,w190,w192],[w57,w105,w150,w213,w220],[w105,w139,w142,w170,w213],[w18,w150,w170,w213,w236],[w105,w150,w192,w210,w242],[w4,w105,w147,w192,w213],[w4,w105,w145,w192,w213],[w4,w39,w150,w192,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_4 : LevelN true n63_T 4 n63_d4_4 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 512 7 [0x3f854fe7e931f825,0x4004cff]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_5 : List (List Nat) := [[w4,w18,w150,w170,w213],[w1,w105,w150,w192,w210],[w150,w170,w206,w213,w236],[w150,w206,w213,w236,w242],[w105,w145,w150,w213,w243],[w5,w150,w166,w213,w243],[w5,w105,w148,w150,w213],[w15,w105,w150,w170,w192],[w7,w105,w150,w171,w192],[w150,w192,w209,w213,w241],[w150,w192,w213,w226,w236],[w123,w150,w192,w213,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_5 : LevelN true n63_T 4 n63_d4_5 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 512 7 [0x19e04267d40a02fe,0x3ee0826134160903]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_6 : List (List Nat) := [[w41,w150,w192,w213,w216],[w8,w41,w150,w192,w213],[w33,w41,w150,w213,w236],[w1,w150,w192,w209,w213],[w41,w150,w213,w232,w236],[w41,w150,w179,w213,w243],[w41,w150,w209,w213,w243],[w150,w192,w213,w217,w236],[w41,w143,w192,w213,w236],[w43,w150,w192,w213,w236],[w27,w150,w170,w173,w213],[w6,w27,w150,w170,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_6 : LevelN true n63_T 4 n63_d4_6 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 512 7 [0x984d06832291288,0x944c43]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_7 : List (List Nat) := [[w27,w150,w174,w213,w236],[w5,w23,w27,w150,w213],[w0,w5,w27,w150,w213],[w27,w150,w213,w231,w236],[w27,w137,w213,w236,w242],[w5,w27,w137,w213,w236],[w27,w141,w170,w213,w236],[w27,w150,w209,w213,w242],[w7,w27,w150,w213,w242],[w27,w145,w213,w236],[w27,w150,w213,w233,w236],[w27,w149,w170,w213,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_7 : LevelN true n63_T 4 n63_d4_7 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 512 7 [0x9a0f08472351b07,0x109428984d08]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_8 : List (List Nat) := [[w27,w138,w170,w213,w236],[w27,w150,w171,w213,w236],[w137,w147,w192,w213,w236],[w5,w137,w150,w213,w243],[w10,w47,w150,w213,w236],[w10,w145,w192,w213,w236],[w5,w10,w150,w213,w243],[w10,w148,w170,w213,w236],[w7,w150,w190,w192,w213],[w5,w150,w170,w213,w220],[w5,w150,w213,w220],[w7,w150,w170,w213,w220]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_8 : LevelN true n63_T 4 n63_d4_8 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 512 7 [0x2170a853dc4c5f,0x2421d0d86094870b,0x11a8e]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_9 : List (List Nat) := [[w63,w150,w192,w213,w242],[w63,w150,w170,w213,w243],[w64,w150,w170,w213,w236],[w139,w142,w170,w213,w236],[w65,w150,w192,w213,w242],[w63,w150,w190,w192,w213],[w57,w150,w213,w220],[w57,w150,w170,w213,w220],[w63,w150,w170,w213,w220],[w64,w142,w150,w170,w213],[w139,w142,w170,w213],[w141,w142,w170,w192,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_9 : LevelN true n63_T 4 n63_d4_9 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 512 7 [0x430990f26098f44c,0x13086264b2592f0d,0x25d30701325c9826,0x261322310]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_10 : List (List Nat) := [[w150,w192,w210,w213,w242],[w4,w147,w192,w213],[w4,w145,w192,w213],[w4,w150,w192,w213,w233],[w4,w150,w171,w192,w213],[w1,w150,w192,w210,w213],[w4,w49,w150,w192,w213],[w4,w150,w192,w213,w234],[w150,w170,w213,w223,w236],[w150,w213,w223,w236,w242],[w147,w150,w213,w223,w236],[w147,w150,w192,w209,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_10 : LevelN true n63_T 4 n63_d4_10 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 512 7 [0x44e242613099fb12,0x984d15133fd3714,0x40625005045e2c26,0x1ea3318529ea307a,0x8dc684d13]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_11 : List (List Nat) := [[w7,w147,w150,w192,w213],[w11,w150,w192,w213,w242],[w14,w150,w192,w213,w242],[w143,w150,w192,w213,w242],[w24,w145,w150,w213,w236],[w1,w145,w150,w192,w213],[w145,w150,w213,w243],[w5,w150,w213,w229,w243],[w5,w61,w150,w213,w243],[w5,w148,w150,w213],[w148,w150,w170,w209,w213],[w11,w150,w170,w213,w243]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_11 : LevelN true n63_T 4 n63_d4_11 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 512 7 [0x2b44d1d2746e3826,0x19ccf09262222e4c,0x984d208547d2f1e,0xc2452133c7c4c26,0x2404d244099e4626,0x2344d20130984c26,0x494ce269289a1722]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_12 : List (List Nat) := [[w140,w150,w192,w213,w236],[w15,w150,w170,w192,w213],[w7,w150,w171,w192,w213],[w120,w150,w192,w213,w236],[w17,w65,w150,w192,w242],[w17,w46,w150,w195,w236],[w5,w17,w150,w195],[w4,w17,w147,w192],[w4,w17,w145,w192],[w4,w19,w150,w192],[w3,w17,w150,w195],[w4,w17,w46,w150,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_12 : LevelN true n63_T 4 n63_d4_12 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 512 7 [0x49d3e9f50a7e4c9f,0x17dfe9f4fa894328,0x182009f4fca2529f,0x27d3f2b9527d6e9f,0x27d3f2b96a7d7b2c,0x142a24fca24e9f]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_13 : List (List Nat) := [[w1,w17,w145,w150,w192],[w45,w105,w150,w192,w236],[w105,w132,w142,w170,w192],[w105,w107,w145,w192,w236],[w105,w150,w170,w192,w199],[w23,w27,w105,w145,w192],[w0,w27,w105,w145,w192],[w27,w105,w145,w221,w236],[w1,w27,w105,w145,w192],[w35,w65,w105,w150,w192],[w105,w145,w192,w195],[w5,w17,w105,w150,w195]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_13 : LevelN true n63_T 4 n63_d4_13 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 512 7 [0x41daed7153f25cb7,0x456610997b8210d6,0xa9af33994a25331,0x26334]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_14 : List (List Nat) := [[w4,w91,w105,w147,w192],[w4,w105,w147,w163,w192],[w4,w52,w105,w147,w192],[w4,w71,w105,w147,w192],[w4,w102,w105,w147,w192],[w4,w17,w105,w147,w192],[w4,w76,w105,w147,w192],[w4,w105,w129,w147,w192],[w4,w105,w147,w192,w223],[w4,w26,w105,w147,w192],[w4,w59,w105,w147,w192],[w4,w90,w105,w145,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_14 : LevelN true n63_T 4 n63_d4_14 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 512 7 [0x4e26e5f7fa6e6d35,0x2293a9cc4c3a45]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_15 : List (List Nat) := [[w4,w105,w145,w162,w192],[w4,w53,w105,w145,w192],[w4,w70,w105,w145,w192],[w4,w102,w105,w145,w192],[w4,w17,w105,w145,w192],[w4,w76,w105,w145,w192],[w4,w105,w127,w145,w192],[w4,w105,w145,w192,w221],[w4,w24,w105,w145,w192],[w4,w60,w105,w145,w192],[w3,w17,w105,w150,w195],[w93,w105,w147,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_15 : LevelN true n63_T 4 n63_d4_15 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 512 7 [0x4c0553d9e4ec8831,0x181d82a9f40262a0,0x4ce2d409fcc9bed6,0x4c68742a09106317]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4_16 : List (List Nat) := [[w105,w131,w147,w192,w236],[w105,w145,w150,w192,w193],[w105,w144,w145,w150,w192],[w105,w128,w145,w150,w192],[w105,w133,w145,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l4_16 : LevelN true n63_T 4 n63_d4_16 :=
  levelStep_fast (nl := 79) (nx := n63_x3) (hintWords 512 7 [0x381cadf8f3825f2e,0x6bb5a8b44]) n63_cfg n63_l3 n63_len3 rfl (by decide +kernel)
def n63_d4 : List (List Nat) := ((((n63_d4_0 ++ n63_d4_1) ++ (n63_d4_2 ++ n63_d4_3)) ++ ((n63_d4_4 ++ n63_d4_5) ++ (n63_d4_6 ++ n63_d4_7))) ++ (((n63_d4_8 ++ n63_d4_9) ++ (n63_d4_10 ++ n63_d4_11)) ++ ((n63_d4_12 ++ n63_d4_13) ++ (n63_d4_14 ++ (n63_d4_15 ++ n63_d4_16)))))
theorem n63_l4 : LevelN true n63_T 4 n63_d4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n63_l4_0 n63_l4_1) (LevelN_append n63_l4_2 n63_l4_3)) (LevelN_append (LevelN_append n63_l4_4 n63_l4_5) (LevelN_append n63_l4_6 n63_l4_7))) (LevelN_append (LevelN_append (LevelN_append n63_l4_8 n63_l4_9) (LevelN_append n63_l4_10 n63_l4_11)) (LevelN_append (LevelN_append n63_l4_12 n63_l4_13) (LevelN_append n63_l4_14 (LevelN_append n63_l4_15 n63_l4_16)))))
def n63_x4 := toC16 n63_d4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len4 : 197 = n63_d4.length := by decide +kernel
def n63_d5_0 : List (List Nat) := [[w10,w105,w150,w170,w204,w236],[w73,w150,w170,w204,w213,w236],[w47,w73,w105,w150,w192,w236],[w150,w170,w204,w213,w236],[w105,w150,w167,w192,w204,w236],[w47,w105,w150,w192,w204,w236],[w105,w150,w192,w204,w236,w242],[w5,w105,w150,w192,w204,w236],[w32,w105,w150,w170,w204,w236],[w10,w107,w150,w170,w192,w236],[w10,w105,w137,w170,w192,w236],[w10,w105,w150,w192,w236,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_0 : LevelN true n63_T 5 n63_d5_0 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x2311bddee00,0x944af91188c46f8,0x9800007e3ec4afa,0x91f4271209df226,0x3fc36fe0fbf40afb,0x100144000cfc,0x522a]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_1 : List (List Nat) := [[w5,w10,w105,w150,w192,w236],[w73,w105,w150,w182,w192,w236],[w69,w105,w150,w170,w192,w239],[w73,w105,w150,w170,w194,w236],[w2,w105,w114,w150,w170,w192],[w73,w105,w150,w189,w192,w236],[w73,w137,w170,w192,w213,w236],[w73,w150,w170,w213,w230,w236],[w73,w150,w192,w213,w236,w242],[w5,w73,w150,w192,w213,w236],[w73,w150,w170,w213,w236,w243],[w68,w105,w150,w170,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_1 : LevelN true n63_T 5 n63_d5_1 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x3ec4af80040a0501,0x4144d0418bf2061d,0x104]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_2 : List (List Nat) := [[w105,w113,w150,w170,w192,w236],[w71,w105,w150,w170,w192,w236],[w105,w116,w150,w170,w192,w236],[w71,w105,w150,w192,w236,w242],[w105,w116,w150,w192,w236,w242],[w73,w105,w145,w192,w236],[w5,w73,w105,w150,w192,w243],[w5,w32,w73,w105,w150,w192],[w72,w105,w150,w170,w192,w236],[w105,w117,w150,w170,w192,w236],[w73,w105,w148,w170,w192,w236],[w74,w105,w150,w170,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_2 : LevelN true n63_T 5 n63_d5_2 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x3f836341a0c46632,0xd20634830a85501,0x42a090884c220e31,0x21505000d60109]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_3 : List (List Nat) := [[w67,w105,w150,w170,w192,w236],[w73,w105,w150,w176,w192,w236],[w126,w150,w170,w192,w213,w236],[w27,w150,w170,w187,w213,w236],[w142,w150,w170,w187,w192,w213],[w4,w150,w170,w187,w192,w213],[w30,w150,w170,w213,w236],[w105,w150,w170,w192,w219,w236],[w22,w105,w150,w170,w192,w236],[w105,w150,w170,w186,w192,w236],[w58,w105,w150,w170,w192,w236],[w58,w105,w142,w150,w170,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_3 : LevelN true n63_T 5 n63_d5_3 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x42c4a3612c2c0228,0x42c730d1d0e61838,0x760000000230e,0x43618251e0984c00,0x42c00271e0944a3c,0x411f904803f]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_4 : List (List Nat) := [[w30,w105,w142,w150,w170,w192],[w4,w30,w105,w150,w170,w192],[w105,w134,w150,w170,w192,w236],[w105,w150,w170,w185,w192,w236],[w41,w150,w192,w213,w236,w240],[w27,w150,w170,w213,w236,w240],[w142,w150,w170,w192,w213,w240],[w146,w150,w170,w192,w213,w236],[w34,w150,w170,w213,w236],[w150,w170,w192,w209,w213,w240],[w94,w150,w170,w192,w213,w236],[w150,w184,w192,w213,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_4 : LevelN true n63_T 5 n63_d5_4 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x21a04024300603,0x446204a87920050e,0x44e25101300e204a,0x130944a25,0x984c2688c3c4c00,0x454322517c504d14,0xc22e5012c586004,0x140a06029404b18,0x8c8c0a030]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_5 : List (List Nat) := [[w150,w170,w205,w213,w236],[w82,w119,w150,w192,w213,w236],[w41,w82,w150,w192,w213,w236],[w27,w82,w150,w170,w213,w236],[w4,w82,w150,w170,w192,w213],[w82,w150,w170,w213,w230,w236],[w7,w82,w150,w170,w192,w213],[w105,w150,w192,w213,w236,w241],[w110,w150,w170,w192,w213,w236],[w105,w150,w170,w192,w218,w236],[w105,w150,w170,w178,w192,w236],[w41,w110,w150,w192,w213,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_5 : LevelN true n63_T 5 n63_d5_5 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x963a308ac72371a,0x5c2c00000c06025,0x148a31a17c7e3c30,0x456425229c6c4b20,0x1488d1d2ac60a917,0x15a3d19910945e25,0x164b1230c8085457,0x164005a1c8a85224,0x1624853]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_6 : List (List Nat) := [[w41,w105,w150,w192,w218,w236],[w41,w105,w150,w178,w192,w236],[w105,w150,w192,w213,w236,w238],[w1,w105,w150,w192,w213,w236],[w41,w105,w150,w213,w236,w243],[w27,w107,w150,w170,w213,w236],[w27,w105,w137,w170,w213,w236],[w27,w105,w150,w213,w236,w242],[w5,w27,w105,w150,w213,w236],[w105,w137,w150,w192,w236,w242],[w5,w105,w137,w150,w192,w236],[w150,w161,w170,w192,w213,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_6 : LevelN true n63_T 5 n63_d5_6 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x1744c5c010e4545b,0x140a0201098545b,0xa8525f130180d25,0x52032549cc126]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_7 : List (List Nat) := [[w105,w150,w190,w192,w213,w236],[w105,w150,w170,w213,w220,w236],[w105,w150,w170,w192,w228,w236],[w63,w105,w150,w170,w192,w236],[w4,w105,w142,w170,w192,w213],[w105,w142,w150,w192,w213,w242],[w5,w105,w142,w150,w192,w213],[w105,w142,w150,w170,w213,w243],[w142,w150,w161,w170,w192,w213],[w105,w142,w150,w190,w192,w213],[w57,w105,w142,w150,w192,w213],[w105,w142,w150,w170,w213,w220]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_7 : LevelN true n63_T 5 n63_d5_7 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x1880128000a85232,0x4a45265324a4c652,0x4a852033380e5066,0xe583f958a4644a,0x72c]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_8 : List (List Nat) := [[w105,w142,w150,w170,w192,w228],[w63,w105,w142,w150,w170,w192],[w105,w142,w150,w170,w213,w230],[w106,w150,w170,w192,w213,w236],[w105,w150,w170,w192,w215,w236],[w105,w150,w170,w192,w210,w236],[w4,w105,w150,w192,w213,w242],[w4,w5,w105,w150,w192,w213],[w4,w106,w150,w170,w192,w213],[w3,w4,w105,w150,w192,w213],[w1,w4,w105,w150,w192,w213],[w4,w105,w150,w170,w192,w215]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_8 : LevelN true n63_T 5 n63_d5_8 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x945e039680e5652,0x7c36280214a5c19,0x4bc361f13128d469,0x9a606c978a8d600,0x14a664699154db31,0x1be682a981b84d31,0x1148828]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_9 : List (List Nat) := [[w4,w105,w150,w170,w192,w210],[w4,w105,w150,w170,w213,w230],[w105,w139,w150,w170,w213,w236],[w84,w150,w170,w192,w213,w236],[w105,w150,w170,w192,w212,w236],[w13,w105,w150,w170,w192,w236],[w84,w150,w192,w213,w236,w242],[w105,w147,w150,w192,w213,w236],[w105,w150,w192,w209,w213,w242],[w7,w105,w150,w192,w213,w242],[w105,w150,w192,w212,w236,w242],[w13,w105,w150,w192,w236,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_9 : LevelN true n63_T 5 n63_d5_9 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x108845251aa6826,0x4d40b2d128000804,0x1d800753a1cce419,0x1e454730e0726c77,0x1ec5457980764c7a,0x6cfa050e1f8fa7c,0xfa1b]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_10 : List (List Nat) := [[w105,w145,w150,w192,w213,w236],[w5,w105,w150,w213,w243],[w105,w148,w150,w170,w213,w236],[w105,w150,w170,w209,w213,w243],[w105,w150,w192,w213,w233,w236],[w105,w150,w170,w192,w209,w244],[w7,w12,w105,w150,w170,w192],[w105,w150,w171,w192,w213,w236],[w150,w192,w213,w236,w241],[w119,w150,w192,w209,w213,w236],[w12,w119,w150,w192,w213,w236],[w150,w170,w192,w213,w218,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_10 : LevelN true n63_T 5 n63_d5_10 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x4c60231928d20660,0x4dcce7f3399cff37,0x20670813399d0080,0x990226408d50304,0x415060014a044d39,0x4ea747533ce44c26,0x1e0f0789d8a4ed3b,0x2104c562b1e0f078,0x4f45e85134f10826,0xbe7c2643006782f,0x4c30918b0b31a]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_11 : List (List Nat) := [[w150,w170,w178,w192,w213,w236],[w41,w150,w192,w213,w218,w236],[w41,w150,w178,w192,w213,w236],[w41,w150,w192,w213,w236,w238],[w150,w192,w213,w236,w238],[w1,w150,w192,w213,w236],[w41,w150,w179,w192,w213,w236],[w41,w150,w213,w236,w243],[w41,w150,w192,w209,w213,w236],[w41,w150,w192,w213,w236,w244],[w7,w41,w150,w192,w213,w236],[w12,w41,w150,w192,w213,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_11 : LevelN true n63_T 5 n63_d5_11 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x4fe4859438004a2c,0x944a8a438084b40,0x2150a8542d04a626,0x984c8a2e1710a85,0x944a7813229148a,0x17cbe85128951678,0x50916262e974be5f,0x208cf4429d0d0a26,0x944b44130984c26,0x84d45412090482,0xa8425a314d0c02,0x90d471643e8a86,0x11b12d204c26]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_12 : List (List Nat) := [[w27,w150,w170,w175,w213,w236],[w9,w27,w150,w170,w213,w236],[w23,w27,w150,w170,w213,w236],[w27,w150,w170,w213,w236,w237],[w0,w27,w150,w170,w213,w236],[w27,w150,w170,w198,w213,w236],[w27,w137,w170,w213,w236],[w27,w150,w170,w213,w235,w236],[w27,w48,w150,w170,w213,w236],[w27,w150,w170,w213,w236,w242],[w27,w150,w213,w236,w242],[w5,w27,w150,w213,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_12 : LevelN true n63_T 5 n63_d5_12 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x2084a51a55244a54,0x988626a61529646,0xb0580b2a5390d4d,0x42c4b50a78b0582c,0x944a12000b2a22c,0x14f01c2a0944a25,0x17e9e25128984c05,0x216a7523c1e0f078,0x214a88542a311854,0x180c601a9e0a954,0x182a026135344d4c,0xc060]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_13 : List (List Nat) := [[w27,w50,w150,w170,w213,w236],[w27,w150,w170,w209,w213,w236],[w27,w150,w170,w213,w236,w244],[w7,w27,w150,w170,w213,w236],[w12,w27,w150,w170,w213,w236],[w10,w137,w170,w192,w213,w236],[w137,w150,w170,w213,w230,w236],[w137,w150,w192,w213,w236,w242],[w5,w137,w150,w192,w213,w236],[w137,w150,w170,w213,w236,w243],[w10,w150,w170,w204,w213,w236],[w10,w150,w170,w213,w230,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_13 : LevelN true n63_T 5 n63_d5_13 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x5544c0b431e04c26,0x595616442a454,0x55c59151654c4c17,0x244a2f7c000a958,0x5669e2618014f000,0x244c30ad5400c60,0xbc4b5b003e2b400,0x5e25]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_14 : List (List Nat) := [[w10,w150,w192,w213,w236,w242],[w5,w10,w150,w192,w213,w236],[w10,w150,w170,w213,w236,w243],[w150,w190,w192,w213,w236],[w150,w170,w213,w220,w236],[w150,w170,w192,w213,w228,w236],[w63,w150,w170,w192,w213,w236],[w4,w142,w170,w192,w213],[w142,w150,w170,w213,w230,w236],[w142,w150,w170,w192,w213,w242],[w142,w150,w192,w213,w242],[w5,w142,w150,w192,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_14 : LevelN true n63_T 5 n63_d5_14 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x9abafcae0c04cfb,0x1e0f15daf0c04c30,0x1e11e252f97cbe5f,0x23c6032190191005,0x20904824120abe30,0xc2c030180944a82,0x590562180000161,0x10c2c1849c2e43,0x984c0302592c62c,0x992430180c04c91,0x5944a2f12990c892,0xbc4c4c341304d66,0xc0f03021931264c,0x1e0f16742d8c6094,0x221264c32994f078,0x1806068342150a78,0x180c08e475851c30,0xcc66]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_15 : List (List Nat) := [[w142,w150,w170,w213,w243],[w142,w150,w170,w192,w213,w244],[w7,w142,w150,w170,w192,w213],[w142,w150,w170,w190,w192,w213],[w142,w150,w190,w192,w213],[w57,w142,w150,w192,w213],[w142,w150,w170,w213,w220],[w142,w150,w170,w192,w213,w228],[w63,w142,w150,w170,w192,w213],[w142,w150,w170,w213,w230],[w142,w150,w170,w192,w213,w235],[w48,w142,w150,w170,w192,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_15 : LevelN true n63_T 5 n63_d5_15 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x19cce301819d0430,0x20904824aa1ac830,0x21a2203019309882,0x1311e4c3458abe03,0x23c60884297c6043,0x130be5f3c1e2d030,0x2150a78440c8648f,0x5a52c30300c0d068,0xc07e3f301812c96,0xc2d36a180c06082,0x20904824110d0d6b,0x21a54300180c984c,0x2212e70135aed003,0x5b49870381c2d897,0xc8687261a0e070,0xd0f0c1c0b2dc03,76]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_16 : List (List Nat) := [[w150,w170,w192,w213,w215,w236],[w150,w170,w192,w210,w213,w236],[w4,w150,w192,w213,w242],[w4,w5,w150,w192,w213],[w4,w150,w170,w192,w209,w213],[w4,w12,w150,w170,w192,w213],[w3,w4,w150,w192,w213],[w1,w4,w150,w192,w213],[w4,w150,w170,w192,w213,w215],[w4,w150,w170,w192,w210,w213],[w4,w150,w170,w213,w230],[w4,w150,w170,w192,w213,w235]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_16 : LevelN true n63_T 5 n63_d5_16 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0xbc4a2c970a04a2f,0x98582635218016f,0x216de2613264f030,0x98f0783c1e0f02f,0x275386c361e0f170,0x234c0304f1e10a85,0x1550a85132344c8d,0x1b4c0602a956e285,0x2180855b909a846d,0x214aa784f474ab73,0x1804c552a954ab71,0x180c0265089942a1,0x5c0f02642a78dc6e,0x984ca22f89938a2,0x5d4aa6f3797cbf74,0x156ec26135d26628,0x2693c70131a90c04,0x154e070381c13426,0x4347404021190e9c]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_17 : List (List Nat) := [[w4,w48,w150,w170,w192,w213],[w139,w150,w170,w213,w236],[w150,w170,w209,w213,w230,w236],[w12,w150,w170,w213,w230,w236],[w141,w150,w170,w192,w213,w236],[w121,w150,w170,w192,w213,w236],[w147,w150,w170,w192,w213,w236],[w150,w170,w192,w209,w213,w242],[w150,w170,w192,w212,w213,w236],[w13,w150,w170,w192,w213,w236],[w147,w150,w192,w213,w236,w242],[w147,w150,w192,w213,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_17 : LevelN true n63_T 5 n63_d5_17 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x1c0e07012a700887,0x28c4c26060250e51,0x5b6cca312a9146a3,0x95482512a9146a3,0xbc4a4e528409c2f,0x5444b0b048045e25,0x944a87050046d6e,0x1e84a030cddcf001,0xbd4e4e341e84a26,0x4d4a0a5002a04a4e,0x1e85e780e5e0e62f,0x1e04a683d0944a26,0x17d0a883c1e0f579,0x17cbf592f97cf47a,0x98f279b8098be5f,0x5eef47a]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_18 : List (List Nat) := [[w150,w192,w209,w213,w242],[w7,w150,w192,w213,w242],[w150,w192,w212,w213,w236,w242],[w13,w150,w192,w213,w236,w242],[w145,w150,w192,w213,w236],[w5,w150,w213,w243],[w148,w150,w170,w213,w236],[w150,w170,w209,w213,w243],[w11,w150,w170,w192,w213,w236],[w150,w192,w213,w233,w236],[w150,w170,w192,w209,w213,w244],[w149,w150,w170,w192,w213,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_18 : LevelN true n63_T 5 n63_d5_18 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0xc2857abe0c2a4a7,0x2a860a7271ecf6a9,0xc0f8aabf09afa30,0x9af753558bc5ea9,0x144c2655a24fc7e,0xbe6c2617aa44a1c,0x5fd588517898e6a9,0x180c0603c6010a85,0x180c060ae182a8ac,0x6044cac1a0d2e226,0x19cce673399d58ac,0x19cce80402010181,0x577055a3399cce67,0x984c26136104d83,0x950426182044c26,0x2188682410301225,0x5790683418984c83,0x984c261320d0683,0x5144c26c2e104c26,0x19c6067136170c30,0xc15e3027138ce30,0xc0080b430945e4f,0xc04b87aaaa30d7c,0x2a060a8129d4eb72,0xe2009c44500c05,0x9aac26]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_19 : List (List Nat) := [[w143,w150,w170,w192,w213,w236],[w7,w12,w150,w170,w192,w213],[w138,w150,w170,w192,w213,w236],[w150,w171,w192,w213,w236],[w17,w150,w192,w236,w241],[w17,w41,w150,w192,w236,w238],[w17,w150,w192,w236,w238],[w1,w17,w150,w192,w236],[w17,w41,w150,w179,w192,w236],[w17,w150,w190,w192,w236],[w4,w17,w142,w170,w192],[w17,w142,w150,w170,w192,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_19 : LevelN true n63_T 5 n63_d5_19 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x5f84cb1a380d0c0a,0x244a2f8f6271026,0x1404b8a1855c0915,0x180a5012dcc6158,0x15b1230280c0ec76,0x174f2b259158ac5f,0x170b8602e2d08eb3,0x175148a598d16cb6,0x22d68795a174bab4,0x170de9b2f974b8b4,0xc8ba792f8c86432,0x2e170065b81564b2,0x191229f4fa7c0604,0x8eb55a8b0c864]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_20 : List (List Nat) := [[w17,w142,w150,w192,w242],[w5,w17,w142,w150,w192],[w17,w142,w150,w170,w190,w192],[w17,w142,w150,w190,w192],[w17,w57,w142,w150,w192],[w17,w150,w170,w195,w236],[w4,w17,w150,w192,w242],[w4,w5,w17,w150,w192],[w3,w4,w17,w150,w192],[w1,w4,w17,w150,w192],[w4,w17,w150,w170,w195],[w17,w147,w150,w170,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_20 : LevelN true n63_T 5 n63_d5_20 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x2d4ca652f994ca65,0x2e974b25962d6cb9,0x198cc665b2d964b7,0xc96e8e472ed6a60,0x2c96a5f190c86432,0xfc7e3f592c96e3f,0x2d96c325b9807e3f,0xa050284b2596cb5,0xa178bc5e0a05028,0x6353e9f4fa7f189f,0x1b9329f5f2d57846,0x1b0d85f362c8de47,0x2d8dcb237e393eb2,0x6351a9f332d57e6f,0x2f56c6e369b51a8d,0x2f4debf301b71eb6,0x63d6cbd371bb206e,0x645429f5027d7abd,0x1bcdcbf301b942a1,0x27d449fc72c93e6f,0xa0505f37a893e9b,0x27d3f914fa7d789f,0x2f05028140a08c6a,0x2d0063200e493ebc,0x16e9f]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_21 : List (List Nat) := [[w17,w147,w150,w192,w236,w242],[w17,w147,w150,w192,w236],[w17,w145,w150,w192,w236],[w41,w105,w150,w180,w192,w236],[w34,w41,w105,w150,w192,w236],[w25,w105,w150,w170,w192,w236],[w105,w150,w170,w192,w200,w236],[w34,w105,w142,w150,w170,w192],[w105,w150,w170,w192,w222,w236],[w105,w132,w150,w170,w192,w236],[w34,w105,w150,w177,w192,w236],[w89,w94,w105,w150,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_21 : LevelN true n63_T 5 n63_d5_21 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x1e4f2b75a27c8ebe,0x2c8bab42f9e4f279,0x2c964b23d2cd6e56,0xd068341a6393eb2,0x64cb8b65991cc034,0x27d6cb65b2b16c5d,0x43c041fca2b1598f,0x108839501c40361f,0xa03e1b89000c511,0x1749b13241db2ac2,0x15cdc5b]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_22 : List (List Nat) := [[w37,w94,w105,w150,w192,w236],[w105,w150,w170,w192,w208,w236],[w16,w105,w150,w170,w192,w236],[w105,w125,w150,w192,w236],[w27,w105,w150,w184,w192,w236],[w4,w105,w150,w184,w192],[w105,w119,w150,w192,w205,w236],[w41,w105,w150,w192,w205,w236],[w105,w135,w150,w170,w192,w236],[w4,w105,w150,w170,w192,w205],[w105,w150,w153,w192,w236],[w87,w105,w150,w170,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_22 : LevelN true n63_T 5 n63_d5_22 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x7c36282d9bcaeb3,0x158ba1f3cc5a2a69,0x1b97c298bb1188b3,0x6346f621b2306f,0x47c091d8e000051b,0x2ccacc462174f256,0xcc5]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_23 : List (List Nat) := [[w41,w87,w105,w150,w192,w236],[w87,w105,w150,w192,w236],[w86,w105,w150,w170,w192,w236],[w104,w105,w150,w170,w192,w236],[w105,w108,w119,w150,w192,w236],[w105,w124,w150,w192,w236],[w21,w105,w150,w170,w192,w236],[w79,w105,w150,w170,w192,w236],[w44,w105,w150,w170,w192,w236],[w105,w110,w150,w192,w236,w238],[w21,w41,w105,w150,w192,w236],[w105,w150,w192,w196,w236,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_23 : LevelN true n63_T 5 n63_d5_23 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x318b9202e9716634,0x32508849101a42c6,0x32592b32495892c9,0x854480d48c0000,0xd2154900402]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_24 : List (List Nat) := [[w41,w79,w105,w150,w192,w236],[w41,w83,w105,w150,w192,w236],[w32,w41,w105,w150,w192,w238],[w33,w41,w105,w150,w192,w236],[w32,w105,w150,w192,w238],[w41,w105,w150,w188,w192,w236],[w41,w105,w150,w192,w232,w236],[w41,w105,w150,w179,w192,w243],[w41,w105,w150,w181,w192,w236],[w41,w85,w105,w150,w192,w236],[w41,w44,w105,w150,w192,w236],[w44,w105,w150,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_24 : LevelN true n63_T 5 n63_d5_24 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x16dacd6a0b543e5c,0x361b08a450a916d7,0x171aad56ed11b743,0xd56aa29145d]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_25 : List (List Nat) := [[w41,w105,w108,w150,w192,w236],[w105,w107,w150,w192,w236,w242],[w5,w105,w107,w150,w192,w236],[w27,w105,w150,w170,w173,w192],[w6,w27,w105,w150,w170,w192],[w27,w105,w150,w174,w192,w236],[w23,w105,w150,w170,w192,w237],[w5,w23,w27,w105,w150,w192],[w0,w105,w150,w170,w192,w198],[w0,w5,w27,w105,w150,w192],[w27,w105,w150,w192,w231,w236],[w26,w105,w150,w170,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_25 : LevelN true n63_T 5 n63_d5_25 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x7dbe43a48a85396,0x35d1ad7cc65e974a,0x665ac8e6b37f2f4c,0x703269d4d]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_26 : List (List Nat) := [[w105,w150,w170,w192,w201,w236],[w26,w105,w150,w192,w236,w242],[w105,w150,w192,w201,w236,w242],[w27,w105,w145,w192,w236],[w28,w105,w150,w170,w192,w236],[w80,w105,w150,w170,w192,w236],[w5,w105,w150,w192,w220],[w64,w105,w150,w170,w192,w236],[w105,w139,w142,w170,w192,w236],[w84,w105,w142,w150,w170,w192],[w35,w105,w142,w150,w170,w192],[w84,w105,w142,w150,w192,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_26 : LevelN true n63_T 5 n63_d5_26 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0xc4361b80e59c0e1,0x494542acc8ab3031,0xc5599a562b2a8ac,0x49c361f002b1599b,0x4a1c4e271389b6db,0x35daed74723ac28e,0x106ca1a1f8a5acd7,0x324cae6208a9cb66,73]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_27 : List (List Nat) := [[w65,w105,w150,w192,w242],[w35,w105,w142,w150,w192,w242],[w85,w105,w142,w150,w170,w192],[w28,w105,w142,w150,w170,w192],[w75,w105,w142,w150,w170,w192],[w31,w105,w142,w150,w170,w192],[w75,w105,w142,w150,w190,w192],[w31,w105,w142,w150,w190,w192],[w57,w105,w150,w192,w220],[w80,w105,w142,w150,w170,w192],[w81,w105,w142,w150,w170,w192],[w64,w105,w142,w150,w170,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_27 : LevelN true n63_T 5 n63_d5_27 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x3a31767328c5cee7,0x6540603ce67082e8,0x381c0c9194a88441,0x4b1c4e271389b6db,0x35daed74b25ad296,0x5b07e1a150a5acd7,65]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_28 : List (List Nat) := [[w105,w139,w142,w170,w192],[w39,w105,w106,w150,w192,w236],[w18,w105,w150,w170,w192,w236],[w77,w105,w150,w170,w192,w236],[w46,w105,w150,w192,w195,w236],[w5,w105,w150,w192,w195],[w4,w105,w147,w192],[w4,w105,w145,w192],[w4,w105,w108,w150,w170,w192],[w4,w105,w150,w176,w192],[w4,w39,w105,w106,w150,w192],[w4,w39,w105,w150,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_28 : LevelN true n63_T 5 n63_d5_28 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0xa882e974db5d32d,0x2cdd2e67310530d0,0x631b0d5144b8006f,0x3af3ad875b61b0c9,0x2351aa275b61aceb,0x359acd66b6351b9e,0x390542a150a854d7,0xa8542a150743a1d,0x5c261a3d1687419f,0x6a751a7d36971da4,0xc46244150a8542a,0xa8542ace8a85431,0x5c663aed6eb357aa,0x6d367b2d8ec31faf,0x274926f249b99229,0xa8dc6f37325929d,0x6f99310dec4]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_29 : List (List Nat) := [[w4,w18,w105,w150,w170,w192],[w3,w105,w150,w192,w195],[w4,w77,w105,w150,w170,w192],[w4,w46,w105,w150,w192,w195],[w4,w46,w105,w150,w192],[w4,w81,w105,w150,w170,w192],[w95,w105,w150,w170,w192,w236],[w105,w150,w159,w170,w192,w236],[w93,w105,w150,w170,w192,w236],[w105,w150,w170,w192,w206,w236],[w105,w150,w163,w170,w192,w236],[w105,w150,w170,w192,w223,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_29 : LevelN true n63_T 5 n63_d5_29 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x675b0eb75bae6604,0x6d542a1513add6eb,0x35dacd66b35b22a1,0x288df926ab60502a,0x28992c9648a9d66e,0x400009a97402a2,0x189c427729eaee03]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_30 : List (List Nat) := [[w105,w109,w150,w170,w192,w236],[w105,w131,w150,w170,w192,w236],[w93,w105,w150,w192,w236,w242],[w105,w150,w192,w206,w236,w242],[w84,w105,w147,w150,w192,w236],[w105,w150,w163,w192,w236,w242],[w105,w150,w192,w223,w236,w242],[w35,w105,w147,w150,w192,w236],[w105,w147,w150,w163,w192,w236],[w71,w105,w147,w150,w192,w236],[w105,w147,w150,w192,w223,w236],[w26,w105,w147,w150,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_30 : LevelN true n63_T 5 n63_d5_30 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x140b36db175e2c9,0x5e0f2f25f0ab6c05,0x75c41d79874f47a,0xa83ba0151276e1d,0x74f47a715e745b6,0x350e0db8a83ba7]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_31 : List (List Nat) := [[w105,w109,w150,w192,w236,w242],[w105,w131,w150,w192,w236,w242],[w105,w145,w150,w162,w192,w236],[w70,w105,w145,w150,w192,w236],[w105,w145,w150,w192,w221,w236],[w24,w105,w145,w150,w192,w236],[w1,w105,w145,w150,w192],[w105,w145,w150,w192,w243],[w32,w105,w145,w150,w192],[w5,w105,w148,w150,w192],[w5,w105,w133,w150,w192],[w92,w105,w150,w170,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_31 : LevelN true n63_T 5 n63_d5_31 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 512 7 [0x6ac3634833c76e5d,0xc735ad7a0f85431,0x105acf0150c7641b,0x3a082310eecdeb7f,0x64f0107739077042,0x4de10d7cdb9dce44,0x6e5b6dc562b302ac,0xa9aed76bab1ae41,0x6e916d66c16dac2a,0x35cb7bb6b16dacd6,0x361b049562b212d8,0x36dcadb72b95caac,0x23b088e9cc29aedb,0x239aed66bb5c548e,0x3c5b0d8513c5b0d6,0x359ac2946a3776d8,0x235acd7]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5_32 : List (List Nat) := [[w105,w150,w165,w170,w192,w236],[w98,w105,w150,w170,w192,w236],[w105,w150,w158,w170,w192,w236],[w105,w118,w133,w150,w192,w236],[w40,w105,w133,w150,w192,w236],[w105,w122,w150,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l5_32 : LevelN true n63_T 5 n63_d5_32 :=
  levelStep_fast (nl := 197) (nx := n63_x4) (hintWords 256 8 [0xd5d85bc9041f1b03,0x7a7a5bc9d857d557,0xc97ab3e05657c91f,0xc9c9]) n63_cfg n63_l4 n63_len4 rfl (by decide +kernel)
def n63_d5 : List (List Nat) := (((((n63_d5_0 ++ n63_d5_1) ++ (n63_d5_2 ++ n63_d5_3)) ++ ((n63_d5_4 ++ n63_d5_5) ++ (n63_d5_6 ++ n63_d5_7))) ++ (((n63_d5_8 ++ n63_d5_9) ++ (n63_d5_10 ++ n63_d5_11)) ++ ((n63_d5_12 ++ n63_d5_13) ++ (n63_d5_14 ++ n63_d5_15)))) ++ ((((n63_d5_16 ++ n63_d5_17) ++ (n63_d5_18 ++ n63_d5_19)) ++ ((n63_d5_20 ++ n63_d5_21) ++ (n63_d5_22 ++ n63_d5_23))) ++ (((n63_d5_24 ++ n63_d5_25) ++ (n63_d5_26 ++ n63_d5_27)) ++ ((n63_d5_28 ++ n63_d5_29) ++ (n63_d5_30 ++ (n63_d5_31 ++ n63_d5_32))))))
theorem n63_l5 : LevelN true n63_T 5 n63_d5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append n63_l5_0 n63_l5_1) (LevelN_append n63_l5_2 n63_l5_3)) (LevelN_append (LevelN_append n63_l5_4 n63_l5_5) (LevelN_append n63_l5_6 n63_l5_7))) (LevelN_append (LevelN_append (LevelN_append n63_l5_8 n63_l5_9) (LevelN_append n63_l5_10 n63_l5_11)) (LevelN_append (LevelN_append n63_l5_12 n63_l5_13) (LevelN_append n63_l5_14 n63_l5_15)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append n63_l5_16 n63_l5_17) (LevelN_append n63_l5_18 n63_l5_19)) (LevelN_append (LevelN_append n63_l5_20 n63_l5_21) (LevelN_append n63_l5_22 n63_l5_23))) (LevelN_append (LevelN_append (LevelN_append n63_l5_24 n63_l5_25) (LevelN_append n63_l5_26 n63_l5_27)) (LevelN_append (LevelN_append n63_l5_28 n63_l5_29) (LevelN_append n63_l5_30 (LevelN_append n63_l5_31 n63_l5_32))))))
def n63_x5 := toC16 n63_d5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len5 : 390 = n63_d5.length := by decide +kernel
def n63_d6_0 : List (List Nat) := [[w105,w150,w192,w236,w242],[w73,w105,w150,w170,w183,w192,w236],[w36,w73,w105,w150,w170,w192,w236],[w73,w105,w150,w170,w192,w204,w236],[w105,w150,w170,w192,w204,w236],[w10,w73,w105,w150,w170,w192,w236],[w10,w105,w150,w170,w192,w236],[w69,w73,w105,w150,w170,w192,w236],[w73,w105,w150,w170,w192,w236,w239],[w2,w73,w105,w150,w170,w192,w236],[w73,w105,w114,w150,w170,w192,w236],[w73,w150,w170,w192,w213,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_0 : LevelN true n63_T 6 n63_d6_0 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 512 7 [0x700a05028140a05,0x140a05028140a05,0x743a1d028140a05,0x743a1d0e8743a1d,0x703a1d0e8743a1d,0x70381c0e070381c,0x4101f0f06c0c1b,0x3dc42220f07c0220,0x89f21e00069f00c,0x140a7d084140a,0x88140005000440a,0x30000a000884422,0x6c3e1b7d86c4422,0x3dc16fe7e87df81f,0x24522a150a5fe21,0x2e00217b8b0122b,0x3dc361f0f86c1301,0x2c5829150a8520a,0x408582c160b0162c,0x4143d04020b40903,0xc5c03070aa0a29,0x41c520d838a84306,0x944a2f000003d08,0x8458fa10be0322f,0xb0342c160683219,0xb0583013098601a,0xb0581a0d424582c,0x10c85886142c,0x430d]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_1 : List (List Nat) := [[w73,w105,w150,w170,w192,w230,w236],[w73,w105,w150,w170,w192,w236,w242],[w73,w105,w150,w192,w236,w242],[w5,w73,w105,w150,w192,w236],[w50,w73,w105,w150,w170,w192,w236],[w73,w105,w150,w170,w192,w236,w243],[w32,w73,w105,w150,w170,w192,w236],[w150,w170,w187,w192,w213,w236],[w105,w126,w150,w170,w192,w236],[w27,w105,w150,w170,w187,w192,w236],[w105,w142,w150,w170,w187,w192,w236],[w105,w142,w150,w170,w187,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_1 : LevelN true n63_T 6 n63_d6_1 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 512 7 [0x7c370a8787c3f0e,0x7a221f0fc40361f,0x409fa1c028140a1d,0x7e2429150a8521c,0x42c0a050e816261f,0x780c1d0e8743a05,0x7862310f06c3c1b,0x180c310287a2831,0xa8523581bf86a06,0x4300c0618818522a,0xa83f168a8c46206,0x460542a8b814541f,0xa634298a86a330d,0xbe2c197f87a391b,0x4786e2c128b23a25,0xbc5e2f00002411f,0x944a1b1786c6e37,0x4846e25178646e2f,0xbc362f0d8bc3619,0x25130946019,0x40200008006e26,0x83e018e8040201,0x200001000040201,0xa854290cc8e4419,0xf43e3e1e8f40229,0x6c3e3e0f8d87c3d,0x6c3f1e9207c3f23,0x108822a9287c3e29,0xc0603208a88229,0x1054038f9080642,0xf64c41208a48441,0xc061a1e8687a3d,0x87272090c7042]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_2 : List (List Nat) := [[w4,w105,w150,w170,w187,w192],[w30,w105,w150,w170,w192,w236],[w32,w105,w150,w170,w187,w192,w236],[w150,w170,w192,w213,w236,w240],[w82,w150,w170,w192,w213,w236],[w105,w119,w150,w192,w213,w236],[w41,w105,w150,w170,w192,w213,w236],[w41,w105,w150,w192,w213,w236],[w27,w105,w150,w170,w213,w236],[w105,w137,w150,w170,w192,w213,w236],[w105,w137,w150,w170,w192,w236],[w10,w105,w150,w170,w192,w213,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_2 : LevelN true n63_T 6 n63_d6_2 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 512 7 [0xa88a44018a8082a,0x1100804020a88a45,0xf47a3d024808804,0xe88804020687a1a,0x11234a08a46,0x683523000448e11,0x11c0000000442329,0xa4542a148403e0f,0x4423211b8448e11,0x11c8e479449c3e47,0x7c521b0f91c3e37,0x4ac4c2a14926541f,0x98592e134b6584b,0x945e261312c4c2c,0x649626000004a2f,0x4c25e2625864964b,0x12c324b0c8a44c29,0xb06000000a49e19,0x966425180be622c,0x4cc9e300c8bc5e30,0x12c60190c8649e4f,0x4d000000c8649e4f,0x13e7137184d89f35,0xc09e30000006030,0xbc022f008c27230,0x40201160045801,0x980251009440201,0x6c5e2f010be6801,0xb0582f9d0bc362f,0x4582c0d0b0342c,0x15c542a2b9444c01,0x7c4a19000967600,0xbc0425014f43f3c,0x6c3e1b298945e02,0x45e0212cf8041f,0x506801f9f87c4a53,0x8042c010b00542,0x8a602298080402,0x68582c164d4052b,0x50c0402160b0342c,0x165b150a8b653,0x243200058b28800,0xb0d0004a25,0x2c580b1602c4c26,0x4b0161905950171e,0x683545160b26c0b,0xb00147a30b0582c,0x1209848b03200,0xb01200808b28a0c,0x24580904824002c,0x7c360b808245809,0xa4180000024361f,0x178582c160a4542a,0x281461a4d20582c,0xb2020b]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_3 : List (List Nat) := [[w105,w142,w150,w170,w192,w213,w236],[w105,w142,w150,w170,w192,w213],[w4,w105,w150,w170,w192,w213,w236],[w4,w105,w150,w170,w192,w213],[w105,w150,w170,w213,w230,w236],[w105,w150,w170,w192,w213,w235,w236],[w48,w105,w150,w170,w192,w213,w236],[w105,w150,w170,w192,w213,w236,w242],[w105,w150,w192,w213,w236,w242],[w5,w105,w150,w192,w213,w236],[w50,w105,w150,w170,w192,w213,w236],[w105,w150,w170,w213,w236,w243]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_3 : LevelN true n63_T 6 n63_d6_3 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 512 7 [0x4b40603180029400,0xa4334c17d2c6003,0x54aa350a7d38534d,0x54c0629150a85243,0xc58031600c6003,0xc0603019a0071f,0x550094f2180c8603,0x56053571490ead55,0xb0342c160b0582c,0x10484412110eb21a,0xbc0026ad0000603,0x570555b150983342,0x5769f37020980804,0xa4542a149184d5e,0x580074f0209abe04,0x58c5562150988d61,0x124004160105804,0x1180804020100855,0xb0582c160b08c04,0x1148846b2068581a,0x40e010020108a44,0x64202f080bc210a,0x940010000bc2000,0x5944a2f9c0404c10,0x94362f0dd92b225,0x2000178943212,0xdce210130943600,0x645e00088443e2f,0x485e25078002400,0xbc0a25028bc3e25,0x704b66000940005,0x644a2f0f86c3e1b,0x16d01f0fd9c5429,0x140a0502c2c0a78,0x144c050e0143805,0x5183969028940a30,0x5aabb500ec083b48,0x704a1c130140b42,0xa8556c150a4536b,0xbc0d6e0f87eda29,0xbede2f030bc5e06,0x145e2f0d8bc362f,0x180c0686018c006,0x980c35030d40c06,0x40c6349a38d46006,0x986a060357aa231,0xa4542a148d46b70,0x644c05000944c00,0xa852141507c541f,0x584c16868590416,0xc02c260b0642c67,0x980016000982c00,0x19c4d711354a8626,0x5c84a25b8098ce26,0x16000a44c29,0x642e29]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_4 : List (List Nat) := [[w105,w150,w170,w192,w209,w213,w236],[w105,w150,w170,w192,w213,w236,w244],[w7,w105,w150,w170,w192,w213,w236],[w12,w105,w150,w170,w192,w213,w236],[w119,w150,w192,w213,w236],[w41,w150,w170,w192,w213,w236],[w41,w150,w192,w213,w236],[w27,w150,w170,w213,w236],[w137,w150,w170,w192,w213,w236],[w10,w150,w170,w192,w213,w236],[w142,w150,w170,w192,w213,w236],[w142,w150,w170,w192,w213]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_4 : LevelN true n63_T 6 n63_d6_4 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 512 7 [0xc26019000640015,0x5ee417005ac5f73,0xaae818278585374,0x2e000c8640018,0xa84d6c9c8982e15,0x602c1617dd89775,0xbc5e2c178b2ea29,0xbc5e2f178bc5e2f,0xbc5e2fbb8bc5e2f,0xb0582c160b0582c,0xb0582c160b0582c,0x144a20100804582c,0x984d7828944a226,0x64a62c160b05f79,0x94322529894a619,0xc04a2612dec4b7a,0xb0582c160bc5e2c,0x94a62f178b0582c,0xbc4a2f2994c5e2f,0x80425178945e25,0x14ca62c178b0a626,0x96f82529894a653,0x6070025bfdf84b7d,0xb0582c160b0582c,0xb0582c160b0582c,0x14ca60201008582c,0x61709832994ca782,0x970e8c160645986,0xb0580005a304b88,0x9b1626c5624002c,0xb0582c160b0598c,0xb0582c160b31a2c,0x638a82c160b0582c,0x648a991c81531e54,0xb33197cb6572993,0xb0582c178944a2f,0xb0582c000001200,0xb0582c180984c30,0x660582cc6978582c,0x66f345ecc8b0582c,0xbc59982f6701209,0xb1f421ce8bc4a25,0xb0583013098602c,0xb0582c16660582c,0x2c17a0cf8873c2c,0x94602f160c043a1,0xc0322f178c04ba2,0xc032192190f4643,0xb0582c1669461a4,0x698602c160b0582c,0x6a461a83410f4e2c,0x10c0603186a86068,0x10c864321eac6043,0xb34c2c186b75830,0x10f6088186bf5c88,0x6c860432190f6243,0xb0582c160b36630,0xb0582c160b0582c,0x6d08668160b0582c,0x6d8d1b53410c8668,0xc0603]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_5 : List (List Nat) := [[w4,w150,w170,w192,w213,w236],[w4,w150,w170,w192,w213],[w150,w170,w213,w230,w236],[w150,w170,w192,w213,w235,w236],[w48,w150,w170,w192,w213,w236],[w150,w170,w192,w213,w236,w242],[w150,w192,w213,w236,w242],[w5,w150,w192,w213,w236],[w50,w150,w170,w192,w213,w236],[w150,w170,w213,w236,w243],[w150,w170,w192,w209,w213,w236],[w150,w170,w192,w213,w236,w244]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_5 : LevelN true n63_T 6 n63_d6_5 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 512 7 [0x984a2f178985830,0x1183219230bf0025,0x9b6e260c8988c26,0xb0582c160b059b8,0x98582c16698602c,0x98abb913098aa46,0x988c46020104dba,0x9b7646231188c26,0x6f53c2cd30b37826,0x1188c464f6f84c26,0x7004dbf131184c46,0xb0582c160b0582c,0xb0582c160b0582c,0x118abc123154582c,0x1009c32af08aa46,0x1c04a2f380bc5e04,0x1c3882551e794799,0x98e1b4d39c04a25,0xbc5e2f178bce1c1,0x945e2f0c8bc5e25,0x405e00178bc5e2f,0x978c26137145e00,0x945e25130944a25,0x6d458251671f1c37,0xbc6e37178bc5fc2,0xbc4a25178945e2f,0xdc4d21128dc2010,0x944a26128c05e2f,0xbc5e2f12f20582c,0xbc5e0000048002f,0x945e30128984a2f,0x954c2fe1edb1ea6,0x945e2f128bc5e2f,0x1e05ea613048242f,0x7244da8c8070f025,0x94382f178b04a2c,0xbc4a2f0e0705e2f,0x945e2f178bc5e25,0x643826028144a2f,0x70321c0c8944a1c,0xbf982512f2c4dca,0x1e3221c3c070382f,0x1e352302fe7cbf9a,0x94f1cee69e37226,0x70380502814f180,0x94381c0e0703826,0x984dcf18070381c,0xbfa42512f4461d0,0xbd0a85178bc5e2f,0xbc5e2f178bc5fd3,0x705e2f178bc5e2f,0x66cc1921a9806a35,0x98c1aa181834060,0xd46a0603018c1ba,0xd46a351af504c35,0xb05825180984c30,0x2b84a190e0bc4a26,0x984a190cab95c26,0x2b84a2f178bc4c25,0x945e2f178986193,0xc15c300a0505e2f,0x20b042641098ce26,0x20b563041e85079c,0x9905d5132084c26,0x19c4c80132010426,0x7504c67338984c67,0x944c6712898ce30,0x9860261309bac30,0x643230000584c00,0xb061945860ef019,0xbd61c5dd8c059d7,0x945e3017f606025,0x32301873c61ca,0x540019580640030,0xc160b0eb0c16015,0xc06030ec93c60af,0x7684dacca92f0826,0x984c4b130b04c2c,0x982c16128bc4a2f,0x9861d997898964b,0x26578c09e30]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_6 : List (List Nat) := [[w7,w150,w170,w192,w213,w236],[w12,w150,w170,w192,w213,w236],[w17,w119,w150,w192,w236],[w17,w41,w150,w170,w192,w236],[w17,w41,w150,w192,w236],[w17,w142,w150,w170,w192,w236],[w17,w142,w150,w170,w192],[w4,w17,w150,w170,w192,w236],[w4,w17,w150,w170,w192],[w17,w150,w170,w192,w236,w242],[w17,w150,w192,w236,w242],[w5,w17,w150,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_6 : LevelN true n63_T 6 n63_d6_6 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 512 7 [0x944a2fed8b05826,0x2e000c8655e2f,0x989626580c03200,0x2bc4c26d6e595f85,0x5c2e26137404c26,0x9860af578984caf,0xbfba2c160c061dc,0xbc5e3012f784a30,0x2c0604b184cc9e30,0x71b7830cb93f0d79,0x13c60180c0c0604f,0x40201187706030,0x40201008040201,0x40201008b00201,0x11c8e47238088e22,0x888e4723f7c8e47,0x884422110884422,0xa251289444422,0x80402010080002,0x640e220091c5802,0x2d5689f5a064a653,0x8844221111c8e22,0x2d08e532394c8e22,0x80402010096847,0x80402010080402,0x11c440201008042c,0x78168532994ca601,0x884422f1f8969e1,0x884422110884422,0x6002994ca653,0xb006030180c0603,0x11c08b50180c0603,0x11c8eb55a79168b5,0x881c220c90c8619,0x8bcab5110884422,0x7a16ab7f3ad7ccb7,0xc06432190c86b5,0xc06030180c0603,0xc06030180c0603,0x2dc09e5110b00603,0x10c87eb5bad7d5e9,0x884422110888643,0x10d6e22110884422,0x2d400040200086b7,0x2d13eb42391d3e03,0x11bd8464f8648fe2,0x10080d110643246,0x880804020105804,0x884422f2ad44422,0x7b93ebdf6a7d3ebd,0x100846231188c9f,0x7bd7e03f28880804,0x7c48c465ffc13e9f,0x100804021188c46,0x100804020100804,0x884422110885804,0x1197a22110884422,0x140a05028148cbd,0x2c88e0500014002f,0x2d045f24ff9964b4,0x11c8e1c238708e22,0x6568145a11c8e47,0x140a4703070321c,0x140a1c028140a05,0x140a05028140a05,0x79d6ab20e2c83805,0x2cbe9f3597b53eb2,0x70381c0e2cbc4b4,0x11c0c470e070381c,0x11c0c06030180c06,0x11c8ff523ad96c47,0x180c052391c8e47,0x180c2f030180c06,0x2d54035500d40c06,0xd46aa0f727d41e8,0x1a8d46a35]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_7 : List (List Nat) := [[w17,w50,w150,w170,w192,w236],[w41,w105,w150,w192,w236,w240],[w27,w105,w150,w170,w192,w236,w240],[w105,w142,w150,w170,w192,w240],[w105,w146,w150,w170,w192,w236],[w34,w105,w150,w170,w192,w236],[w94,w105,w150,w170,w192,w236],[w105,w150,w184,w192,w236],[w105,w150,w170,w192,w205,w236],[w82,w105,w119,w150,w192,w236],[w41,w82,w105,w150,w170,w192,w236],[w41,w82,w105,w150,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_7 : LevelN true n63_T 6 n63_d6_7 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 1024 6 [0x50140500005000,0x27c22088b40bc14,0x2b8ae06405014b4,0x2d4b411c1311c19,0x3004711cb411c9f,0x7c2a07c2a0a801,0x802008024adf6,0xb42d0b45b0085b,0x14c2a14c1a0b41a,0xa82a7e002009f7,0xd2d000004b1f9,0xa429010290a403,0x68030b42d038c1,0x10442104420682d,0xc007e8430a843,0xd2e00c0300c00,0x7c1b0102a00c03,0x65f87ec1906c1f,0x30000300c03,0xb42d00c2d0b40e,0x180a82a0a82a,0x7e000060b506000,0x7dfd06dfc0681a,0xa81b06c2a07c1f,0x60150000006016,0x2d418060184bc4b,0xa9fa308c27dc2a,0x100012c2a0a82a,0x6dfe00c2900004,0x6c1f07dff07c1b,0x40660180019,0x1000010040100d,0xb804010044c404,0xb8040a4290b82e,0x1405014050a429,0x14050140501405,0x14050140501532,0x7cc48081f01405,0x31203310503101f,0x312040a4c40a429,0x14051401f07c50,0xa4500140630c05,0x593313c160a450,0x580027c1600016,0x81a050582905800,0x8202906a0106a07,0xa42907c1b07c1b,0x58000a44f0a418,0x15c1b0045700017,0x6c1b30cc3824c3,0x814510b81a0682e,0x4c30040114457,0x40115c0100534,0xb82e30c57008c3,0x7c1b0a41f8281f,0x16e0b07cc306c1f,0x30c5b07c5b07e0c,0xb80216c5b16c01,0x16e0614c2e0681a,0x8024d40200853,0x2e0b8020085b]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_8 : List (List Nat) := [[w27,w82,w105,w150,w170,w192,w236],[w4,w82,w105,w150,w170,w192],[w82,w105,w150,w170,w192,w230,w236],[w105,w150,w192,w236,w241],[w32,w105,w119,w150,w192,w236],[w105,w110,w150,w170,w192,w236],[w105,w150,w170,w192,w196,w236],[w32,w41,w105,w150,w170,w192,w236],[w41,w105,w110,w150,w192,w236],[w41,w105,w150,w192,w196,w236],[w41,w105,w150,w192,w236,w238],[w105,w150,w192,w236,w238]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_8 : LevelN true n63_T 6 n63_d6_8 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 1024 6 [0x31e030a60183429,0xa4000000d32136,0xb8040a42a0a803,0x11429110040681a,0x118441102911604,0xb8044dc460a608,0x7c1f0a41b07c2e,0x7456074564e20e,0x211df159774e856,0xa85615c560a856,0x741d0741d0a856,0x741d0741d0741d,0x741d0741d0741d,0xa88415c840a884,0x41b0c41b0a884,0x1245706c0115e0f,0x3281b06c4912610,0x144cb15cca0681a,0x124ca12451144cc,0x124491245712449,0x1445115c51328ca,0x334020800207c02,0x20093b00802,0x8070000200400,0x8453c0640000802,0x80290a82a0a419,0x7c593342008002,0x13c0005314ccd,0x338ce338ce33a12,0x33cce3380c3380a,0x68cf03c5333ccf,0x33c1f068ce06811,0xa42a0a82907cd0,0x7c1b07c2984c1f,0x124490a42a06c1f,0x80207c0200849,0x850591642033402,0x4f8200081f0081f,0x14c200080200802,0xa82a16c538553f,0x14cce33c200805b,0x858533445307c53,0x93f0085314c1f,0x3381a338ce33a17,0x16c1f340ce3381a,0x7e141705b0a82a,0x7e162283134c5c,0x7c1f07c1f07c8a,0x9e05f85b3505b,0xc4310c6180082a,0x14e190a81a0c41a,0x1701f0761a14c2a,0x5fd411703117031,0x1702a1708a7845c,0xc42a1702a1705b,0xc4310c4310c431,0xc4310c4310c431,0xa82a228310c431,0x2282a22a1b16c8a,0x7c1d07c2a]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_9 : List (List Nat) := [[w1,w105,w150,w192,w236],[w41,w105,w150,w179,w192,w236],[w41,w105,w150,w192,w236,w243],[w32,w41,w105,w150,w192,w236],[w27,w105,w107,w150,w170,w192,w236],[w105,w107,w150,w170,w192,w236],[w10,w27,w105,w150,w170,w192,w236],[w27,w105,w150,w170,w175,w192,w236],[w9,w27,w105,w150,w170,w192,w236],[w23,w27,w105,w150,w170,w192,w236],[w27,w105,w150,w170,w192,w236,w237],[w0,w27,w105,w150,w170,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_9 : LevelN true n63_T 6 n63_d6_9 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 1024 6 [0x7c1d1741f07c5d,0x7c8b07c1f22c1d,0x745d0745d0c41f,0x22de2175805085d,0x741d16c5d0a85d,0x741d0741d0741d,0x16c8b0a88b0741d,0x7c3116c31350d9,0xa1c0081f07c5b,0x3501a351e36045b,0x16e1d14cd43501a,0x3705b878da07c53,0x8782a0a82a0a8cb,0x14d4387c1f0a81f,0x82a0085314d82,0x32c1a32ccb32e20,0x3285b14c5314c1a,0x8845b07c533785b,0x81f07c5b16e22,0x681a3280216e23,0x124cc14ccb16cca,0x16c5b86c5b864ca,0x16c53328ca14c53,0x510004000b14c53,0xac0b4000b02c1a,0x24000000b02c61,0x280006c1f07c1b,0xa42a0a8290000b,0x896240ac2b0ac2b,0xb00b4002217800,0x89e2661cd107cc7,0x620c707cce144ce,0x8a4cb31e28118cb,0x3302a8a62a62429,0x8ac2a328433298a,0x8b18b]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_10 : List (List Nat) := [[w27,w105,w150,w170,w192,w198,w236],[w27,w105,w150,w170,w192,w236,w242],[w27,w105,w150,w192,w236,w242],[w5,w27,w105,w150,w192,w236],[w27,w50,w105,w150,w170,w192,w236],[w105,w150,w161,w170,w192,w236],[w105,w150,w190,w192,w236],[w105,w150,w170,w192,w220,w236],[w4,w105,w142,w170,w192],[w105,w142,w150,w170,w192,w230,w236],[w105,w142,w150,w170,w192,w242],[w105,w142,w150,w192,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_10 : LevelN true n63_T 6 n63_d6_10 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 1024 6 [0x31e2d6322b0a4de,0x7e2e06c1f07c1b,0x8900531d908bc1f,0x741d0741c01502,0x7e300a42a0a829,0x7191071468c41f,0x741d0741d0701c,0x6cc70c41d0741d,0x31c310c4c706cc7,0x89406074c78c831,0xc4310c43501903,0xaa2c0a8290a62a,0xd5920d5470a42a,0xc4310c4310d435,0xa82a07c350d431,0xc2d00d930741f,0xc0300c0352829,0xb4000100000c29,0x7c1f06c2d00c2d,0xc198cd4d0641b,0x380000c0000c03,0x7432074320a429,0x52c3207c3207c32,0xa43223de40c9a2,0x741d0741d0a432,0x741d0741d0741d,0x741d0741d0741d,0x741d23c1f07c8f,0x7406108420141d,0x10d4c0a48f0a48f,0x14d0004310da3,0x32ccb32ccb32e34,0x6ccb32c0c32c0a,0x388293881f06c1f,0x10c430a4ca8d429,0x581a068cb0a443,0xa82a2e01a05c43,0xa8e300c04068b8,0xa89138c2a0a82a,0xa4640a4642442a,0x53c64390640a864,0xa4e4249e5191a6,0xa4920a4e40a429,0x248e40a8e424829,0x7c1f0a41b07da7,0x108410a81a8de36,0x104651042a10429,0x10403799a810865,0x6c42074298e003,0xc41b06c421041d,0x741d0741d074d9,0x108411081a0741a,0x10c4110c4136893,0x194292f8292fa39,0x6a5501941d1941d,0x194411949379c65,0xa494074290763a,0x763b0c42925029,0x741d0741d0741d,0x24c4124c1d0741d,0x23c]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_11 : List (List Nat) := [[w5,w105,w142,w150,w192],[w105,w142,w150,w170,w192,w243],[w105,w142,w150,w161,w170,w192],[w105,w142,w150,w170,w190,w192],[w105,w142,w150,w190,w192],[w57,w105,w142,w150,w192],[w105,w142,w150,w170,w192,w220],[w105,w142,w150,w170,w192,w230],[w105,w106,w150,w170,w192,w236],[w105,w150,w170,w192,w195,w236],[w4,w105,w150,w192,w242],[w4,w5,w105,w150,w192]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_11 : LevelN true n63_T 6 n63_d6_11 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 1024 6 [0x108422e842108ba,0xc4310c4310c41d,0x198421084210831,0x198311982919829,0x7a0666a95119831,0xa48e0c4290c48e,0xc431238290a635,0x10dab10d520c431,0xa63d00c2a00c43,0x370dc0a429370cb,0x32ccb254de06419,0x10442068cb068cb,0xc030a4ca10442,0xa4030b4030a403,0xc030b42900d53,0xc2d00c030a429,0x10841104420b42d,0x1043210e3e55c43,0x8fc031040310832,0x10842074297a5ae,0x108311084210841,0x681d0741d0741d,0x10442104da0681d,0x10e401044323c42,0x74320a4320a432,0x904321043207432,0x23dea0c9af55032,0x108311081d0a41d,0x741d23c290a48f,0x741d0741d0741d,0x23e421048f0741d,0x108420fc421083f,0xc4310c4310c41d,0xfc421084210831,0xfc310fc290fc29,0x7ac3f6c1550fc31,0xa4960c4290c496,0xc431258290a643,0x10db110d560c431,0xa64400d5700c43,0x90ce20a429388cb,0x10cde10c2910c43,0x68cb32ccb32ccb,0x1044210442068cb,0x10db410d590a4ca,0xaa4500c4100c43,0x104410a442104d0,0x91c41340d034246,0x1081a3401a3401a,0x338433a84310842,0xa82e0102a01042,0x102a0100456804,0xa8030000001004,0x7c1f9201f06c1b,0x10199255b0641b,0x40100403400,0xa82a0102e0b82e,0x1ec1182811828,0x328ca32a4a0015b,0x3280c3280a328ca,0x6c2a06c460a8ca,0x3ac1f92c1f06c1f,0xa8cb9302a3ac2a,0x5446118460a846,0x2e4180681a3281a,0x7429074b90a82a,0xc4442642a0a899,0x741d0741d0741b,0x5746c0746c0746c,0x1146c275ed1b1b9,0x741d0741d0a86c,0x741d9342a0741d,0x274452741d0741d,0x110310c4310c42a,0xa82a2ec311101d,0xa88d0c4290c4bb,0x1106d2342a0aa4c,0xc4310c4311b444,0x1124e0c4440c431,0x1b4311b44411044,0x7b86d6e95e1b431,0x310c4310c4ed]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_12 : List (List Nat) := [[w4,w32,w105,w150,w170,w192],[w4,w105,w106,w150,w170,w192],[w3,w4,w105,w150,w192],[w1,w4,w105,w150,w192],[w4,w105,w150,w170,w192,w195],[w4,w105,w150,w170,w192,w230],[w81,w105,w150,w170,w192,w236],[w105,w139,w150,w170,w192,w236],[w84,w105,w150,w170,w192,w236],[w105,w147,w150,w170,w192,w236],[w35,w105,w150,w170,w192,w236],[w84,w105,w150,w192,w236,w242]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_12 : LevelN true n63_T 6 n63_d6_12 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 1024 6 [0x1242a328293b8cc,0x1019064490a849,0x681a328040a64f,0x1165011429110ca,0x118cb0a44411029,0xa804010ca32846,0xa82e0a80401004,0xa82e0102a0102a,0x10040100457c04,0x94445110440a82e,0x94d621184494845,0x74441102e0b846,0x1106e110441106e,0x110449383111031,0xa86e1104411044,0x284310a8311b82a,0x1b8a10a82a9502a,0x6f5601b8311b831,0xc4310c4a17bc6e,0xa86f0c44411031,0x9341d0a81d1bc45,0xa86f288450a8a2,0x2881d0a81d1bc2a,0x1bc1d1bca20a82a,0x7c06f6f9611bc1d,0xa81d0741d074a2,0x3ac2a950eb0a8ca,0x118cc1182a11846,0x11f11182811828,0x328ca32a5501162,0xa81a3281a328ca,0x110451102a11046,0xa82a32e5795845,0xa8460a845110d0,0x704465902a11445,0x960041140411846,0x68d0068d0340d0,0x118ea1184411044,0x690e0401f110ce,0x12040009641a,0xa8290001104000,0x4071040ef0a42a,0x1c4ef9624507cef,0x43800968003bc1f,0x7c51145c414565,0x144d000401340d0,0x30ce34009020ea,0x340d00a42a0a829,0x340513401f3c0d0,0x144f0340d091e37,0x69100141f3c01f,0x14050140096c1a,0x5a25c0640001414,0x14000180500019,0xa80559805014c3,0x30c2a8e01f30c05,0x25d000c301473,0x724421e41f1e510,0x4010741d07df2,0x74da07c1d0741d,0x74198ba5e06408,0x38311081d00c03,0x7c420741d0741d,0x741d0741d1e81d,0x1e84207c420a82a,0x108421081d10842,0x8b8005a25f0001f,0x1241c046600681a,0x3701f03c491241c,0x701c0541b06c18,0x124490aa3907c49,0x124490704907049,0x4480507c1c0a849,0x5ba62072610741d,0x140506c050141c,0x14050a8055a405,0x98c2a8e8050141f,0xc330c731cc1f]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6_13 : List (List Nat) := [[w105,w147,w150,w192,w236,w242],[w105,w147,w150,w192,w236],[w35,w105,w150,w192,w236,w242],[w105,w145,w150,w192,w236],[w5,w105,w150,w192,w243],[w5,w32,w105,w150,w192],[w85,w105,w150,w170,w192,w236],[w105,w148,w150,w170,w192,w236],[w105,w108,w150,w170,w192,w236],[w105,w133,w150,w170,w192,w236],[w105,w150,w176,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l6_13 : LevelN true n63_T 6 n63_d6_13 :=
  levelStep_fast (nl := 390) (nx := n63_x5) (hintWords 1024 6 [0x7cdcd4480599005,0x741f98c7907c79,0x741d072309941c,0x741b06c420741d,0x741d0747a0741d,0x741d0742a0a81d,0x1e81f1e81d07c1f,0x99c791084210a66,0x7479074799a079,0x1e9f41e5ce5a879,0x7c1d15c790a879,0x747a9aa691e81d,0xc4421081d0741d,0x741d0747a0741d,0x741d0741d0741d,0xa87a0764d0a81d,0x156e9ac0515c7a,0x701f9b01d07630,0x701c0701b06c1c,0x7e660aa3c0701c,0x701c07c1c0702a,0xd26d0d04912449,0xc4340c4310d26e,0x7d43474d6f0d114,0xc45b0d02a0d0ac,0x2b2709bcac0c41b,0x9c42a0c4310c431,0xc4310c4310c41d,0xc4310c4310c632,0x2b0319382a0c431,0x1fe7316cac9c82a,0x36cdc3707f370dc,0x370dc37272370db,0x370dc370dc370dc,0x204d7204dc370dc,0x750355c03520515,0xa8810d4350d481,0x35c3535c350a881,0x35c2a0a8d79d02a,0x70491242912435,0x12449134491244d,0x124499cc49360d8,0x3d8290a4f612449,0x9d429358d60a429,0x3d8d63d8dc0a435,0xd4f60d4353d916,0xa8d60d4d60d435,0x6e760681a45c16,0x60160001b07c1f,0x13c0005c1600000,0x8f6200a8160a816,0x2770002a0a82a,0x754435c51932d17,0x7c1b32c2a10c43,0x30ca32c0906c1f,0x3784332c0300ccb,0x32ccb0a8e532c0e,0xa8cb32ccb10ccb,0x9d02a3942a3942a,0x604b0a41810c43,0x46c1a06a780a418,0x580006c1f07c1b,0x54000001800018,0xa42993c2988e0f,0x46c009e40012c29,0x6e7a3282911846,0x6c1f07e7b07c1b,0x33046030cb32809,0x328ca010043280d,0xa42932846328ca,0xa4f10a4f1328ca,0x1d8c91d84611a75,0x1d81f1d81f1d91c,0x1d81c070760701c,0x3267c07c291d829,0x70c9070c907c1f,0x94029324290a4c9,0x701c0701c124c9,0x1849124050701c,0x1c0701c0701c]) n63_cfg n63_l5 n63_len5 rfl (by decide +kernel)
def n63_d6 : List (List Nat) := (((n63_d6_0 ++ (n63_d6_1 ++ n63_d6_2)) ++ ((n63_d6_3 ++ n63_d6_4) ++ (n63_d6_5 ++ n63_d6_6))) ++ ((n63_d6_7 ++ (n63_d6_8 ++ n63_d6_9)) ++ ((n63_d6_10 ++ n63_d6_11) ++ (n63_d6_12 ++ n63_d6_13))))
theorem n63_l6 : LevelN true n63_T 6 n63_d6 := (LevelN_append (LevelN_append (LevelN_append n63_l6_0 (LevelN_append n63_l6_1 n63_l6_2)) (LevelN_append (LevelN_append n63_l6_3 n63_l6_4) (LevelN_append n63_l6_5 n63_l6_6))) (LevelN_append (LevelN_append n63_l6_7 (LevelN_append n63_l6_8 n63_l6_9)) (LevelN_append (LevelN_append n63_l6_10 n63_l6_11) (LevelN_append n63_l6_12 n63_l6_13))))
def n63_x6 := toC16 n63_d6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len6 : 167 = n63_d6.length := by decide +kernel
def n63_d7_0 : List (List Nat) := [[w73,w105,w150,w170,w192,w236],[w105,w150,w170,w187,w192,w236],[w105,w150,w170,w192,w213,w236],[w150,w170,w192,w213,w236],[w17,w150,w170,w192,w236],[w105,w150,w170,w192,w236,w240],[w82,w105,w150,w170,w192,w236],[w105,w119,w150,w192,w236],[w41,w105,w150,w170,w192,w236],[w41,w105,w150,w192,w236],[w27,w105,w150,w170,w192,w236],[w105,w142,w150,w170,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l7_0 : LevelN true n63_T 7 n63_d7_0 :=
  levelStep_fast (nl := 167) (nx := n63_x6) (hintWords 512 7 [0x780000000003400,0x6c3c1f7c87df01b,0x85fafc7dbe83221,0xaa002a7f8a5fc19,0x3400000005301,0,0x20400,0x68341a0d0680000,0x68341a0d068341a,0x7a061e0d068341a,0x41e0c1e82c103c21,0x848861021,0,0x42800000d800001b,0,0x7c7a1f0d8f4361b,0x687a1f0f8687b0b,0xf61d0d1ec307a37,0x6c0000000f61e2a,0x6c36370d86c361b,0x7c32370d86c361f,0xa43e191bc403e1f,0xdc3e1f1507c3e1f,0xb00000004446e2a,0x810000000,0x2f00000010a,0x640000000000000,0x4480000000640000,0xb2282f898000000,0x6458190c8b22d15,0x468342c8cc605917,0x474591c8d86858fd,0x645f1f0c8bc591e,0x6c5e1f9006c5e19,0x4905f23910bc3f21,0x4983219000000125,0xaa5029938643219,0xb2562f14ca85529,0x6458190c8b25b2c,0x4c45930164bc592e,0x645e2c9a4cc5932,0xbe6c2f0c8645f35,0x4ee742f9cce05f37,0x6678190c8000000,0x2813f9f4f43219,0,0x19000000000,0x50e8422a091c0000,0x51688220c8883222,0x11c32471151e8c22,0x52e9447a4d208e19,0xc8643219,0,0x112,0xa40000148000000,0x12c5b4c150b454c0,0xa85b4e148b69a2d,0xa8342da78a85a2a,0x12d802a600685a2a,0x300522a600a854c0,0x7c541b6007c541b,0xa8324b1492c544b,0x15015064962a,0xb85229000a40000,0x6d8751148685c1a,0x30c3e29a907c5229,0x54c52192786c3629,0xc93c5229,0,0x898000000,0x148000000,0x13c5d56aa8baa8c3,0xa45c29148baae2e,0x30c9ec3acb0c5d58,0xa49e2914b0c5229,0x436010d804524f,0x6571400868021a,0x6aa80115004a341,0x6c361b0d86c341b,0x68341b0d86eb41b,0x68341a0d068341a,0x55b288a8a21a,0x6800020f87eb81f,0x64a61a0d068341b,0x7c32530f87eba1f,0xa43e1f0f8a83e1f,0x6c04020d0083402,0x454041b0d808041f,0x8540229d08052c,0x68341b0d8683555,0x68341a0d068341a,0x6c341a0d068341a,0x14c361b0d87c361b,0x6c361b0f86c361b,0x57c055e298a8a61f,0x580a61a0d868041f,0x58c3f62b087ca61f,0x458041a010680564,0xa980229d0c052d,0x68341a0d0683556,0x14eca530d068341a,0x3f6d368b38001766,0x6d8e1a0c868000b,0x6836c70fdac3f6a,0x5b8556d14db0341a,0x68161a058a6de2a,0x45c320b6382e180b,0x2c32190c82e5c19,0x68341a0d55c174d,0x68341a0c868341a,0x68341a0d068341a,0x5c18e19638658e1a,0x643219b9dc98f71,0x774148000619,0xc34030d00c5229,0xe631b01908070d,0xe9c290180c8744,0x10834290d0a45203,0x7c53750f8a4521b,0xa432430d86c5242,0x683419218a45376,0x68341a0d068341a,0x68341a0d068341a,0x108341abb8a4341a,0x5e452422110c8578,0xa6f6292110af429,0x10c877c1490c8629,0x5229]) n63_cfg n63_l6 n63_len6 rfl (by decide +kernel)
def n63_d7_1 : List (List Nat) := [[w105,w142,w150,w170,w192],[w4,w105,w150,w170,w192,w236],[w4,w105,w150,w170,w192],[w105,w150,w170,w192,w230,w236],[w105,w150,w170,w192,w236,w242],[w105,w150,w192,w236,w242],[w5,w105,w150,w192,w236],[w50,w105,w150,w170,w192,w236],[w105,w150,w170,w192,w236,w243],[w32,w105,w150,w170,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l7_1 : LevelN true n63_T 7 n63_d7_1 :=
  levelStep_fast (nl := 167) (nx := n63_x6) (hintWords 512 7 [0xc34031480efa03,0x470064201c38061a,0x6aee1a21d140732,0x10f004214dfefc42,0x68341a0d10c5381,0x108341a0d068341a,0x60c54000210c8582,0x68521a00010542a,0xa83e2a0d86c5444,0x648c1b2258c3e2a,0x683246150ab082a,0x1034040d010341a,0x12671d02110082a,0x10542a020108d46,0x68341a0d5605204,0x68341a0d068341a,0x68341a0d5dc521a,0x1108846220a8881a,0xa88844c28a8542a,0xa85446230a85386,0xab1004c38a48c46,0xab12440d5dc3404,0x118558b23113142a,0x121e040d0103404,0x11a8e049a4780844,0x68341a0d068341a,0x118898c22068341a,0x40361081841a010,0x426a198f864201b,0x7c3e00080643219,0x405410c687c0010,0x3403e1b6806c3759,0x3431c1f68065a019,0x60af01a6807c3e1a,0x6c361b6863054d0,0x64361b0c86c361b,0x6c361b0d87c361b,0x7c32190c864361b,0x7c3e2a0f87c3e29,0x6c0a05820143a05,0x4880a1b0d8140a1f,0x1454050e5200b38,0xa1f0f8000a29,0x6c3a1d0d86f1e1f,0x76e01d0e0743a1f,0x7c3a2a15076f229,0x683a1f0f8683b90,0x6c361b0f86c361b,0x6c361b0d86c361c,0x703e1b0d87c361b,0x7c3e190e0a4382a,0x6c361bc887c321c,0x4e64605828143a05,0xa40a2a028729205,0x5c43a1cc90143e05,0x770a2a0ede8521d,0x703b630f8772993,0x654381f0e0a4382a,0x18361b0306c361b,0x6f2c1b188c4361b,0x19ee1b0d86c361b,0x1a7524034180c31,0xd45206150186b4a,0xa8637b148c6e431,0xa46b97150d46386,0x7c3e2a0f8002998,0x36834da0f87c0014,0x3dc361f0d8a83e1a,0x2b83e1f1507c32ae,0x51b4140d86c3619,0x494281b0a06c2907,0x5052145752c293b,0x3683e1b6d06c3629,0x36852296d5cdb4ae,0x6c361b0db685429,0x6c361b0f86c361b,0x59961614ab852ae,0x642cdc0b0a82d08,0x6432190b4f03326,0xa80016148585416,0xa9b999150002c2a,0x65961965d9454cb,0x32c542a65df052cb,0x32c542a0d32f342a,0x371b8196e065b81a,0xa72e2a6e370542a,0xa836dc0f8a836dc,0x6432190c864321f,0x643219148643229,0x605229cd8a40018,0x69941a650a45200,0x7c52290d9273829,0x6c36292487c539d,0x6032190c8645219,0x12431110c42430ca,0x6032190c0643218,0x579955b248a43029,0xa59419650659566,0x6492cac38a59429,0x1245229249243249,0x64321914e605249,0xc8643229]) n63_cfg n63_l6 n63_len6 rfl (by decide +kernel)
def n63_d7 : List (List Nat) := (n63_d7_0 ++ n63_d7_1)
theorem n63_l7 : LevelN true n63_T 7 n63_d7 := (LevelN_append n63_l7_0 n63_l7_1)
def n63_x7 := toC16 n63_d7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len7 : 22 = n63_d7.length := by decide +kernel
def n63_d8_0 : List (List Nat) := [[w105,w150,w170,w192,w236]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_l8_0 : LevelN true n63_T 8 n63_d8_0 :=
  levelStep_fast (nl := 22) (nx := n63_x7) (hintWords 512 7 [0x1f0007b8003400,0x65f6007d3e4001b,0x69fc1b7e801f800,0x6a021a0c86a00ff,0x6c35058206a0702,0x6e11070d8643706,0x21819858661509]) n63_cfg n63_l7 n63_len7 rfl (by decide +kernel)
def n63_d8 : List (List Nat) := n63_d8_0
theorem n63_l8 : LevelN true n63_T 8 n63_d8 := n63_l8_0
def n63_x8 := toC16 n63_d8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_len8 : 1 = n63_d8.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n63_L : LowN true n63_R n63_T 9 :=
  lowSearch n63_B n63_l8 (by decide +kernel)

def n67_T : Nat := 0xffee3366ffeaf3ea
def n67_R : List Nat := [0,1,2,3,4,5]
def n67_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8),(4,10,26),(5,2,34)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_B : baseOK n67_T n67_R n67_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_s0 : SliceProp true n67_R n67_T (0xffff0000ffff,9,[0,1,2,3,5],false) :=
  mkSlice (w := 0) n67_B n63_B n63_L (by decide +kernel)
def n67_Z : List SliceD := [(0xffff0000ffff,9,[0,1,2,3,5],false)]
theorem n67_Z_ok : ∀ s ∈ n67_Z, SliceProp true n67_R n67_T s := by
  simp only [n67_Z, List.mem_cons, List.not_mem_nil, or_false]
  intro s h
  subst s
  exact n67_s0
def n67_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[]),(0,[(0,1,2)]),(0,[(2,1,2)]),(0,[(0,1,4)]),(0,[(2,1,4)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(3,0,3)]),(0,[(0,0,4)]),(0,[(1,0,4)]),(0,[(2,0,4)]),(0,[(3,0,4)]),(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(1,1,4)]),(0,[(3,1,4)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(0,[(0,2,4)]),(0,[(3,2,4)]),(0,[(0,3,4)]),(0,[(1,3,4)]),(0,[(2,3,4)]),(0,[(3,3,4)])]
def n67_t : Tabs := (n67_C.map (mkCut true n67_Z),[],[],[1,3,5,6,8,14,15,22,26,33,34,37,38,40,44,50],[0,2,4,10,11,18,20,32,35,36,39,42,46,47,48,52])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_tp : TabsP true n67_R n67_T n67_t :=
  mkTabsP (cutsGood n67_Z_ok (by decide +kernel)) (by decide +kernel)
def n67_PM : List Nat := [2,8,32,64,0x100,0x4000,0x8000,0x400000,0x4000000,0x200000000,0x400000000,0x2000000000,0x4000000000,0x10000000000,0x100000000000,0x4000000000000]
def n67_QM : List Nat := [1,4,16,0x400,0x800,0x40000,0x100000,0x100000000,0x800000000,0x1000000000,0x8000000000,0x40000000000,0x400000000000,0x800000000000,0x1000000000000,0x10000000000000]
def n67_C16 := toC16 n67_t.cuts
def n67_K16 := toC16 (n67_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_cfg : DagCfg true n67_R n67_T n67_E n67_t 41 41 65535 16 16 65536 0x1000100010001000100010001000100010001000100010001000100010001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n67_PM n67_QM n67_C16 n67_K16 := mkDagCfg n67_B n67_tp (by decide +kernel)
def n67_d9_0 : List (List Nat) := [[w105,w150,w170,w192,w236,w245]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_l9_0 : LevelN true n67_T 9 n67_d9_0 :=
  levelStep_fast (nl := 0) (nx := []) (hintWords 64 10 [0x1140f38d30b289,0x82082082481040,0x1170c3595513082,0x8208271b699604,0x81f78619d145082,0x1e30820820828a1,0x82082082908207,0x82082082a279a5]) n67_cfg (LevelN_nil true n67_T 8) rfl rfl (by decide +kernel)
def n67_d9 : List (List Nat) := n67_d9_0
theorem n67_l9 : LevelN true n67_T 9 n67_d9 := n67_l9_0
def n67_x9 := toC16 n67_d9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_len9 : 1 = n67_d9.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n67_L : LowN true n67_R n67_T 10 :=
  lowSearch n67_B n67_l9 (by decide +kernel)


def raw : Nat := 18441734041602028522
def wit : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [5]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 12]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [16, 14]⟩], 17⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 12 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 12 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n67_T) (V := 12) (p0 := 1) (p1 := 11) (p2 := 15) (p3 := 47)
    (by decide +kernel) (by decide +kernel) n67_B n67_L h hlt

end PEqualNP.Outside.V_meta_127103__k12

theorem PEqualNP.Outside.V_meta_127103__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441734041602028522 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441734041602028522 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127103__k12.upper, PEqualNP.Outside.V_meta_127103__k12.lower⟩
