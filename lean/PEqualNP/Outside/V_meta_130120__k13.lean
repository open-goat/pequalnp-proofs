import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_130120__k13
/- SPDX-License-Identifier: Apache-2.0
   Adapted from PEqualNP.Outside.V_meta_127425__k13 (hostiefofostie, PR #146348). -/

namespace Core

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def gateOut (d : Nat) (conj : Bool) (a b : Nat) : Nat :=
  if conj then (a &&& b) &&& d else (a ||| b) &&& d

def inverter (d a : Nat) : Nat := d ^^^ (d &&& a)

def Valid (d a : Nat) : Prop := a &&& d = a

def Nonconstant (d a : Nat) : Prop := a ≠ 0 ∧ a ≠ d

def optional (s : Finset Nat) (keep : Bool) (a : Nat) : Finset Nat :=
  if keep then insert a s else s

inductive Run (d out : Nat) : Nat → Finset Nat → Prop
  | done : Run d out 0 {out}
  | unary {s : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : Run d out s (insert (inverter d a) (optional tail keep a))) :
      Run d out (s+1) (insert a tail)
  | binary {s : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : Run d out s (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      Run d out (s+1) (insert a (insert b tail))

inductive Read (d : Nat) (bank : List Nat) : Nat → Prop
  | zero : Read d bank 0
  | full : Read d bank d
  | mem {a : Nat} : a ∈ bank → Read d bank a

theorem Read.old {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (nc : Nonconstant d v) : v ∈ bank := by
  cases r with
  | zero => exact (nc.1 rfl).elim
  | full => exact (nc.2 rfl).elim
  | mem h => exact h

theorem Read.valid {d v : Nat} {bank : List Nat} (r : Read d bank v)
    (all : ∀ x ∈ bank, Valid d x) : Valid d v := by
  cases r with
  | zero => simp [Valid]
  | full => simp [Valid]
  | mem hv => exact all _ hv

theorem gate_valid (d a b : Nat) (conj : Bool) : Valid d (gateOut d conj a b) := by
  cases conj <;> simp [Valid, gateOut, Nat.and_assoc, Nat.and_self]

theorem not_valid (d a : Nat) : Valid d (inverter d a) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Valid, inverter, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> cases a.testBit i <;> decide

theorem inverter_const {d a : Nat} (nc : Nonconstant d (inverter d a)) : Nonconstant d a := by
  constructor
  · intro e
    apply nc.2
    simp [e, inverter]
  · intro e
    apply nc.1
    simp [e, inverter]

private theorem or_full (d a : Nat) : (d ||| a) &&& d = d := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem gate_simplify {d a b : Nat} (cmp : Bool) (ha : Valid d a) (hb : Valid d b) :
    Nonconstant d (gateOut d cmp a b) →
    a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b →
    gateOut d cmp a b = a ∨ gateOut d cmp a b = b := by
  unfold Valid at ha hb
  intro nc h
  rcases h with h | h | h | h | h
  · subst a
    cases cmp
    · exact Or.inr (by simpa [gateOut] using hb)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst a
    cases cmp
    · exact (nc.2 (by simp [gateOut, or_full])).elim
    · exact Or.inr (by rw [gateOut, if_pos rfl, Nat.and_comm d b, hb, hb])
  · subst b
    cases cmp
    · exact Or.inl (by simpa [gateOut] using ha)
    · exact (nc.1 (by simp [gateOut])).elim
  · subst b
    cases cmp
    · exact (nc.2 (by simp [gateOut, Nat.or_comm a d, or_full])).elim
    · exact Or.inl (by simpa [gateOut] using ha)
  · subst b
    cases cmp <;> exact Or.inl (by simpa [gateOut] using ha)

inductive Step (d : Nat) (old : List Nat) : Nat → Prop
  | existing {a : Nat} : Read d old a → Step d old a
  | unary {a : Nat} : Read d old a → Step d old (inverter d a)
  | binary {a b : Nat} (conj : Bool) : Read d old a → Read d old b → Step d old (gateOut d conj a b)

theorem Step.valid {d z : Nat} {bank : List Nat} (h : Step d bank z)
    (all : ∀ x ∈ bank, Valid d x) : Valid d z := by
  cases h with
  | existing a => exact a.valid all
  | unary a => exact not_valid _ _
  | binary conj a b => exact gate_valid _ _ _ _

private theorem rebuild {S : Finset Nat} {a z : Nat} (hz : z ∈ S) (ha : a ≠ z) :
    optional ((S.erase z).erase a) (decide (a ∈ S)) a = S.erase z := by
  ext x
  by_cases i : a ∈ S
  · by_cases e : x = a
    · subst x
      simp [optional, i, ha]
    · simp [optional, i, e]
  · have no : a ∉ S.erase z := fun hm => i (Finset.mem_of_mem_erase hm)
    simp [optional, i, Finset.erase_eq_of_notMem no]

theorem pull {d target z s : Nat} {bank : List Nat} {S : Finset Nat}
    (all : ∀ a ∈ bank, Valid d a)
    (h : Step d bank z)
    (contains : ∀ x ∈ S, x ∈ z :: bank)
    (nz : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ s+1 ∧ (∀ x ∈ R, x ∈ bank) ∧
      (∀ x ∈ R, Nonconstant d x) ∧ Run d target q R := by
  by_cases old : z ∈ bank
  · exact ⟨s, S, by omega, fun x hx => by
      rcases List.mem_cons.mp (contains x hx) with rfl | hm
      · exact old
      · exact hm, nz, run⟩
  by_cases active : z ∈ S
  · have useful := nz z active
    have prev (w : Nat) (hw : w ∈ S.erase z) : w ∈ bank := by
      rcases List.mem_cons.mp (contains w (Finset.mem_of_mem_erase hw)) with eq | hm
      · exact ((Finset.mem_erase.mp hw).1 eq).elim
      · exact hm
    cases h with
    | existing r => exact (old (r.old useful)).elim
    | unary r =>
      rename_i a
      have nna := inverter_const useful
      have ma := r.old nna
      have az : a ≠ inverter d a := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      let R := (S.erase (inverter d a)).erase a
      refine ⟨s+1, insert a R, le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact ma
        · exact prev x (Finset.mem_of_mem_erase hi)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hi
        · exact nna
        · exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      · refine Run.unary a (decide (a ∈ S)) (by simp [R]) (by simp [R, Ne.symm az]) useful ?_
        rw [show optional R (decide (a ∈ S)) a = S.erase (inverter d a) from rebuild active az,
          Finset.insert_erase active]
        exact run
    | binary cmp ra rb =>
      rename_i a b
      have va := ra.valid all
      have vb := rb.valid all
      have clean : ¬ (a = 0 ∨ a = d ∨ b = 0 ∨ b = d ∨ a = b) := by
        intro hs
        rcases gate_simplify cmp va vb useful hs with eq | eq
        · have na : Nonconstant d a := eq ▸ useful
          exact old (eq.symm ▸ ra.old na)
        · have nb : Nonconstant d b := eq ▸ useful
          exact old (eq.symm ▸ rb.old nb)
      push Not at clean
      have ma := ra.old ⟨clean.1, clean.2.1⟩
      have mb := rb.old ⟨clean.2.2.1, clean.2.2.2.1⟩
      let r := gateOut d cmp a b
      have an : a ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp ma)
      have bn : b ≠ r := fun eq => old ((congrArg (fun x : Nat => x ∈ bank) eq).mp mb)
      let R := ((S.erase r).erase a).erase b
      refine ⟨s+1, insert a (insert b R), le_rfl, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ma
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact mb
        exact prev _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hm
        · exact ⟨clean.1, clean.2.1⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨clean.2.2.1, clean.2.2.2.1⟩
        exact nz _ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))
      · refine Run.binary a b cmp (decide (a ∈ S)) (decide (b ∈ S))
          clean.2.2.2.2 (by simp [R]) (by simp [R]) (by simp [R, r, Ne.symm an, Ne.symm bn]) useful ?_
        change Run d target s (insert r (optional (optional R (decide (b ∈ S)) b) (decide (a ∈ S)) a))
        have restoreB : optional R (decide (b ∈ S)) b = (S.erase r).erase a := by
          by_cases hb : b ∈ S
          · have hb' : b ∈ (S.erase r).erase a :=
              Finset.mem_erase.mpr ⟨Ne.symm clean.2.2.2.2, Finset.mem_erase.mpr ⟨bn, hb⟩⟩
            rw [optional, if_pos (by simpa only [decide_eq_true_eq] using hb)]
            exact Finset.insert_erase hb'
          · have absent : b ∉ (S.erase r).erase a := fun hm => hb (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
            simp [optional, hb, R, Finset.erase_eq_of_notMem absent]
        rw [restoreB, rebuild active an, Finset.insert_erase active]
        exact run
  · refine ⟨s, S, by omega, fun x hx => ?_, nz, run⟩
    rcases List.mem_cons.mp (contains x hx) with eq | h
    · exact (active (eq ▸ hx)).elim
    · exact h

end CircuitNormalization

namespace CircuitNormalization

theorem Run.card_le {d out s : Nat} {ws : Finset Nat} (h : Run d out s ws) :
    ws.card ≤ s + 1 := by
  induction h with
  | done => simp
  | unary a keep new fresh _ child ih =>
    have nt : inverter d a ∉ _ := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep <;> simp [optional, Finset.card_insert_of_notMem, new, nt, na] at ih ⊢ <;> omega
  | binary a b conj ka kb ab an bn fresh _ child ih =>
    have nt : gateOut d conj a b ∉ _ := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d conj a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d conj a b ≠ b := fun e => fresh (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases ka <;> cases kb <;>
      simp [optional, Finset.card_insert_of_notMem, an, bn, ab, nt, ha, hb] at ih ⊢ <;> omega

theorem Run.agree {d out s : Nat} {ws : Finset Nat} (run : Run d out s ws)
    (p n : Nat) (pd : d.testBit p = d.testBit n)
    (agree : ∀ w ∈ ws, w.testBit p = w.testBit n) :
    out.testBit p = out.testBit n := by
  induction run with
  | done => exact agree _ (Finset.mem_singleton_self _)
  | unary a keep an fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have h := agree a (Finset.mem_insert_self _ _)
      simp only [inverter, Nat.testBit_xor, Nat.testBit_and, pd, h]
    · apply agree
      cases keep
      · exact Finset.mem_insert_of_mem hz
      · exact hz
  | binary a b conj ka kb ab an bn fresh good child ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · have ha := agree a (Finset.mem_insert_self _ _)
      have hb := agree b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases conj <;> simp [gateOut, Nat.testBit_and, Nat.testBit_or, pd, ha, hb]
    · apply agree
      cases ka <;> cases kb <;> simp only [optional, Bool.false_eq_true, ite_false, ite_true] at hz
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)
      · exact Finset.mem_insert_of_mem hz
      · rcases Finset.mem_insert.mp hz with rfl | ht
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht)
      · exact hz

inductive GateHistory (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | raw : GateHistory d roots 0 roots
  | step {p : Nat} {bank : List Nat} {z : Nat} :
      GateHistory d roots p bank → Step d bank z → GateHistory d roots (p + 1) (z :: bank)

theorem GateHistory.valid {d p : Nat} {roots bank : List Nat} (h : GateHistory d roots p bank)
    (raw : ∀ z ∈ roots, Valid d z) : ∀ x ∈ bank, Valid d x := by
  induction h with
  | raw => exact raw
  | step _ new ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | inBank
    · exact new.valid ih
    · exact ih _ inBank

theorem GateHistory.reduce {d p s target : Nat} {roots bank : List Nat} {S : Finset Nat}
    (h : GateHistory d roots p bank) (raw : ∀ z ∈ roots, Valid d z)
    (active : ∀ x ∈ S, x ∈ bank) (nontrivial : ∀ x ∈ S, Nonconstant d x)
    (run : Run d target s S) :
    ∃ q R, q ≤ p + s ∧ (∀ x ∈ R, x ∈ roots) ∧ Run d target q R := by
  induction h generalizing s S with
  | raw => exact ⟨s, S, by simp, active, run⟩
  | step prev new ih =>
    obtain ⟨q, R, cost, support, nt, short⟩ :=
      pull (prev.valid raw) new active nontrivial run
    obtain ⟨r, T, smaller, atRoot, final⟩ := ih support nt short
    exact ⟨r, T, by omega, atRoot, final⟩

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def maskGate (d : Nat) (w : List Nat) (g : Gate) : Nat :=
  match g.op, g.inputs with
  | .and, [] => d
  | .or, [] => 0
  | .not, l => inverter d (w.getD (l.headD w.length) 0)
  | .and, [i] => w.getD i 0
  | .or, [i] => w.getD i 0
  | .and, i :: j :: _ => gateOut d true (w.getD i 0) (w.getD j 0)
  | .or, i :: j :: _ => gateOut d false (w.getD i 0) (w.getD j 0)
  | _, _ => 0

private theorem read_masked (d : Nat) {w bank : List Nat}
    (inBank : ∀ x ∈ w, x ∈ bank) (i : Nat) : Read d bank (w.getD i 0) := by
  by_cases hi : i < w.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact .mem (inBank _ (List.getElem_mem _))
  · rw [List.getD_eq_default _ _ (by omega)]
    exact .zero

theorem maskGate_step (d : Nat) {w bank : List Nat} (inBank : ∀ x ∈ w, x ∈ bank) (g : Gate) :
    Step d bank (maskGate d w g) := by
  cases op : g.op
  all_goals try exact .existing .zero
  case and =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.full : Step d bank d)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary true (read_masked d inBank i) (read_masked d inBank j)
  case or =>
    rcases h : g.inputs with _ | ⟨i, _ | ⟨j, js⟩⟩
    · simpa [maskGate, op, h] using (Step.existing Read.zero : Step d bank 0)
    · simpa [maskGate, op, h] using Step.existing (read_masked d inBank i)
    · simpa [maskGate, op, h] using Step.binary false (read_masked d inBank i) (read_masked d inBank j)
  case not =>
    simpa [maskGate, op] using Step.unary (read_masked d inBank (g.inputs.headD w.length))
  all_goals simpa [maskGate, op] using (Step.existing Read.zero : Step d bank 0)

def maskWires (d : Nat) (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [maskGate d l g]) w

theorem maskWires_process (d : Nat) (raw : List Nat) (gs : List Gate) :
    ∀ {p : Nat} {w bank : List Nat}, GateHistory d raw p bank → (∀ x ∈ w, x ∈ bank) →
    ∃ finished, GateHistory d raw (p + gs.length) finished ∧ (∀ x ∈ maskWires d gs w, x ∈ finished) := by
  induction gs with
  | nil => intro p w bank prev supply; exact ⟨bank, by simpa using prev, supply⟩
  | cons g gs ih =>
    intro p w bank prev supply
    let out := maskGate d w g
    have step : GateHistory d raw (p+1) (out :: bank) := .step prev (maskGate_step d supply g)
    have kept : ∀ x ∈ w ++ [out], x ∈ out :: bank := by
      intro x hx
      rcases List.mem_append.mp hx with hm | h
      · exact List.mem_cons_of_mem _ (supply _ hm)
      · simpa only [List.mem_singleton.mp h] using List.mem_cons_self
    obtain ⟨fin, ready, values⟩ := ih step kept
    refine ⟨fin, ?_, values⟩
    rw [show p + (g :: gs).length = p + 1 + gs.length from by simp; omega]
    exact ready

private theorem readBits (w : Option Nat) (k : Nat) :
    (w.getD 0).testBit k = (w.map (·.testBit k)).getD false := by
  cases w <;> simp

theorem maskGate_bit (d : Nat) (g : Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (len : g.inputs.length ≤ 2) :
    (maskGate d w g).testBit i =
      g.op.eval (g.inputs.map fun j => (w.map (·.testBit i)).getD j false) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with op | op | op
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval, hi]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, hi, readBits]
    · simp [h] at len
  · rcases h : g.inputs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · simp [maskGate, op, h, GateOp.eval]
    · simp [maskGate, op, h, GateOp.eval, readBits]
    · simp [maskGate, gateOut, op, h, GateOp.eval, Nat.testBit_and, Nat.testBit_or, hi, readBits]
    · simp [h] at len
  · cases h : g.inputs with
    | nil => simp [maskGate, op, h, GateOp.eval, inverter, List.getD_eq_default, hi]
    | cons a rest => simp [maskGate, op, h, GateOp.eval, inverter, Nat.testBit_xor, Nat.testBit_and, hi, readBits]

theorem maskWires_bits (d : Nat) (gs : List Gate) (w : List Nat) (i : Nat) (hi : d.testBit i = true)
    (fan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    (maskWires d gs w).map (·.testBit i) = (⟨gs, 0⟩ : Circuit).wires (w.map (·.testBit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    have good := fan g List.mem_cons_self
    change (maskWires d gs (w ++ [maskGate d w g])).map (·.testBit i) =
      (⟨gs, 0⟩ : Circuit).wires _
    rw [ih _ (fun t ht => fan t (List.mem_cons_of_mem _ ht))]
    simp [maskGate_bit _ _ _ _ hi good.1 good.2]

end CircuitNormalization

namespace CircuitNormalization

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem circuit_run
    {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k)
    (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ p S, p ≤ C.size ∧ (∀ x ∈ S, x ∈ raw) ∧ Run d out p S := by
  obtain ⟨bank, arrived, supplies⟩ := maskWires_process d raw C.gates GateHistory.raw (fun _ h => h)
  let root := (maskWires d C.gates raw).getD C.output 0
  have target_eq : root = out := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < k
    · have step := maskWires_bits d C.gates raw i ((domain i).mpr hi) fan
      have output := congrArg (fun ws : List Bool => ws.getD C.output false) step
      rw [rawBits ⟨i, hi⟩] at output
      have bits : ((maskWires d C.gates raw).map (·.testBit i)).getD C.output false = root.testBit i := by
        simp [root, readBits]
      rw [bits] at output
      exact output.trans (target ⟨i, hi⟩)
    · have off : d.testBit i = false := by
        cases e : d.testBit i
        · rfl
        · exact (hi ((domain i).mp e)).elim
      have root_masked : Valid d root := by
        by_cases rvalid : C.output < (maskWires d C.gates raw).length
        · apply arrived.valid rawValid
          apply supplies
          dsimp [root]
          rw [List.getD_eq_getElem _ _ rvalid]
          exact List.getElem_mem _
        · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
          simp [Valid, zero]
      have both (a : Nat) (m : Valid d a) : a.testBit i = false := by
        have h := congrArg (fun a => a.testBit i) m
        simpa [Nat.testBit_and, off] using h.symm
      exact (both _ root_masked).trans (both _ masked).symm
  have root_member : root ∈ bank := by
    by_cases rvalid : C.output < (maskWires d C.gates raw).length
    · apply supplies
      dsimp [root]
      rw [List.getD_eq_getElem _ _ rvalid]
      exact List.getElem_mem _
    · have zero : root = 0 := List.getD_eq_default _ _ (by omega)
      exact (nontrivial.1 (target_eq.symm.trans zero)).elim
  have active : ∀ x ∈ ({out} : Finset Nat), x ∈ bank := by
    intro x hx
    rw [Finset.mem_singleton.mp hx, ← target_eq]
    exact root_member
  have nc : ∀ x ∈ ({out} : Finset Nat), Nonconstant d x := by
    intro x hx
    exact (Finset.mem_singleton.mp hx).symm ▸ nontrivial
  obtain ⟨p, S, cost, atRoot, run⟩ := arrived.reduce rawValid active nc Run.done
  exact ⟨p, S, by simpa [Circuit.size] using cost, atRoot, run⟩

end CircuitNormalization
namespace Petersen1887.LiveSensitivity
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def Sense (d out : Nat) (src : Finset Nat) (wire row : Nat) : Prop :=
  d.testBit row = true ∧ ∃ q, d.testBit q = true ∧ out.testBit row ≠ out.testBit q ∧
    ∀ t ∈ src, t ≠ wire → t.testBit row = t.testBit q
def Clash (d out : Nat) (src : Finset Nat) (i j : Nat) : Prop :=
  i ≠ j ∧ ∃ x y, Sense d out src i x ∧ Sense d out src j x ∧
    Sense d out src i y ∧ Sense d out src j y ∧
    (i.testBit x ≠ i.testBit y ∨ j.testBit x ≠ j.testBit y)
def Palette (rel : Nat → Nat → Prop) (src : Finset Nat) (k : Nat) : Prop :=
  ∃ c : Nat → Nat, (∀ t ∈ src, c t < k) ∧ ∀ i ∈ src, ∀ j ∈ src, rel i j → c i ≠ c j
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {S k} (h : Palette R S k) (a : Nat) : Palette R (insert a S) (k+1) := by
  obtain ⟨c,lt,diff⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
private theorem pullPalette {R Q : Nat → Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (h : Palette Q B k) : Palette R A k := by
  obtain ⟨c,lt,diff⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge)⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : Palette (Clash d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    Palette (Clash d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : Palette (Clash d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    Palette (Clash d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
inductive BinRun (d out : Nat) : Nat → Finset Nat → Prop
  | done : BinRun d out 0 {out}
  | unary {b tail} (a : Nat) (keep : Bool) (an : a ∉ tail)
      (fresh : inverter d a ∉ insert a tail) (useful : Nonconstant d (inverter d a))
      (child : BinRun d out b (insert (inverter d a) (optional tail keep a))) :
      BinRun d out b (insert a tail)
  | binary {n tail} (a b : Nat) (c ka kb : Bool) (ab : a ≠ b) (an : a ∉ tail) (bn : b ∉ tail)
      (fresh : gateOut d c a b ∉ insert a (insert b tail)) (useful : Nonconstant d (gateOut d c a b))
      (child : BinRun d out n (insert (gateOut d c a b) (optional (optional tail kb b) ka a))) :
      BinRun d out (n+1) (insert a (insert b tail))
theorem BinRun.oldRun {d out n S} (h : BinRun d out n S) : ∃ s, Run d out s S := by
  induction h with
  | done => exact ⟨0,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨s,run⟩ := ih
    exact ⟨s+1,.binary a b c ka kb ab an bn fresh u run⟩
theorem binRun_of_run {d out s S} (h : Run d out s S) : ∃ b ≤ s, BinRun d out b S := by
  induction h with
  | done => exact ⟨0,le_rfl,.done⟩
  | unary a keep an fresh u _ ih =>
    obtain ⟨b,le,run⟩ := ih
    exact ⟨b,by omega,.unary a keep an fresh u run⟩
  | binary a b c ka kb ab an bn fresh u _ ih =>
    obtain ⟨m,le,run⟩ := ih
    exact ⟨m+1,by omega,.binary a b c ka kb ab an bn fresh u run⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem BinRun.color {d out b S} (h : BinRun d out b S) :
    ∃ k, Palette (Clash d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _ => 0,by simp,?_⟩,by simp⟩
    intro i hi j hj e
    have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
    exact (e.1 eq).elim
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
theorem circuit_palette {C : Circuit} (fan : FanInTwo C)
    {d out k : Nat} {raw : List Nat} {sample : Fin k → List Bool}
    (domain : ∀ i, d.testBit i = true ↔ i < k) (rawValid : ∀ v ∈ raw, Valid d v)
    (rawBits : ∀ i, raw.map (·.testBit i.val) = sample i)
    (target : ∀ i, C.eval (sample i) = out.testBit i.val)
    (masked : Valid d out) (nontrivial : Nonconstant d out) :
    ∃ S : Finset Nat, (∀ x ∈ S, x ∈ raw) ∧ ∃ m,
      Palette (Clash d out S) S m ∧ m + S.card ≤ C.size + 2 := by
  obtain ⟨s,S,sc,sub,run⟩ := circuit_run fan domain rawValid rawBits target masked nontrivial
  obtain ⟨b,bs,count⟩ := binRun_of_run run
  obtain ⟨m,pal,le⟩ := count.color
  exact ⟨S,sub,m,pal,by omega⟩
end Petersen1887.LiveSensitivity
namespace SixInputPrefix
open CircuitNormalization
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Petersen1887.LiveSensitivity
inductive TwoRun (d out : Nat) : Nat → Nat → Finset Nat → Prop
  | done : TwoRun d out 0 0 {out}
  | unary {s u : Nat} {tail : Finset Nat} (a : Nat) (keep : Bool)
      (notTail : a ∉ tail) (fresh : inverter d a ∉ insert a tail)
      (useful : Nonconstant d (inverter d a))
      (child : TwoRun d out s u (insert (inverter d a) (optional tail keep a))) :
      TwoRun d out s (u+1) (insert a tail)
  | binary {s u : Nat} {tail : Finset Nat} (a b : Nat) (conj ka kb : Bool)
      (distinct : a ≠ b) (aNew : a ∉ tail) (bNew : b ∉ tail)
      (fresh : gateOut d conj a b ∉ insert a (insert b tail))
      (useful : Nonconstant d (gateOut d conj a b))
      (child : TwoRun d out s u (insert (gateOut d conj a b) (optional (optional tail kb b) ka a))) :
      TwoRun d out (s+1) u (insert a (insert b tail))
theorem TwoRun.binRun {d out b u : Nat} {S : Finset Nat} (r : TwoRun d out b u S) :
    BinRun d out b S := by
  induction r with
  | done => exact .done
  | unary a k na fresh useful _ ih => exact .unary a k na fresh useful ih
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    exact .binary a b op ka kb ne na nb fresh useful ih
theorem countRun {d out s : Nat} {S : Finset Nat} (r : Run d out s S) :
    ∃ b u, b + u = s ∧ TwoRun d out b u S := by
  induction r with
  | done => exact ⟨0,0,rfl,.done⟩
  | unary a k na fresh useful _ ih =>
    obtain ⟨b,u,count,run⟩ := ih
    exact ⟨b,u+1,by omega,.unary a k na fresh useful run⟩
  | binary a b op ka kb ne na nb fresh useful _ ih =>
    obtain ⟨bb,u,count,run⟩ := ih
    exact ⟨bb+1,u,by omega,.binary a b op ka kb ne na nb fresh useful run⟩
theorem root_live {d out s : Nat} {raw : List Nat} {S : Finset Nat}
    (r : Run d out s S) (sub : ∀ w ∈ S, w ∈ raw)
    (essential : ∀ x ∈ raw, ∃ i j, d.testBit i = d.testBit j ∧ out.testBit i ≠ out.testBit j ∧
      ∀ w ∈ raw, w ≠ x → w.testBit i = w.testBit j) : S = raw.toFinset := by
  ext x
  simp only [List.mem_toFinset]
  refine ⟨sub x, fun xraw => ?_⟩
  by_contra missing
  obtain ⟨i,j,dom,diff,other⟩ := essential x xraw
  exact diff (r.agree i j dom (fun w hw => other w (sub w hw) (fun eq => missing (eq ▸ hw))))
def isStrictAsc : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictAsc (b :: rest)
theorem blt_lt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h
theorem ble_le {a b : Nat} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem ble_false_of_lt {a b : Nat} (h : a < b) : Nat.ble b a = false := by
  cases e : Nat.ble b a with
  | false => rfl
  | true => have := Nat.le_of_ble_eq_true e; omega
theorem not_isEmpty_ne_nil {l : List Nat} (h : (!l.isEmpty) = true) : l ≠ [] := by
  cases l <;> simp at h ⊢
private theorem isStrictAsc_lt_all {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) :
    ∀ x ∈ l, a < x := by
  induction l generalizing a with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
    simp only [isStrictAsc, Bool.and_eq_true] at h
    have hab : a < b := blt_lt h.1
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact hab
    | inr mem => exact Nat.lt_trans hab (ih h.2 x mem)
theorem isStrictAsc_nodup {l : List Nat} (h : isStrictAsc l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    cases rest with
    | nil => exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
    | cons b tail =>
      have hlt := isStrictAsc_lt_all h
      simp only [isStrictAsc, Bool.and_eq_true] at h
      exact List.nodup_cons.mpr ⟨fun mem => Nat.lt_irrefl a (hlt a mem), ih h.2⟩
theorem isStrictAsc_tail {a : Nat} {l : List Nat} (h : isStrictAsc (a :: l) = true) : isStrictAsc l = true := by
  cases l with
  | nil => rfl
  | cons b rest => simp only [isStrictAsc, Bool.and_eq_true] at h; exact h.2
theorem isStrictAsc_cons_of_lt_all {a : Nat} {l : List Nat}
    (hlt : ∀ x ∈ l, a < x) (hl : isStrictAsc l = true) : isStrictAsc (a :: l) = true := by
  cases l with
  | nil => rfl
  | cons b rest =>
    have hab : a < b := hlt b (List.mem_cons_self ..)
    have hblt : Nat.blt a b = true := Nat.ble_eq_true_of_le hab
    simp [isStrictAsc, hblt, hl]
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | w :: ws, m => if m == 0 then [] else if (m &&& 1) == 1 then w :: maskWords ws (m >>> 1) else maskWords ws (m >>> 1)
theorem maskWords_sub {ws : List Nat} {m : Nat} : ∀ x ∈ maskWords ws m, x ∈ ws := by
  induction ws generalizing m with
  | nil => intro x hx; cases hx
  | cons w ws ih =>
    intro x hx
    simp only [maskWords] at hx
    split at hx
    · cases hx
    · split at hx
      · cases List.mem_cons.mp hx with
        | inl h => subst h; exact List.mem_cons_self ..
        | inr h => exact List.mem_cons_of_mem w (ih x h)
      · exact List.mem_cons_of_mem w (ih x hx)
theorem maskWords_strictAsc {ws : List Nat} {m : Nat} (h : isStrictAsc ws = true) :
    isStrictAsc (maskWords ws m) = true := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    simp only [maskWords]
    split
    · rfl
    · split
      · apply isStrictAsc_cons_of_lt_all
        · intro x hx; exact isStrictAsc_lt_all h x (maskWords_sub x hx)
        · exact ih (isStrictAsc_tail h)
      · exact ih (isStrictAsc_tail h)
def full : Nat := 18446744073709551615
def target : Nat := 18446655015575194881
def roots : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,
  18374966859414961920,18446462603027742720,18446744069414584320]
def sample (r : Fin 64) : List Bool := List.ofFn (fun i : Fin 6 => r.val.testBit i.val)
private theorem dom : ∀ i, full.testBit i = true ↔ i < 64 := by
  intro i
  have mask : full = 2^64 - 1 := by decide
  rw [mask,Nat.testBit_two_pow_sub_one]
  simp
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem initial {C : Circuit} (fan : FanInTwo C)
    (rep : ∀ i : Fin 64, C.eval (sample i) = target.testBit i.val) :
    ∃ b u, b+u ≤ C.size ∧ TwoRun full target b u roots.toFinset := by
  have rawValid : ∀ x ∈ roots, Valid full x := by unfold Valid; decide
  have rawBits : ∀ i : Fin 64, roots.map (·.testBit i.val) = sample i := by decide
  obtain ⟨p,S,le,sub,run⟩ := circuit_run fan dom rawValid rawBits rep (by unfold Valid; decide) (by unfold Nonconstant; decide)
  have ess : ∀ x ∈ roots, ∃ i j : Fin 64, target.testBit i.val ≠ target.testBit j.val ∧
      ∀ w ∈ roots, w ≠ x → w.testBit i.val = w.testBit j.val := by decide
  have equal : S = roots.toFinset := root_live run sub (fun x hx => by
    obtain ⟨i,j,ne,other⟩ := ess x hx
    exact ⟨i.val,j.val,((dom i.val).2 i.isLt).trans ((dom j.val).2 j.isLt).symm,ne,other⟩)
  obtain ⟨b,u,c,r⟩ := countRun run
  exact ⟨b,u,by omega,equal ▸ r⟩
end SixInputPrefix
namespace SixInputPrefix
open CircuitNormalization
def insertWord (w : Nat) : List Nat → List Nat
  | [] => [w]
  | h :: t => if w ≤ h then w :: h :: t else h :: insertWord w t
private theorem memInsertWord {w x : Nat} (l : List Nat) :
    x ∈ insertWord w l ↔ x = w ∨ x ∈ l := by
  induction l with
  | nil => simp [insertWord]
  | cons h t ih =>
    by_cases le : w ≤ h
    · simp [insertWord, le]
    · simp [insertWord, le, ih, or_comm, or_left_comm]
def child (l : List Nat) (w a b : Nat) (ka kb : Bool) : List Nat :=
  insertWord w (l.filter (fun v => ((v != a) || ka) && ((v != b) || kb)))
theorem memChild {l w a b ka kb x} :
    x ∈ child l w a b ka kb ↔
      x = w ∨ (x ∈ l ∧ (x ≠ a ∨ ka = true) ∧ (x ≠ b ∨ kb = true)) := by
  simp [child,memInsertWord,Bool.and_eq_true, Bool.or_eq_true,and_assoc]
private theorem unarySet {S : Finset Nat} {l : List Nat} {a w : Nat} {keep : Bool}
    (eq : l.toFinset = insert a S) (missing : a ∉ S) :
    (child l w a a keep keep).toFinset = insert w (CircuitNormalization.optional S keep a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases keep <;> by_cases same : x=a <;> simp_all [CircuitNormalization.optional]
private theorem binarySet {S : Finset Nat} {l : List Nat} {a b w : Nat} {ka kb : Bool}
    (eq : l.toFinset = insert a (insert b S)) (ne : a ≠ b) (na : a ∉ S) (nb : b ∉ S) :
    (child l w a b ka kb).toFinset =
      insert w (CircuitNormalization.optional
        (CircuitNormalization.optional S kb b) ka a) := by
  ext x
  rw [List.mem_toFinset, memChild, ← List.mem_toFinset, eq]
  cases ka <;> cases kb <;> by_cases sa : x=a <;> by_cases sb : x=b <;>
    simp_all [CircuitNormalization.optional,or_comm,or_left_comm]
private theorem childSwap (l : List Nat) (w a b : Nat) (ka kb : Bool) :
    child l w b a kb ka = child l w a b ka kb := by
  simp only [child,Bool.and_comm]
private theorem gateSwap (d a b : Nat) (op : Bool) : gateOut d op b a = gateOut d op a b := by
  cases op <;> simp [gateOut, Nat.and_comm, Nat.or_comm]
def allowed (d : Nat) (l : List Nat) (z : Nat) := z != 0 && z != d && !l.contains z
private theorem accepted {d z} {l : List Nat} (nc : Nonconstant d z) (new : z ∉ l.toFinset) :
    allowed d l z = true := by
  have h : z ∉ l := by simpa using new
  simp [allowed,h,nc.1,nc.2]
def keepFlags := [false,true]
private theorem keepMem (b : Bool) : b ∈ keepFlags := by cases b <;> decide
def unaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a =>
    let z := inverter d a
    if allowed d l z then keepFlags.map (fun k => child l z a a k k) else []
def binaryChildren (d : Nat) (l : List Nat) : List (List Nat) :=
  l.flatMap fun a => l.flatMap fun b =>
    if b < a then keepFlags.flatMap (fun op =>
      let z := gateOut d op a b
      if allowed d l z then keepFlags.flatMap (fun ka => keepFlags.map (fun kb => child l z a b ka kb))
      else []) else []
private theorem uChild {d l a} (ha : a ∈ l) (k : Bool) (pass : allowed d l (inverter d a) = true) :
    child l (inverter d a) a a k k ∈ unaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,?_⟩
  simp only [pass,if_true]
  exact List.mem_map.mpr ⟨k,keepMem k,rfl⟩
private theorem bChildLt {d l a b} (ha : a ∈ l) (hb : b ∈ l) (lt : b<a) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  apply List.mem_flatMap.mpr
  refine ⟨a,ha,List.mem_flatMap.mpr ⟨b,hb,?_⟩⟩
  simp only [lt,if_true]
  apply List.mem_flatMap.mpr
  refine ⟨op,keepMem op,?_⟩
  simp only [pass,if_true]
  exact List.mem_flatMap.mpr ⟨ka,keepMem ka,List.mem_map.mpr ⟨kb,keepMem kb,rfl⟩⟩
private theorem bChild {d l a b} (ha : a ∈ l) (hb : b ∈ l) (ne : a ≠ b) (op ka kb : Bool)
    (pass : allowed d l (gateOut d op a b) = true) :
    child l (gateOut d op a b) a b ka kb ∈ binaryChildren d l := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · have h := bChildLt (d := d) hb ha lt op kb ka (by simpa only [gateSwap d a b] using pass)
    rwa [gateSwap d a b, childSwap] at h
  · exact bChildLt ha hb lt op ka kb pass
theorem nextCase {d out b u : Nat} {S : Finset Nat} {l : List Nat}
    (r : TwoRun d out b u S) (repr : l.toFinset = S) :
    (b=0 ∧ u=0 ∧ l.toFinset={out}) ∨
    (∃ u', u=u'+1 ∧ ∃ t ∈ unaryChildren d l, TwoRun d out b u' t.toFinset) ∨
    (∃ b', b=b'+1 ∧ ∃ t ∈ binaryChildren d l, TwoRun d out b' u t.toFinset) := by
  cases r with
  | done => exact Or.inl ⟨rfl,rfl,repr⟩
  | unary a k na fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inl ⟨_,rfl,_,uChild ha k pass,(unarySet repr na).symm ▸ run⟩)
  | binary a b op ka kb ne na nb fresh nc run =>
    have ha : a ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have hb : b ∈ l := by rw [←List.mem_toFinset,repr]; simp
    have pass := accepted nc (repr ▸ fresh)
    exact Or.inr (Or.inr ⟨_,rfl,_,bChild ha hb ne op ka kb pass,(binarySet repr ne na nb).symm ▸ run⟩)
end SixInputPrefix
namespace SixInputPrefix
structure State where
  words : List Nat
  bin : Nat
  inv : Nat
deriving BEq, DecidableEq
def Possible (d out : Nat) (s : State) : Prop :=
  ∃ b u, b ≤ s.bin ∧ u ≤ s.inv ∧ TwoRun d out b u s.words.toFinset
def doneAt (out : Nat) (s : State) : Bool :=
  s.words.contains out && s.words.all (· == out)
def children (d : Nat) (s : State) : List State :=
  (if s.inv = 0 then [] else (unaryChildren d s.words).map fun t => ⟨t,s.bin,s.inv-1⟩) ++
  (if s.bin = 0 then [] else (binaryChildren d s.words).map fun t => ⟨t,s.bin-1,s.inv⟩)
theorem completeStep {d out : Nat} {s : State} (fits : Possible d out s) :
    doneAt out s = true ∨ ∃ t ∈ children d s, Possible d out t := by
  obtain ⟨b,u,bfit,ufit,run⟩ := fits
  rcases nextCase run rfl with term|⟨u',eq,t,mem,kid⟩|⟨b',eq,t,mem,kid⟩
  · left
    have has : out ∈ s.words := by rw [← List.mem_toFinset,term.2.2]; simp
    have all (x : Nat) (hx : x ∈ s.words) : (x == out) = true := by
      rw [← List.mem_toFinset,term.2.2] at hx
      exact beq_iff_eq.mpr (Finset.mem_singleton.mp hx)
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr has,List.all_eq_true.mpr all⟩
  · right
    have nz : s.inv ≠ 0 := by omega
    let z : State := ⟨t,s.bin,s.inv-1⟩
    refine ⟨z,List.mem_append_left _ ?_,b,u',bfit,?_,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change u' ≤ s.inv-1
      omega
  · right
    have nz : s.bin ≠ 0 := by omega
    let z : State := ⟨t,s.bin-1,s.inv⟩
    refine ⟨z,List.mem_append_right _ ?_,b',u,?_,ufit,kid⟩
    · simp only [nz,ite_false]
      exact List.mem_map.mpr ⟨t,mem,rfl⟩
    · change b' ≤ s.bin-1
      omega
def covered (d out : Nat) (prune next : State → Bool) (s : State) : Bool :=
  prune s || (!doneAt out s && (children d s).all (fun t => prune t || next t))
theorem coveredSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {s : State} (gate : covered d out prune next s = true) : ¬ Possible d out s := by
  rcases Bool.or_eq_true_iff.mp gate with first|rest
  · exact cut _ first
  obtain ⟨notDone,all⟩ := Bool.and_eq_true_iff.mp rest
  intro yes
  rcases completeStep yes with terminal|⟨t,mem,poss⟩
  · simp [terminal] at notDone
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all t mem) with failed|listed
  · exact cut t failed poss
  · exact after t listed poss
theorem layerSound {d out : Nat} {prune next : State → Bool}
    (cut : ∀ s, prune s = true → ¬ Possible d out s)
    (after : ∀ s, next s = true → ¬ Possible d out s)
    {bank : List State} (checks : bank.all (covered d out prune next) = true) :
    ∀ s ∈ bank, ¬ Possible d out s := by
  intro s hs
  exact coveredSound cut after (List.all_eq_true.mp checks s hs)
end SixInputPrefix
namespace MorningSuffix
open CircuitNormalization
def RowLe (s : Finset Nat) (r q : Nat) : Prop :=
  ∀ w ∈ s, w.testBit r = true → w.testBit q = true
def Ranked (d out : Nat) (s : Finset Nat) (nots : Nat) : Prop :=
  ∃ h : Nat → Nat, (∀ r, h r < 2 ^ nots) ∧
    ∀ r q, d.testBit r = true → d.testBit q = true → RowLe s r q →
      h r ≤ h q ∧ (h r = h q → out.testBit r = true → out.testBit q = true)
theorem rank_done (d out : Nat) : Ranked d out {out} 0 := by
  refine ⟨fun _ => 0, by simp, ?_⟩
  intro r q dr dq sub
  exact ⟨le_rfl,fun _ => sub out (Finset.mem_singleton_self _)⟩
private theorem memOpt {s : Finset Nat} {b : Bool} {a w : Nat} :
    w ∈ optional s b a ↔ w ∈ s ∨ (b = true ∧ w = a) := by
  cases b <;> simp [CircuitNormalization.optional,or_comm]
theorem rank_binary {d out a b k : Nat} {ss : Finset Nat} {op ka kb : Bool}
    (prev : Ranked d out (insert (gateOut d op a b) (optional (optional ss kb b) ka a)) k) :
    Ranked d out (insert a (insert b ss)) k := by
  obtain ⟨h,rng,prior⟩ := prev
  refine ⟨h,rng,?_⟩
  intro r q dr dq sub
  apply prior r q dr dq
  intro w hw
  rcases Finset.mem_insert.mp hw with rfl | mem
  · have A := sub a (Finset.mem_insert_self _ _)
    have B := sub b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    cases op <;> simp [gateOut,Nat.testBit_and,Nat.testBit_or,dr,dq] <;> tauto
  · rcases memOpt.mp mem with mem | ⟨_,rfl⟩
    · rcases memOpt.mp mem with base | ⟨_,rfl⟩
      · exact sub w (by simp [base])
      · exact sub _ (by simp)
    · exact sub _ (by simp)
theorem rank_unary {d out a k : Nat} {ss : Finset Nat} {keep : Bool}
    (prev : Ranked d out (insert (inverter d a) (optional ss keep a)) k) :
    Ranked d out (insert a ss) (k+1) := by
  obtain ⟨h,rng,prior⟩ := prev
  let f (r : Nat) := (if a.testBit r then 2^k else 0) + h r
  refine ⟨f,?_,?_⟩
  · intro r
    have hr := rng r
    simp only [f,pow_succ]; split <;> omega
  · intro r q dr dq sub
    have mono := sub a (Finset.mem_insert_self _ _)
    by_cases same : a.testBit r = a.testBit q
    · have child : RowLe (insert (inverter d a) (optional ss keep a)) r q := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | mem
        · simp [inverter,Nat.testBit_xor,Nat.testBit_and,dr,dq,same]
        · rcases memOpt.mp mem with h | ⟨_,rfl⟩
          · exact sub w (by simp [h])
          · exact mono
      obtain ⟨le,stable⟩ := prior r q dr dq child
      simp only [f,same]
      exact ⟨by omega,fun eq => stable (by omega)⟩
    · have ar : a.testBit r = false := by cases e : a.testBit r <;> simp_all
      have aq : a.testBit q = true := by cases e : a.testBit q <;> simp_all
      have hr := rng r
      simp only [f,ar,aq,Bool.false_eq_true,if_false,if_true,zero_add]
      exact ⟨by omega,fun eq => False.elim (by omega)⟩
def successiveDrops (out r : Nat) : List Nat → Nat
  | [] => 0
  | q :: rest => (if out.testBit r && !out.testBit q then 1 else 0) + successiveDrops out q rest
def orderedChain (d : Nat) (s : Finset Nat) (r : Nat) : List Nat → Prop
  | [] => d.testBit r = true
  | q :: rest => d.testBit r = true ∧ RowLe s r q ∧ orderedChain d s q rest
theorem orderedChain_head {d r : Nat} {s : Finset Nat} {xs : List Nat} (hc : orderedChain d s r xs) :
    d.testBit r = true := by cases xs <;> simp_all [orderedChain]
theorem inversion_bound {d out k r : Nat} {s : Finset Nat} {xs : List Nat} (rank : Ranked d out s k)
    (chain : orderedChain d s r xs) : successiveDrops out r xs < 2^k := by
  obtain ⟨h,rng,stable⟩ := rank
  suffices h r + successiveDrops out r xs < 2^k by omega
  induction xs generalizing r with
  | nil => simpa [successiveDrops] using rng r
  | cons q rest ih =>
    obtain ⟨dr,sub,tail⟩ := chain
    have sum := ih tail
    obtain ⟨le,eq⟩ := stable r q dr (orderedChain_head tail) sub
    by_cases drop : out.testBit r = true ∧ out.testBit q = false
    · have ne : h r ≠ h q := by intro e; have := eq e drop.1; simp_all
      simp only [successiveDrops,drop.1,drop.2,Bool.not_false,Bool.and_self,if_true]
      omega
    · have zero : (out.testBit r && !out.testBit q) = false := by cases a : out.testBit r <;> cases b : out.testBit q <;> simp_all
      simp only [successiveDrops,zero,Bool.false_eq_true,if_false,zero_add]
      omega
end MorningSuffix
namespace MorningSuffix
def rowLeB : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | w :: ws, r, q => (!w.testBit r || w.testBit q) && rowLeB ws r q
private theorem rowLeB_mem {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    ∀ w ∈ ws, w.testBit r = true → w.testBit q = true := by
  induction ws with
  | nil => intro w hw; cases hw
  | cons u us ih =>
    simp only [rowLeB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ok
    intro w hw hr
    cases List.mem_cons.mp hw with
    | inl eq =>
      subst eq
      cases ok.1 with
      | inl h => rw [h] at hr; cases hr
      | inr h => exact h
    | inr mem => exact ih ok.2 w mem hr
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  exact rowLeB_mem ok w (List.mem_toFinset.mp hw) hr
theorem chainB_sound {d : Nat} {ws : List Nat} {r : Nat} {xs : List Nat} (ok : chainB d ws r xs = true) :
    orderedChain d ws.toFinset r xs := by
  induction xs generalizing r with
  | nil => exact ok
  | cons q xs ih =>
    simp only [chainB,Bool.and_eq_true_iff] at ok
    exact ⟨ok.1.1,rowLeB_sound ok.1.2,ih ok.2⟩
end MorningSuffix
namespace MorningSuffix
open SixInputPrefix
theorem ranked_of_run {d out b u : Nat} {s : Finset Nat} (run : TwoRun d out b u s) :
    Ranked d out s u := by
  induction run with
  | done => exact rank_done _ _
  | unary _ _ _ _ _ _ ih => exact rank_unary ih
  | binary _ _ _ _ _ _ _ _ _ _ _ ih => exact rank_binary ih
theorem checked_chain_bound {d out b u r : Nat} {ws xs : List Nat}
    (run : TwoRun d out b u ws.toFinset) (h : chainB d ws r xs = true) :
    successiveDrops out r xs < 2^u :=
  inversion_bound (ranked_of_run run) (chainB_sound h)
end MorningSuffix
namespace MorningSuffix
def varies (scope w : Nat) : Bool :=
  let yes := scope &&& w
  yes != 0 && yes != scope
private theorem bit_if_ne_zero {w : Nat} (nz : w ≠ 0) : ∃ r, w.testBit r = true := by
  by_contra! no
  apply nz
  exact Nat.eq_of_testBit_eq (fun i => by simpa using no i)
theorem varies_pair {scope w : Nat} (ok : varies scope w = true) :
    ∃ r q, scope.testBit r = true ∧ scope.testBit q = true ∧ w.testBit r ≠ w.testBit q := by
  obtain ⟨yes,ne⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨r,hr⟩ := bit_if_ne_zero (bne_iff_ne.mp yes)
  rw [Nat.testBit_and,Bool.and_eq_true_iff] at hr
  have neg : ∃ q, scope.testBit q = true ∧ w.testBit q = false := by
    by_contra! no
    apply (bne_iff_ne.mp ne)
    apply Nat.eq_of_testBit_eq
    intro i
    cases e : scope.testBit i <;> simp_all [Nat.testBit_and]
  obtain ⟨q,hq,hv⟩ := neg
  exact ⟨r,q,hr.1,hq,by simp [hr.2,hv]⟩
def sensorEdge (a b : Nat × Nat) : Bool :=
  let shared := a.2 &&& b.2
  varies shared a.1 || varies shared b.1
end MorningSuffix
namespace MorningSuffix
def failureMask (mono : Bool) (pos neg : Nat) := if mono then pos ^^^ (pos &&& neg) else pos ^^^ neg
end MorningSuffix
namespace MorningSuffix.Matrix
open SixInputPrefix
def tile (s : Nat) (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => 2^s * tile s (fun x => f (x+1)) n + f 0
theorem tileBit (s : Nat) (f : Nat→Nat) (bounded : ∀ k, f k < 2^s) (n a p : Nat) (hp : p<s) :
    (tile s f n).testBit (s*a+p) = (decide (a<n) && (f a).testBit p) := by
  induction n generalizing f a with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ (bounded 0)]
    cases a with
    | zero => simp [hp]
    | succ a =>
      have eq : s*(a+1)+p = s+(s*a+p) := by simp [Nat.mul_add,Nat.add_comm,Nat.add_left_comm]
      have ge : ¬ s+(s*a+p)<s := by omega
      simp only [eq,ge,ite_false,Nat.add_sub_cancel_left]
      simpa using ih (fun x=>f (x+1)) (fun k=>bounded _) a
theorem tileMul (s : Nat) (f : Nat→Nat) (n w : Nat) :
    tile s f n * w = tile s (fun x => f x * w) n := by
  induction n generalizing f with
  | zero => simp [tile]
  | succ n ih =>
    simp only [tile,Nat.add_mul,Nat.mul_assoc]
    rw [ih]
def grid (s : Nat) := tile s (fun _ => 1) 64
def clip (w : Nat) := w &&& full
def rowGrid : Nat :=
  let a := 1 ||| (1 <<< 66)
  let b := a ||| (a <<< 132)
  let c := b ||| (b <<< 264)
  let d := c ||| (c <<< 528)
  let e := d ||| (d <<< 1056)
  e ||| (e <<< 2112)
def diagonalGrid : Nat :=
  let a := 1 ||| (1 <<< 65)
  let b := a ||| (a <<< 130)
  let c := b ||| (b <<< 260)
  let d := c ||| (c <<< 520)
  let e := d ||| (d <<< 1040)
  e ||| (e <<< 2080)
theorem rowGrid_eq : rowGrid = grid 66 := by decide +kernel
theorem diagonalGrid_eq : diagonalGrid = grid 65 := by decide +kernel
def rows (w : Nat) := rowGrid * clip w
def diagonal (w : Nat) := (diagonalGrid * clip w) &&& rowGrid
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 66 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/66
  let p:=j % 66
  have hp : p<66 := Nat.mod_lt _ (by decide)
  have pos : 66*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,diagonalGrid_eq,rowGrid_eq,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 66 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 66 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 66*q+0 = 65*q+q := by omega
      rw [align,tileBit 65 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 66 (fun _=>clip w) 64 := by simp [rows,rowGrid_eq,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 66 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget : Nat := rows target &&& cols (full ^^^ target)
theorem sparseTarget_eq : sparseTarget = (rows target &&& cols (full ^^^ target)) := rfl
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<66) :
    (rows w).testBit (66*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 66 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (66*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 66 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
  have f : full.testBit p = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hp]
  cases h : w.testBit q <;> simp [hq,h,f]
theorem witness {mono : Bool} {ws : List Nat} (ok : cuts mono ws = true) :
    ∃ p q, full.testBit p = true ∧ full.testBit q = true ∧ target.testBit p = true ∧ target.testBit q = false ∧
      ∀ w∈ws, (if mono then w.testBit p && !(w.testBit q) else xor (w.testBit p) (w.testBit q)) = false := by
  have ne := bne_iff_ne.mp ok
  obtain ⟨j,hj⟩ : ∃ j, (sparseTarget &&& bad mono ws).testBit j ≠ sparseTarget.testBit j := by
    by_contra! no
    exact ne (Nat.eq_of_testBit_eq no)
  rw [Nat.testBit_and] at hj
  have h : sparseTarget.testBit j=true ∧ (bad mono ws).testBit j=false := by
    cases h1 : sparseTarget.testBit j <;> cases h2 : (bad mono ws).testBit j <;> simp_all
  let q:=j/66
  let p:=j % 66
  have hp0 : p<66 := Nat.mod_lt _ (by decide)
  have eq : 66*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget_eq,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 66 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
  have hq := raw.1
  have hp : p<64 := by
    by_contra! ge
    have no := Nat.testBit_lt_two_pow (x:=clip target) (i:=p) (lt_of_lt_of_le (clipBound target) (Nat.pow_le_pow_right (by decide) ge))
    exact Bool.noConfusion (no.symm.trans raw.2)
  have dom (r : Nat) (hr : r<64) : full.testBit r=true := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  have neg := hit.2
  rw [cbit _ _ _ hq hp,Nat.testBit_xor,dom _ hq] at neg
  refine ⟨p,q,dom _ hp,dom _ hq,by simpa [clipBit _ _ hp] using raw.2,by simpa using neg,?_⟩
  intro w hw
  have clear {vs : List Nat} (h : (bad mono vs).testBit j=false) (inc : w∈vs) :
      (failureMask mono (rows w) (cols w)).testBit j = false := by
    induction vs with
    | nil => simp at inc
    | cons x xs ih =>
      simp only [bad,Nat.testBit_or,Bool.or_eq_false_iff] at h
      rcases List.mem_cons.mp inc with same|rest
      · exact same ▸ h.1
      · exact ih h.2 rest
  have result := clear h.2 hw
  rw [←eq] at result
  cases mono <;> simp only [failureMask,Bool.false_eq_true,ite_false,ite_true,Nat.testBit_and,Nat.testBit_xor,rbit _ _ _ hq hp0,cbit _ _ _ hq hp,clipBit _ _ hp] at result ⊢ <;>
    cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all
theorem cutsSound {s : State} (ok : cuts (s.inv==0) s.words = true) : ¬ Possible full target s := by
  obtain ⟨p,q,dp,dq,op,oq,agree⟩ := witness ok
  rintro ⟨b,u,_,fit,run⟩
  by_cases h : s.inv=0
  · have eu : u=0 := by omega
    subst u
    obtain ⟨rank,bound,stable⟩ := ranked_of_run run
    have le : RowLe s.words.toFinset p q := by
      intro w hw wp
      have f := agree w (List.mem_toFinset.mp hw)
      simpa [h,wp] using f
    have eq : rank p = rank q := by have bp := bound p; have bq := bound q; simp at bp bq; omega
    have cq := (stable p q dp dq le).2 eq op
    simp_all
  · obtain ⟨_,path⟩ := run.binRun.oldRun
    have eo := path.agree p q (dp.trans dq.symm) (by
      intro w hw
      have f := agree w (List.mem_toFinset.mp hw)
      cases a : w.testBit p <;> cases b : w.testBit q <;> simp_all)
    simp_all
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def collapse (stride : Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1,x =>
    let a := collapse stride n x
    a ||| (a >>> (stride*2^n))
theorem collapse_witness {stride n x j : Nat} (hit : (collapse stride n x).testBit j = true) :
    ∃ q < 2^n, x.testBit (stride*q+j)=true := by
  induction n generalizing j with
  | zero => exact ⟨0,by decide,by simpa [collapse] using hit⟩
  | succ n ih =>
    simp only [collapse,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at hit
    rcases hit with h|h
    · obtain ⟨q,hq,yes⟩ := ih h
      exact ⟨q,by rw [Nat.pow_succ];omega,yes⟩
    · obtain ⟨q,hq,yes⟩ := ih h
      refine ⟨q+2^n,by rw [Nat.pow_succ];omega,?_⟩
      simpa [Nat.mul_add,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using yes
def pairTargets : Nat := rows full &&& (rows target ^^^ cols target)
theorem pairTargets_eq : pairTargets = (rows full &&& (rows target ^^^ cols target)) := rfl
def difTable : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, rows w ^^^ cols w) :: difTable ws
theorem difTable_eq (ws : List Nat) : difTable ws = ws.map (fun w => (w, rows w ^^^ cols w)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [difTable, ih]
def except (i : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => if p.1 == i then except i ps else p.2 ||| except i ps
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 66 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => cases mem
  | cons cur tail ih =>
    cases List.mem_cons.mp mem with
    | inl eq =>
      subst eq
      have hne : (w == i) = false := beq_false_of_ne ne
      simp [except, hne, Nat.testBit_or, h]
    | inr later =>
      simp only [except]
      split
      · exact ih later
      · simp only [Nat.testBit_or, Bool.or_eq_true]; exact Or.inr (ih later)
theorem sens_sound {w r : Nat} {ws : List Nat}
    (hit : (sensitive (difTable ws) w).testBit r=true) : Sense full target ws.toFinset w r := by
  simp only [sensitive,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  obtain ⟨q,hq,yes⟩ := collapse_witness hit.1
  have dom (i : Nat) : full.testBit i = true ↔ i<64 := by
    rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one]
    simp
  have hr := (dom r).mp hit.2
  change q<64 at hq
  have atBit (v : Nat) : (rows v).testBit (66*q+r)=v.testBit r ∧ (cols v).testBit (66*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 66 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 66 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (66*q+r) = true ∧ (except w (difTable ws)).testBit (66*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (66*q+r) <;> cases b : (except w (difTable ws)).testBit (66*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets_eq,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws := by
      rw [difTable_eq]; exact List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (66*q+r) = true := by
      rw [Nat.testBit_xor,(atBit v).1,(atBit v).2]
      cases a : v.testBit r <;> cases b : v.testBit q <;> simp_all
    have falseBit := inExcept inside ne d
    rw [good.2] at falseBit
    contradiction
theorem matrixEdge_sound {i j : Nat} {ws : List Nat} (ne : i ≠ j)
    (pass : sensorEdge (i,sensitive (difTable ws) i) (j,sensitive (difTable ws) j) = true) :
    Clash full target ws.toFinset i j := by
  let shared := sensitive (difTable ws) i &&& sensitive (difTable ws) j
  have both (r : Nat) (h : shared.testBit r = true) : Sense full target ws.toFinset i r ∧ Sense full target ws.toFinset j r := by
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp (by simpa only [shared,Nat.testBit_and] using h)
    exact ⟨sens_sound x,sens_sound y⟩
  change varies shared i || varies shared j = true at pass
  rcases Bool.or_eq_true_iff.mp pass with l | h
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair l
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inl diff⟩
  · obtain ⟨r,q,hr,hq,diff⟩ := varies_pair h
    exact ⟨ne,r,q,(both r hr).1,(both r hr).2,(both q hq).1,(both q hq).2,Or.inr diff⟩
def sensList (ds : List (Nat × Nat)) : List Nat → List (Nat × Nat)
  | [] => []
  | w :: ws => (w, sensitive ds w) :: sensList ds ws
def allEdge (a : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | b :: bs => sensorEdge a b && allEdge a bs
def allPairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => allEdge a rest && allPairs rest
private theorem allEdge_sound {a : Nat × Nat} {bs : List (Nat × Nat)} (h : allEdge a bs = true) :
    ∀ b ∈ bs, sensorEdge a b = true := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons b bs ih =>
    simp only [allEdge, Bool.and_eq_true] at h
    intro x hx
    cases List.mem_cons.mp hx with
    | inl eq => subst eq; exact h.1
    | inr mem => exact ih h.2 x mem
private theorem mem_sensList {ds : List (Nat × Nat)} {vs : List Nat} {w : Nat} (hw : w ∈ vs) :
    (w, sensitive ds w) ∈ sensList ds vs := by
  induction vs with
  | nil => cases hw
  | cons v vs ih =>
    cases List.mem_cons.mp hw with
    | inl eq => subst eq; exact List.mem_cons_self ..
    | inr mem => exact List.mem_cons_of_mem _ (ih mem)
private theorem allPairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allPairs (sensList ds vs) = true) :
    ∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true := by
  induction vs with
  | nil => intro i hi; cases hi
  | cons v vs ih =>
    simp only [sensList, allPairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    intro i hi j hj hij
    cases List.mem_cons.mp hi with
    | inl ei =>
      subst ei
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; omega
      | inr mj => exact allEdge_sound hp.1 _ (mem_sensList mj)
    | inr mi =>
      cases List.mem_cons.mp hj with
      | inl ej => subst ej; have := hlt i mi; omega
      | inr mj => exact ih (isStrictAsc_tail hord) hp.2 i mi j mj hij
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  isStrictAsc ws && isStrictAsc vs && Nat.blt (budget+2) (ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    allPairs (sensList (difTable ws) vs)
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at pass
  obtain ⟨⟨⟨⟨ndb,nvb⟩,highb⟩,included⟩,hp⟩ := pass
  have nd := isStrictAsc_nodup ndb
  have nv := isStrictAsc_nodup nvb
  have high := blt_lt highb
  have covered := allPairs_sens nvb hp
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (covered i hi j hj lt)
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
def matrixCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  isStrictAsc ws && Nat.blt (budget+2) (ws.length+vs.length) &&
    allPairs (sensList (difTable ws) vs)
theorem matrixCliqueM_sound {s : State} {mask : Nat}
    (pass : matrixCliqueM s.words mask s.bin = true) : ¬Possible full target s := by
  simp only [matrixCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨ndb,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 2 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  have covered := allPairs_sens nvb hp
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (covered i hi j hj lt)
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (i : vs.toFinset) : Fin m := ⟨c i.val,small i.val (List.mem_toFinset.mpr (included _ (List.mem_toFinset.mp i.property)))⟩
  have injection : Function.Injective color := by
    intro i j equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c i.val = c j.val at eq
    rcases lt_trichotomy i.val j.val with lt|e|gt
    · exact False.elim (distinct (List.mem_toFinset.mp i.property) (List.mem_toFinset.mp j.property) lt eq)
    · exact e
    · exact False.elim (distinct (List.mem_toFinset.mp j.property) (List.mem_toFinset.mp i.property) gt eq.symm)
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  omega
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootState (b u : Nat) : State := ⟨roots,b,u⟩
end MorningSuffix
namespace Petersen1887.LiveSensitivity
def Binate (d out : Nat) (S : Finset Nat) (w : Nat) : Prop :=
  ∃ r q, Sense d out S w r ∧ Sense d out S w q ∧ out.testBit r = out.testBit q ∧ w.testBit r ≠ w.testBit q
namespace MarkedProof
open CircuitNormalization
def MColor (R : Nat → Nat → Prop) (P : Nat → Prop) (S : Finset Nat) (k : Nat) :=
  ∃ c : Nat → Nat, (∀ t∈S, c t<k) ∧ (∀ i∈S, ∀ j∈S, R i j → c i≠c j) ∧ (∀ i∈S, P i → 0<c i) ∧ 0<k
private theorem addColor {R : Nat → Nat → Prop} (ir : ∀ i, ¬R i i)
    {P S k} (h : MColor R P S k) (a : Nat) : MColor R P (insert a S) (k+1) := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  refine ⟨fun i => if i = a then k else c i, ?_, ?_, ?_, by omega⟩
  · intro t ht
    by_cases e : t = a
    · simp [e]
    · have mem := (Finset.mem_insert.mp ht).resolve_left e
      simpa [e] using Nat.lt_succ_of_lt (lt t mem)
  · intro i hi j hj hrel
    by_cases x : i = a <;> by_cases y : j = a
    · subst i; subst j; exact (ir a hrel).elim
    · have mem := (Finset.mem_insert.mp hj).resolve_left y
      simpa [x,y] using Nat.ne_of_gt (lt j mem)
    · have mem := (Finset.mem_insert.mp hi).resolve_left x
      simpa [x,y] using Nat.ne_of_lt (lt i mem)
    · simpa [x,y] using diff i ((Finset.mem_insert.mp hi).resolve_left x)
        j ((Finset.mem_insert.mp hj).resolve_left y) hrel
  · intro i hi mark
    by_cases eq : i=a
    · simpa [eq] using nonzero
    · simpa [eq] using positive _ ((Finset.mem_insert.mp hi).resolve_left eq) mark
private theorem pullPalette {R Q : Nat → Nat → Prop} {P V : Nat → Prop} {A B : Finset Nat} {k : Nat}
    (mu : Nat → Nat) (mapMem : ∀ i ∈ A, mu i ∈ B)
    (mapEdge : ∀ i ∈ A, ∀ j ∈ A, R i j → Q (mu i) (mu j))
    (forward : ∀ i∈A, P i → V (mu i)) (h : MColor Q V B k) : MColor R P A k := by
  obtain ⟨c,lt,diff,positive,nonzero⟩ := h
  exact ⟨fun i => c (mu i), fun i hi => lt _ (mapMem i hi),
    fun i hi j hj edge => diff _ (mapMem i hi) _ (mapMem j hj) (mapEdge i hi j hj edge),
    fun i hi hp => positive _ (mapMem i hi) (forward i hi hp),nonzero⟩
private theorem vary {d out s S t r q} (run : Run d out s S)
    (dr : d.testBit r = true) (dq : d.testBit q = true) (sep : out.testBit r ≠ out.testBit q)
    (others : ∀ z ∈ S, z ≠ t → z.testBit r = z.testBit q) : t.testBit r ≠ t.testBit q := by
  intro equ
  apply sep
  apply run.agree r q (dr.trans dq.symm)
  intro z hz
  by_cases e : z = t
  · simpa [e] using equ
  · exact others z hz e
private def bop (c a b : Bool) := if c then a && b else a || b
private theorem binary_bit {d a b row} (c) (dr : d.testBit row = true) :
    (gateOut d c a b).testBit row = bop c (a.testBit row) (b.testBit row) := by
  cases c <;> simp [gateOut,bop,dr,Nat.testBit_and,Nat.testBit_or]
private theorem inverter_bit {d a row} (dr : d.testBit row = true) :
    (inverter d a).testBit row = !(a.testBit row) := by
  simp [inverter,dr,Nat.testBit_and,Nat.testBit_xor]
private theorem changeLeft (c x y b : Bool) (h : bop c x b ≠ bop c y b) :
    b = c ∧ bop c x b = x := by
  cases c <;> cases x <;> cases y <;> cases b <;> simp_all [bop]
private theorem changeRight (c a x y : Bool) (h : bop c a x ≠ bop c a y) :
    a = c ∧ bop c a x = x := by
  cases c <;> cases a <;> cases x <;> cases y <;> simp_all [bop]
private theorem opt_mem {tail : Finset Nat} {keep : Bool} {a z : Nat} :
    z ∈ optional tail keep a ↔ z ∈ tail ∨ (keep = true ∧ z = a) := by
  cases keep <;> simp [CircuitNormalization.optional, or_comm]
private def Uold (a : Nat) (tail : Finset Nat) := insert a tail
private def Ukid (d a : Nat) (keep : Bool) (tail : Finset Nat) :=
  insert (inverter d a) (optional tail keep a)
private def Bold (a b : Nat) (tail : Finset Nat) := insert a (insert b tail)
private def Bkid (d a b : Nat) (c ka kb : Bool) (tail : Finset Nat) :=
  insert (gateOut d c a b) (optional (optional tail kb b) ka a)
private theorem binary_members {d a b c ka kb tail v} :
    v ∈ Bkid d a b c ka kb tail ↔
    v = gateOut d c a b ∨ v ∈ tail ∨ (kb = true ∧ v = b) ∨ (ka = true ∧ v = a) := by
  simp only [Bkid,Finset.mem_insert,opt_mem,or_assoc]
private theorem unary_members {d a keep tail v} :
    v ∈ Ukid d a keep tail ↔ v = inverter d a ∨ v ∈ tail ∨ (keep = true ∧ v = a) := by
  simp only [Ukid,Finset.mem_insert,opt_mem]
private theorem mapClash {d out : Nat} {S T K : Finset Nat} (mu : Nat → Nat)
    (inj : ∀ i ∈ K, ∀ j ∈ K, Clash d out S i j → mu i ≠ mu j)
    (forward : ∀ i ∈ K, ∀ p, Sense d out S i p → Sense d out T (mu i) p)
    (bits : ∀ i ∈ K, ∀ p q, Sense d out S i p → Sense d out S i q →
      i.testBit p ≠ i.testBit q → (mu i).testBit p ≠ (mu i).testBit q)
    {i j} (hi : i ∈ K) (hj : j ∈ K) (edge : Clash d out S i j) :
    Clash d out T (mu i) (mu j) := by
  have ne := inj i hi j hj edge
  obtain ⟨_,p,q,ip,jp,iq,jq,diff⟩ := edge
  exact ⟨ne,p,q,forward i hi p ip,forward j hj p jp,forward i hi q iq,forward j hj q jq,
    diff.imp (bits i hi p q ip iq) (bits j hj p q jp jq)⟩
private def umap (d a i : Nat) := if i = a then inverter d a else i
private theorem unarySense {d out a row i tail keep} (an : a ∉ tail)
    (gone : i = a → keep = false) (h : Sense d out (Uold a tail) i row) :
    Sense d out (Ukid d a keep tail) (umap d a i) row := by
  obtain ⟨dr,q,dq,sep,same⟩ := h
  refine ⟨dr,q,dq,sep,?_⟩
  intro z hz ne
  rcases unary_members.mp hz with gz | tz | ⟨kept,az⟩
  · subst z
    by_cases hit : i = a
    · exact (ne (by simp [umap,hit])).elim
    · have base := same a (by simp [Uold]) (Ne.symm hit)
      simp [inverter_bit dr,inverter_bit dq,base]
  · apply same z (Finset.mem_insert_of_mem tz)
    intro e
    subst z
    by_cases hit : i = a
    · exact an (hit ▸ tz)
    · exact ne (by simp [umap,hit])
  · subst z
    apply same a (Finset.mem_insert_self _ _)
    intro h
    have v := gone h.symm
    simp [kept] at v
private theorem unaryCore {d out a tail keep k} (an : a ∉ tail)
    (fresh : inverter d a ∉ Uold a tail)
    (pal : MColor (Clash d out (Ukid d a keep tail)) (Binate d out (Ukid d a keep tail)) (Ukid d a keep tail) k) :
    MColor (Clash d out (Uold a tail)) (Binate d out (Uold a tail)) (optional tail (!keep) a) k := by
  let K := optional tail (!keep) a
  have gone (i : Nat) (hi : i ∈ K) : i = a → keep = false := by
    intro eq
    subst i
    rcases opt_mem.mp hi with inT | ⟨dropped,_⟩
    · exact (an inT).elim
    · simpa using dropped
  have old (i : Nat) (hi : i ∈ K) : i ∈ Uold a tail := by
    rcases opt_mem.mp hi with it | ⟨_,it⟩
    · exact Finset.mem_insert_of_mem it
    · exact Finset.mem_insert.mpr (Or.inl it)
  apply pullPalette (umap d a) _ _ _ pal
  · intro i hi
    by_cases hit : i = a
    · simp [umap,hit,Ukid]
    · have it : i ∈ tail := (opt_mem.mp hi).resolve_right (fun h => hit h.2)
      exact unary_members.mpr (by simp [umap,hit,it])
  · intro i hi j hj edge
    apply mapClash (K:=K) (umap d a) _ _ _ hi hj edge
    · intro u hu v hv ev
      have ne := ev.1
      by_cases ua : u = a <;> by_cases va : v = a
      · exact (ne (ua.trans va.symm)).elim
      · simp [umap,ua,va]
        exact fun eq => fresh (eq ▸ old v hv)
      · simp [umap,ua,va]
        exact fun eq => fresh (eq.symm ▸ old u hu)
      · simpa [umap,ua,va] using ne
    · intro u hu p sp
      exact unarySense an (gone u hu) sp
    · intro u _ p q sp sq diff
      by_cases hit : u = a
      · subst u
        simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
      · simpa [umap,hit] using diff
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    refine ⟨r,q,unarySense an (gone i hi) sp,unarySense an (gone i hi) sq,yo,?_⟩
    by_cases hit : i=a
    · subst i
      simpa [umap,inverter_bit sp.1,inverter_bit sq.1] using diff
    · simpa [umap,hit] using diff
private def bmap (d a b : Nat) (c : Bool) (i : Nat) :=
  if i = a ∨ i = b then gateOut d c a b else i
private def core (a b : Nat) (ka kb : Bool) (tail : Finset Nat) :=
  optional (optional tail (!kb) b) (!ka) a
private theorem core_mem {a b ka kb tail i} :
    i ∈ core a b ka kb tail ↔ i ∈ tail ∨ (kb = false ∧ i = b) ∨ (ka = false ∧ i = a) := by
  cases ka <;> cases kb <;> simp [core,opt_mem,or_assoc]
private theorem binaryLift {d out a b row i tail c ka kb s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (goneA : i = a → ka = false) (goneB : i = b → kb = false)
    (child : Run d out s (Bkid d a b c ka kb tail)) (h : Sense d out (Bold a b tail) i row) :
    Sense d out (Bkid d a b c ka kb tail) (bmap d a b c i) row ∧
      (bmap d a b c i).testBit row = i.testBit row ∧
      (i = a → b.testBit row = c) ∧ (i = b → a.testBit row = c) := by
  obtain ⟨dr,q,dq,different,same⟩ := h
  have others : ∀ z ∈ Bkid d a b c ka kb tail, z ≠ bmap d a b c i →
      z.testBit row = z.testBit q := by
    intro z hz ne
    rcases binary_members.mp hz with gz | zt | ⟨keep,zb⟩ | ⟨keep,za⟩
    · subst z
      by_cases inside : i = a ∨ i = b
      · exact (ne (by simp [bmap,inside])).elim
      · have ai : a ≠ i := fun e => inside (Or.inl e.symm)
        have bi : b ≠ i := fun e => inside (Or.inr e.symm)
        have ea := same a (by simp [Bold]) ai
        have eb := same b (by simp [Bold]) bi
        simp [binary_bit c dr,binary_bit c dq,ea,eb]
    · apply same z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem zt))
      intro eq
      subst z
      by_cases inside : i = a ∨ i = b
      · rcases inside with rfl | rfl
        · exact an zt
        · exact bn zt
      · exact ne (by simp [bmap,inside])
    · subst z
      apply same b (by simp [Bold])
      intro bi
      have drop := goneB bi.symm
      simp [keep] at drop
    · subst z
      apply same a (by simp [Bold])
      intro ai
      have drop := goneA ai.symm
      simp [keep] at drop
  refine ⟨⟨dr,q,dq,different,others⟩,?_⟩
  have change := vary child dr dq different others
  by_cases ia : i = a
  · subst i
    have eb := same b (by simp [Bold]) ab.symm
    have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit q) (b.testBit row) := by
      simpa [bmap,binary_bit c dr,binary_bit c dq,←eb] using change
    have fact := changeLeft c _ _ _ g
    exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun _ => fact.1, fun h => (ab h).elim⟩
  · by_cases ib : i = b
    · subst i
      have ea := same a (by simp [Bold]) ab
      have g : bop c (a.testBit row) (b.testBit row) ≠ bop c (a.testBit row) (b.testBit q) := by
        simpa [bmap,binary_bit c dr,binary_bit c dq,←ea] using change
      have fact := changeRight c _ _ _ g
      exact ⟨by simpa [bmap,binary_bit c dr] using fact.2, fun h => (ia h).elim, fun _ => fact.1⟩
    · exact ⟨by simp [bmap,ia,ib], fun h => (ia h).elim, fun h => (ib h).elim⟩
private theorem binaryCore {d out a b c ka kb tail k s} (ab : a ≠ b)
    (an : a ∉ tail) (bn : b ∉ tail) (fresh : gateOut d c a b ∉ Bold a b tail)
    (child : Run d out s (Bkid d a b c ka kb tail))
    (pal : MColor (Clash d out (Bkid d a b c ka kb tail)) (Binate d out (Bkid d a b c ka kb tail)) (Bkid d a b c ka kb tail) k) :
    MColor (Clash d out (Bold a b tail)) (Binate d out (Bold a b tail)) (core a b ka kb tail) k := by
  let K := core a b ka kb tail
  have before (i : Nat) (hi : i ∈ K) : i ∈ Bold a b tail := by
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ti)
    · simp [Bold,eb]
    · simp [Bold,ea]
  have dropA (i : Nat) (hi : i ∈ K) : i = a → ka = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨dropped,_⟩
    · exact (an ti).elim
    · exact (ab eb).elim
    · exact dropped
  have dropB (i : Nat) (hi : i ∈ K) : i = b → kb = false := by
    rintro rfl
    rcases core_mem.mp hi with ti | ⟨dropped,_⟩ | ⟨_,ea⟩
    · exact (bn ti).elim
    · exact dropped
    · exact (ab ea.symm).elim
  have other (v w : Nat) (hv : v ∈ K) (ne : v ≠ w) (vi : v = a ∨ v = b)
      (wi : w = a ∨ w = b) {r} (sv : Sense d out (Bold a b tail) v r) : w.testBit r = c := by
    have tr := binaryLift ab an bn (dropA v hv) (dropB v hv) child sv
    rcases vi with va | vb <;> rcases wi with wa | wb
    · exact (ne (va.trans wa.symm)).elim
    · exact wb ▸ tr.2.2.1 va
    · exact wa ▸ tr.2.2.2 vb
    · exact (ne (vb.trans wb.symm)).elim
  apply pullPalette (bmap d a b c) _ _ _ pal
  · intro i hi
    by_cases inside : i = a ∨ i = b
    · simp [bmap,inside,Bkid]
    · have ti : i ∈ tail := by
        rcases core_mem.mp hi with ti | ⟨_,eb⟩ | ⟨_,ea⟩
        · exact ti
        · exact (inside (Or.inr eb)).elim
        · exact (inside (Or.inl ea)).elim
      exact binary_members.mpr (by simp [bmap,inside,ti])
  · intro i hi j hj edge
    apply mapClash (K:=K) (bmap d a b c) _ _ _ hi hj edge
    · intro v hv w hw oldEdge
      by_cases vi : v = a ∨ v = b <;> by_cases wi : w = a ∨ w = b
      · obtain ⟨ne,p,q,vp,wp,vq,wq,contr⟩ := oldEdge
        have sv := (other w v hw ne.symm wi vi wp).trans (other w v hw ne.symm wi vi wq).symm
        have sw := (other v w hv ne vi wi vp).trans (other v w hv ne vi wi vq).symm
        exact (contr.elim (fun h => h sv) (fun h => h sw)).elim
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq ▸ before w hw)
      · simp [bmap,vi,wi]
        exact fun eq => fresh (eq.symm ▸ before v hv)
      · simpa [bmap,vi,wi] using oldEdge.1
    · intro v hv p sp
      exact (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).1
    · intro v hv p q sp sq neq
      have ep := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sp).2.1
      have eq := (binaryLift ab an bn (dropA v hv) (dropB v hv) child sq).2.1
      simpa [ep,eq] using neq
  · intro i hi mark
    obtain ⟨r,q,sp,sq,yo,diff⟩ := mark
    have vp := binaryLift ab an bn (dropA i hi) (dropB i hi) child sp
    have vq := binaryLift ab an bn (dropA i hi) (dropB i hi) child sq
    exact ⟨r,q,vp.1,vq.1,yo,by simpa [vp.2.1,vq.2.1] using diff⟩
private theorem noLoop (d out : Nat) (S : Finset Nat) : ∀ i, ¬Clash d out S i i :=
  fun _ h => h.1 rfl
theorem result {d out b S} (h : BinRun d out b S) :
    ∃ k, MColor (Clash d out S) (Binate d out S) S k ∧ k + S.card ≤ b + 2 := by
  induction h with
  | done =>
    refine ⟨1,⟨fun _=>0,by simp,?_,?_,by decide⟩,by simp⟩
    · intro i hi j hj e
      have eq := (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      exact (e.1 eq).elim
    · intro i hi mark
      have eq := Finset.mem_singleton.mp hi
      obtain ⟨r,q,_,_,same,different⟩ := mark
      exact False.elim (different (eq ▸ same))
  | @unary b tail a keep an fresh _ _ ih =>
    obtain ⟨k,pal,lb⟩ := ih
    have hcore := unaryCore (d:=d) (a:=a) (keep:=keep) an fresh pal
    have nt : inverter d a ∉ tail := fun hi => fresh (Finset.mem_insert_of_mem hi)
    have na : inverter d a ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    cases keep
    · refine ⟨k,?_,?_⟩
      · simpa [Uold,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Uold,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,nt,na] at lb ⊢
        omega
  | @binary n tail a b c ka kb ab an bn fresh _ child ih =>
    obtain ⟨k,pal,lb⟩ := ih
    obtain ⟨s,run⟩ := child.oldRun
    have hcore := binaryCore (d:=d) (a:=a) (b:=b) (ka:=ka) (kb:=kb) ab an bn fresh run pal
    have nt : gateOut d c a b ∉ tail := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have ha : gateOut d c a b ≠ a := fun e => fresh (by rw [e]; exact Finset.mem_insert_self _ _)
    have hb : gateOut d c a b ≠ b := fun e => fresh (by rw [e]; simp)
    cases ka <;> cases kb
    · refine ⟨k,?_,?_⟩
      · simpa [Bold,core,CircuitNormalization.optional] using hcore
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore b
        simpa [Bold,core,CircuitNormalization.optional,Finset.insert_comm] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,hb] at lb ⊢
        omega
    · refine ⟨k+1,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) hcore a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha] at lb ⊢
        omega
    · refine ⟨k+2,?_,?_⟩
      · have ext := addColor (noLoop _ _ _) (addColor (noLoop _ _ _) hcore b) a
        simpa [Bold,core,CircuitNormalization.optional] using ext
      · simp [CircuitNormalization.optional,Finset.card_insert_of_notMem,an,bn,ab,nt,ha,hb] at lb ⊢
        omega
end MarkedProof
theorem BinRun.markedColor {d out b S} (run : BinRun d out b S) :
    ∃ (m : Nat) (c : Nat → Nat), (∀ t∈S,c t<m) ∧
      (∀ i∈S,∀ j∈S,Clash d out S i j → c i≠c j) ∧
      (∀ i∈S, Binate d out S i → 0<c i) ∧ m+S.card≤b+2 := by
  obtain ⟨m,⟨c,fit,apart,pos,_⟩,cost⟩ := MarkedProof.result run
  exact ⟨m,c,fit,apart,pos,cost⟩
end Petersen1887.LiveSensitivity
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
def polarityPart (m : Nat) (pos : Bool) :=
  if pos then m &&& target else m ^^^ (m &&& target)
private theorem polarityBit {m i : Nat} {pos : Bool} (high : (polarityPart m pos).testBit i=true) :
    m.testBit i=true ∧ target.testBit i=pos := by
  cases pos <;> cases a : m.testBit i <;> cases b : target.testBit i <;>
    simp_all [polarityPart,Nat.testBit_and,Nat.testBit_xor]
def bothSigns (w m : Nat) :=
  varies (polarityPart m true) w || varies (polarityPart m false) w
theorem bothSigns_sound {ws : List Nat} {w : Nat}
    (hit : bothSigns w (sensitive (difTable ws) w)=true) :
    ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
      target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
  have take (p : Bool) (pass : varies (polarityPart (sensitive (difTable ws) w) p) w = true) :
      ∃ r q, Sense full target ws.toFinset w r ∧ Sense full target ws.toFinset w q ∧
        target.testBit r=target.testBit q ∧ w.testBit r ≠ w.testBit q := by
    obtain ⟨r,q,hr,hq,diff⟩ := varies_pair pass
    have a:=polarityBit hr
    have b:=polarityBit hq
    exact ⟨r,q,sens_sound a.1,sens_sound b.1,a.2.trans b.2.symm,diff⟩
  exact (Bool.or_eq_true_iff.mp hit).elim (take true) (take false)
def allBinatePairs : List (Nat × Nat) → Bool
  | [] => true
  | a :: rest => bothSigns a.1 a.2 && allEdge a rest && allBinatePairs rest
private theorem allBinatePairs_sens {ds : List (Nat × Nat)} {vs : List Nat}
    (hord : isStrictAsc vs = true) (hp : allBinatePairs (sensList ds vs) = true) :
    (∀ i ∈ vs, bothSigns i (sensitive ds i) = true) ∧
    (∀ i ∈ vs, ∀ j ∈ vs, i < j → sensorEdge (i, sensitive ds i) (j, sensitive ds j) = true) := by
  induction vs with
  | nil => exact ⟨(fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩
  | cons v vs ih =>
    simp only [sensList, allBinatePairs, Bool.and_eq_true] at hp
    have hlt := isStrictAsc_lt_all hord
    have hsub := ih (isStrictAsc_tail hord) hp.2
    refine ⟨?_, ?_⟩
    · intro i hi
      cases List.mem_cons.mp hi with
      | inl ei => subst ei; exact hp.1.1
      | inr mi => exact hsub.1 i mi
    · intro i hi j hj hij
      cases List.mem_cons.mp hi with
      | inl ei =>
        subst ei
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; omega
        | inr mj => exact allEdge_sound hp.1.2 _ (mem_sensList mj)
      | inr mi =>
        cases List.mem_cons.mp hj with
        | inl ej => subst ej; have := hlt i mi; omega
        | inr mj => exact hsub.2 i mi j mj hij
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  (!vs.isEmpty) && isStrictAsc ws && isStrictAsc vs && Nat.blt (budget+1) (ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    allBinatePairs (sensList (difTable ws) vs)
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at pass
  obtain ⟨⟨⟨⟨⟨neB,ndb⟩,nvb⟩,highb⟩,included⟩,hp⟩ := pass
  have notEmpty := not_isEmpty_ne_nil neB
  have nd := isStrictAsc_nodup ndb
  have nv := isStrictAsc_nodup nvb
  have high := blt_lt highb
  obtain ⟨hboth,hcov⟩ := allBinatePairs_sens nvb hp
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (hboth i hi))
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (hcov i hi j hj lt)
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
def binateCliqueM (ws : List Nat) (mask budget : Nat) : Bool :=
  let vs := maskWords ws mask
  (!vs.isEmpty) && isStrictAsc ws && Nat.blt (budget+1) (ws.length+vs.length) &&
    allBinatePairs (sensList (difTable ws) vs)
theorem binateCliqueM_false {s : State} {mask b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateCliqueM s.words mask s.bin=true) : False := by
  simp only [binateCliqueM,Bool.and_eq_true] at pass
  obtain ⟨⟨⟨neB,ndb⟩,highb⟩,hp⟩ := pass
  let vs := maskWords s.words mask
  have notEmpty := not_isEmpty_ne_nil neB
  have nd := isStrictAsc_nodup ndb
  have nvb : isStrictAsc vs = true := maskWords_strictAsc ndb
  have nv := isStrictAsc_nodup nvb
  have high : s.bin + 1 < s.words.length + vs.length := blt_lt highb
  have included : ∀ i ∈ vs, i ∈ s.words := maskWords_sub
  obtain ⟨hboth,hcov⟩ := allBinatePairs_sens nvb hp
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (hboth i hi))
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (hcov i hi j hj lt)
    exact proper _ (List.mem_toFinset.mpr (included i hi)) _ (List.mem_toFinset.mpr (included j hj)) edge
  let color (v : vs.toFinset) : Fin (m-1) := ⟨c v.val - 1,by
    have h:=List.mem_toFinset.mp v.property
    have p:=used _ h
    have q:=small _ (List.mem_toFinset.mpr (included _ h))
    omega⟩
  have injection : Function.Injective color := by
    intro v w equal
    apply Subtype.ext
    have eq := congrArg Fin.val equal
    change c v.val - 1 = c w.val - 1 at eq
    have hv := List.mem_toFinset.mp v.property
    have hw := List.mem_toFinset.mp w.property
    have pv:=used _ hv
    have pw:=used _ hw
    rcases lt_trichotomy v.val w.val with l|e|r
    · exact False.elim (distinct hv hw l (by omega))
    · exact e
    · exact False.elim (distinct hw hv r (by omega))
  have count := Fintype.card_le_of_injective _ injection
  simp only [Fintype.card_coe,Fintype.card_fin,List.toFinset_card_of_nodup nv] at count
  rw [List.toFinset_card_of_nodup nd] at fit
  obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil vs notEmpty
  have positive := small w (List.mem_toFinset.mpr (included _ hw))
  omega
theorem binateCliqueM_sound {s : State} {mask : Nat} (pass : binateCliqueM s.words mask s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateCliqueM_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix Petersen1887.LiveSensitivity
theorem binateClique_sound {s : State} {vs : List Nat} (pass : binateClique s.words vs s.bin=true) : ¬Possible full target s := by
  rintro ⟨b,u,fit,_,run⟩
  obtain ⟨m,c,small,apart,pos,total⟩ := run.binRun.markedColor
  exact binateClique_false fit small apart pos total pass
end MorningSuffix.Matrix
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def rootClique : List Nat := [12297829382473034410,14757395258967641292,18446744069414584320]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 8 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 7 u).words rootClique (rootState 7 u).bin = true := by
      change Matrix.binateClique roots rootClique 7 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 7; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [2, 10, 14]) run (by decide +kernel)
    have two : successiveDrops target 0 [2, 10, 14] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 8 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  exact ⟨b,u,total.trans size,binMin,notMin,run⟩
end MorningSuffix
namespace MorningSuffix.Fused
open SixInputPrefix
open CircuitNormalization
def mask (mode : Bool) (w : Nat) := failureMask mode (Matrix.rows w) (Matrix.cols w)
def bank (mode : Bool) (ws : List Nat) := ws.map (fun w => (w,mask mode w))
def rest (ds : List (Nat × Nat)) (a b : Nat) := ds.filter (fun p => p.1 != a && p.1 != b)
def combine (ds : List (Nat × Nat)) := ds.foldr (fun p r => p.2 ||| r) 0
def reserve (pred : Bool) (x : Nat) := if pred then x else 0
def count (n : Nat) (a b : Nat) (ka kb : Bool) := n+1+(ka && (a != b || kb)).toNat+(kb && a != b).toNat
theorem possibleCard {s : State} (pos : Possible full target s) : s.words.toFinset.card ≤ s.bin+1 := by
  obtain ⟨b,u,fit,_,run⟩ := pos
  obtain ⟨m,⟨c,bounds,_⟩,total⟩ := run.binRun.color
  by_cases em : s.words.toFinset = ∅
  · simp [em]
  · obtain ⟨w,hw⟩ := Finset.nonempty_iff_ne_empty.mpr em
    have h := bounds w hw
    omega
theorem restWords (mode : Bool) (ws : List Nat) (a b : Nat) :
    (rest (bank mode ws) a b).map Prod.fst = ws.filter (fun w => w != a && w != b) := by
  induction ws with
  | nil => simp [rest,bank]
  | cons w ws ih =>
    by_cases hit : w != a && w != b
    · simpa [bank,rest,hit] using congrArg (List.cons w) ih
    · simpa [bank,rest,hit] using ih
theorem childSize {ws : List Nat} {z a b : Nat} (nd : ws.Nodup)
    (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws) (ka kb : Bool) (mode : Bool) :
    (child ws z a b ka kb).toFinset.card =
      count (rest (bank mode ws) a b).length a b ka kb := by
  let tail := ws.filter (fun v => v != a && v != b)
  let S := tail.toFinset
  have lengthEq : (rest (bank mode ws) a b).length = tail.length := by
    simpa [tail] using congrArg List.length (restWords mode ws a b)
  rw [lengthEq]
  have seteq : (child ws z a b ka kb).toFinset =
      insert z (CircuitNormalization.optional (CircuitNormalization.optional S (kb && a != b) b) (ka && (a != b || kb)) a) := by
    ext i
    by_cases ea : i=a <;> by_cases eb : i=b <;> cases ka <;> cases kb <;>
      by_cases eq : a=b <;> simp_all [List.mem_toFinset,memChild,CircuitNormalization.optional,S,tail]
  rw [seteq]
  have na : a∉S := by simp [S,tail]
  have nb : b∉S := by simp [S,tail]
  have nz : z∉S := by simp [S,tail,fresh]
  have nza : z≠a := by rintro rfl;exact fresh ha
  have nzb : z≠b := by rintro rfl;exact fresh hb
  have card : S.card = tail.length := List.toFinset_card_of_nodup (nd.filter _)
  by_cases eq : a=b
  · subst b
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,count,Finset.card_insert_of_notMem]
  · have neB : (a != b) = true := bne_iff_ne.mpr eq
    simp only [count,neB]
    cases ka <;> cases kb <;> simp_all [CircuitNormalization.optional,Finset.card_insert_of_notMem] <;> omega
private theorem inCombine {x : Nat × Nat} {ds : List (Nat × Nat)} {j : Nat} (mem : x∈ds)
    (high : x.2.testBit j = true) : (combine ds).testBit j = true := by
  induction ds with
  | nil => simp at mem
  | cons q ds ih =>
    rcases List.mem_cons.mp mem with same|tail
    · subst q; simp [combine,Nat.testBit_or,high]
    · simp only [combine,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inr (ih tail)
def flagsMask (base zmask amask bmask : Nat) (ka kb : Bool) :=
  base ||| zmask ||| reserve ka amask ||| reserve kb bmask
private theorem ifCovered {ws : List Nat} {z a b j : Nat} {ka kb mode : Bool}
    {v : Nat} (mem : v∈child ws z a b ka kb) (high : (mask mode v).testBit j=true) :
    (flagsMask (combine (rest (bank mode ws) a b)) (mask mode z) (mask mode a) (mask mode b) ka kb).testBit j=true := by
  simp only [flagsMask,Nat.testBit_or,Bool.or_eq_true]
  rcases (memChild.mp mem) with hz | ⟨hw,sa,sb⟩
  · exact Or.inl (Or.inl (Or.inr (hz ▸ high)))
  · by_cases ea : v=a
    · have k := sa.resolve_left (not_not.mpr ea)
      exact Or.inl (Or.inr (by simpa [reserve,k,←ea] using high))
    by_cases eb : v=b
    · have k := sb.resolve_left (not_not.mpr eb)
      exact Or.inr (by simpa [reserve,k,←eb] using high)
    have hm : (v,mask mode v) ∈ rest (bank mode ws) a b := by
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨v,hw,rfl⟩,by simp [ea,eb]⟩
    exact Or.inl (Or.inl (Or.inl (inCombine hm high)))
private theorem maskCut {ws : List Nat} {z a b maskAll : Nat} {ka kb mode : Bool}
    (cover : ∀ (v j : Nat), v∈child ws z a b ka kb → (mask mode v).testBit j=true → maskAll.testBit j=true)
    (cut : (Matrix.sparseTarget &&& maskAll)  !=  Matrix.sparseTarget) :
    Matrix.cuts mode (child ws z a b ka kb)=true := by
  apply bne_iff_ne.mpr
  intro bad
  apply bne_iff_ne.mp cut
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and]
  by_cases yes : Matrix.sparseTarget.testBit j=true
  · have eq := congrArg (fun n:Nat=>n.testBit j) bad
    simp only [Nat.testBit_and,yes,Bool.true_and] at eq
    have locate {xs : List Nat} (ok : (Matrix.bad mode xs).testBit j=true) :
        ∃ v∈xs,(mask mode v).testBit j=true := by
      induction xs with
      | nil => simp [Matrix.bad] at ok
      | cons v vs ih =>
        rw [Matrix.bad,Nat.testBit_or,Bool.or_eq_true] at ok
        rcases ok with first|t
        · exact ⟨v,by simp,first⟩
        · obtain ⟨u,hu,ok⟩ := ih t;exact ⟨u,List.mem_cons_of_mem _ hu,ok⟩
    obtain ⟨v,hv,on⟩ := locate eq
    simp [yes,cover v j hv on]
  · cases bx : Matrix.sparseTarget.testBit j <;> simp_all
def bothFlags : List (Bool × Bool) := keepFlags.flatMap (fun a => keepFlags.map (fun b => (a,b)))
def oneFlags : List (Bool × Bool) := keepFlags.map (fun k => (k,k))
def flags (ws : List Nat) (bin inv : Nat) (ds : List (Nat × Nat)) (a b : Nat × Nat) (z : Nat)
    (pairs : List (Bool × Bool)) : List State :=
  let tail := rest ds a.1 b.1
  let base := combine tail
  let zm := mask (inv==0) z
  let nd := isStrictAsc ws
  pairs.filterMap fun k =>
    if nd && Nat.blt (bin+1) (count tail.length a.1 b.1 k.1 k.2) then none
    else if (Matrix.sparseTarget &&& flagsMask base zm a.2 b.2 k.1 k.2) != Matrix.sparseTarget then none
    else some ⟨child ws z a.1 b.1 k.1 k.2,bin,inv⟩
private theorem emit {ws : List Nat} {bin inv a b z : Nat} {ka kb : Bool} {ps : List (Bool × Bool)}
    (mem : (ka,kb)∈ps) (ha : a∈ws) (hb : b∈ws) (fresh : z∉ws)
    (pos : Possible full target ⟨child ws z a b ka kb,bin,inv⟩) :
    (⟨child ws z a b ka kb,bin,inv⟩ : State) ∈ flags ws bin inv (bank (inv==0) ws)
      (a,mask (inv==0) a) (b,mask (inv==0) b) z ps := by
  apply List.mem_filterMap.mpr
  refine ⟨(ka,kb),mem,?_⟩
  simp only [flags]
  split
  next denied =>
    obtain ⟨nd,large⟩ := Bool.and_eq_true_iff.mp denied
    have card := possibleCard pos
    change (child ws z a b ka kb).toFinset.card ≤ bin+1 at card
    rw [childSize (isStrictAsc_nodup nd) ha hb fresh ka kb (inv==0)] at card
    have greater := blt_lt large
    omega
  next good =>
    split
    next cut =>
      apply False.elim
      exact Matrix.cutsSound (s:=⟨child ws z a b ka kb,bin,inv⟩) (maskCut (fun _ _ m h => ifCovered m h) cut) pos
    next => rfl
def children (s : State) : List State :=
  (if s.inv=0 then [] else
    let u:=s.inv-1
    let ds:=bank (u==0) s.words
    ds.flatMap fun a =>
      let z:=inverter full a.1
      if allowed full s.words z then flags s.words s.bin u ds a a z oneFlags else []) ++
  (if s.bin=0 then [] else
    let ds:=bank (s.inv==0) s.words
    ds.flatMap fun a => ds.flatMap fun b =>
      if b.1<a.1 then keepFlags.flatMap (fun op =>
        let z:=gateOut full op a.1 b.1
        if allowed full s.words z then flags s.words (s.bin-1) s.inv ds a b z bothFlags else []) else [])
private theorem fresh_allowed {ws : List Nat} {z : Nat} (h : allowed full ws z=true) : z∉ws := by
  have := (Bool.and_eq_true_iff.mp h).2
  simpa [List.contains_iff_mem] using this
private theorem bank_mem {ws : List Nat} (mode : Bool) {a : Nat} (ha : a∈ws) : (a,mask mode a)∈bank mode ws :=
  List.mem_map.mpr ⟨a,ha,rfl⟩
theorem retain {s t : State} (member : t∈SixInputPrefix.children full s) (pos : Possible full target t) :
    t∈children s := by
  rcases List.mem_append.mp member with un|bi
  · apply List.mem_append_left
    by_cases zero : s.inv=0
    · simpa [zero] using un
    simp only [zero,ite_false] at un ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp un
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask ((s.inv-1)==0) a),bank_mem _ ha,?_⟩
    by_cases al : allowed full s.words (inverter full a)=true
    · simp only [al,ite_true] at h ⊢
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
      exact emit (List.mem_map.mpr ⟨k,hk,rfl⟩) ha ha (fresh_allowed al) pos
    · simp [al] at h
  · apply List.mem_append_right
    by_cases zero : s.bin=0
    · simpa [zero] using bi
    simp only [zero,ite_false] at bi ⊢
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp bi
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp h
    apply List.mem_flatMap.mpr
    refine ⟨(a,mask (s.inv==0) a),bank_mem _ ha,List.mem_flatMap.mpr ⟨(b,mask (s.inv==0) b),bank_mem _ hb,?_⟩⟩
    by_cases ord : b<a
    · simp only [ord,ite_true] at h ⊢
      obtain ⟨op,hop,h⟩ := List.mem_flatMap.mp h
      apply List.mem_flatMap.mpr
      refine ⟨op,hop,?_⟩
      by_cases al : allowed full s.words (gateOut full op a b)=true
      · simp only [al,ite_true] at h ⊢
        obtain ⟨ka,hka,h⟩ := List.mem_flatMap.mp h
        obtain ⟨kb,hkb,rfl⟩ := List.mem_map.mp h
        exact emit (List.mem_flatMap.mpr ⟨ka,hka,List.mem_map.mpr ⟨kb,hkb,rfl⟩⟩) ha hb (fresh_allowed al) pos
      · simp [al] at h
    · simp [ord] at h
theorem complete {s : State} (pos : Possible full target s) :
    doneAt target s=true ∨ ∃ t∈children s, Possible full target t := by
  rcases completeStep pos with done|⟨t,h,p⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,retain h p,p⟩
end MorningSuffix.Fused
namespace SixInputCompact
open SixInputPrefix MorningSuffix Petersen1887.LiveSensitivity
def p64 : List Nat → Nat := List.foldl (fun acc w => (acc <<< 64) ||| w) 0
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => (v &&& 63) :: extractRows k (v >>> 6)
def packedHint (s : State) (code : Nat) : Bool :=
  let tag := code &&& 3
  if tag == 1 then
    Matrix.matrixCliqueM s.words (code >>> 2) s.bin
  else if tag == 3 then
    Matrix.binateCliqueM s.words (code >>> 2) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code >>> 2)
    chainB full s.words (rs.headD 0) rs.tail && Nat.ble (2^s.inv) (successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  dsimp only at pass
  split at pass
  · exact Matrix.matrixCliqueM_sound pass
  · split at pass
    · exact Matrix.binateCliqueM_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := ble_le high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def eqListNat : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => a == b && eqListNat as bs
  | _, _ => false
theorem eqListNat_eq {xs ys : List Nat} (h : eqListNat xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [eqListNat] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [eqListNat] at h
    | cons b bs =>
      simp only [eqListNat, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, ih h.2]
def eqOptState (o : Option State) (t : State) : Bool :=
  match o with
  | none => false
  | some s => s.bin == t.bin && s.inv == t.inv && eqListNat s.words t.words
theorem eqOptState_eq {o : Option State} {t : State} (h : eqOptState o t = true) : o = some t := by
  cases o with
  | none => simp [eqOptState] at h
  | some s =>
    simp only [eqOptState, Bool.and_eq_true, beq_iff_eq] at h
    have hw := eqListNat_eq h.2
    cases s; cases t; simp_all
def edgesAux (syms : Array Nat) (next : Nat → Option State) (split ebits emask : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    if (s &&& 1) == 0 then
      packedHint t (syms.getD ((s >>> 1) &&& 15) 0) && edgesAux syms next split ebits emask ts (s >>> 5)
    else
      let r := s >>> 1
      let code := r &&& emask
      let tail := r >>> ebits
      if Nat.blt code split then
        eqOptState (next code) t && edgesAux syms next split ebits emask ts tail
      else packedHint t (syms.getD (16 + (code - split)) 0) && edgesAux syms next split ebits emask ts tail
def edges (book : Codebook) (next : Nat → Option State) (split ebits : Nat) (ts : List State) (s : Nat) : Bool :=
  edgesAux book.symbols next split ebits ((1 <<< ebits) - 1) ts s
theorem edgesAux_sound {syms next split ebits emask ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edgesAux syms next split ebits emask ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edgesAux] at ok
    split at ok
    · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      cases List.mem_cons.mp hz with
      | inl h => subst h; exact packedHint_sound cut
      | inr tail => exact ih rest _ tail
    · split at ok
      · obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact later _ _ (eqOptState_eq found)
        | inr tail => exact ih rest _ tail
      · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h => subst h; exact packedHint_sound cut
        | inr tail => exact ih rest _ tail
theorem edges_sound {book next split ebits ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next split ebits ts s = true) : ∀ t ∈ ts, ¬Possible full target t :=
  edgesAux_sound later ok
def rowOK (book : Codebook) (next : Nat → Option State) (split ebits : Nat) (s : State) (data : Nat) :=
  !doneAt target s && edges book next split ebits (Fused.children s) data
theorem rowOK_sound {book next split ebits s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : rowOK book next split ebits s data = true) : ¬Possible full target s := by
  obtain ⟨fresh,steps⟩ := Bool.and_eq_true_iff.mp ok
  intro run
  rcases Fused.complete run with terminal | ⟨t,mem,r⟩
  · simp [terminal] at fresh
  · exact edges_sound past steps t mem r
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def extras (dictionary : Array Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => if v == 0 then [] else dictionary.getD ((v &&& 511) - 1) 0 :: extras dictionary k (v >>> 9)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code &&& 7
  let xs := maskWords roots ((code >>> 3) &&& 63) ++ extras dict 5 (code >>> 9)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (_i : Nat) (_t : State) (h : (none : Option State) = some _t) : ¬Possible full target _t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages.getD (i >>> 4) 0
  (word >>> (width * (i &&& 15))) &&& ((1 <<< width) - 1)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if Nat.blt i n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code &&& 4095
      let bits := code >>> 12
      rowOK book next split ebits s (bits &&& ((1 <<< n) - 1)) && chunk book bank next split ebits (start+1) len (bits >>> n)
theorem chunkSafe {book bank next split ebits len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next split ebits start len code = true) : SafeN bank start len := by
  induction len generalizing start code with
  | zero => intro i lo hi; omega
  | succ n ih =>
    cases e : bank start with
    | none => simp [chunk,e] at pass
    | some t =>
       obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp (by simpa only [chunk,e] using pass)
       intro i lo hi z get
       by_cases eq : i=start
       · subst i
         rw [e] at get
         exact Option.some.inj get ▸ rowOK_sound later ok
       · exact ih tail _ (by omega) (by omega) _ get
theorem pageAfter {dict total n width pages} (safe : SafeN (pageBank dict total n width pages) 0 n) :
    ∀ i t, pageBank dict total n width pages i = some t → ¬Possible full target t := by
  intro i t get
  by_cases h : Nat.blt i n = true
  · have hlt := blt_lt h
    exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact
end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def book : Codebook := ⟨[], #[0x7,0xb,0x13,0x43,0x23,0x83,0xe28200,0x103,0xf,0x1b,0x1a28200,0x17,0x10b,0x33,0x32c920,0x27,0x4b,0x203,0x8b,0x113,0x2b,0x47,0x87,0x107,0xd3ce28,0x183,0x2ca2000,0x63,0x1c61a28,0x213,0x34d140,0x11b,0x92ce28,0x20c1240,0x1961a28,0x32cc20,0x93,0x303,0x53,0x10f,0xdb6ca0,0x123,0xc3,0x20b,0x34d240,0x223,0x22c9240,0x1228200,0x2ca20c0,0x229a60,0x8f,0x143,0xa3,0xc5,0x9a6ca0,0x21a4920,0x24d1440,0x21c5140,0x73ce28,0x92c34c,0xe29240,0x124c32c,0x164c32c,0x133,0x100228,0x25,0x32ce28,0x15,0xc2092c,0x400228,0x117,0x189,0x9b,0xe28240,0x21b,0x49,0x403,0x207,0x45,0xc9,0x12c20a0,0x29,0x18b,0x1441228,0xc209a4,0x11414d0,0x2020a0,0x89,0x12b,0x1f,0x105,0x187,0x1141228,0x185,0x243,0x1cf2ca0,0x1ef2ca0,0x14412c0,0x25b6ca0,0x1020a0,0x928200,0x21a4c20,0x12414d0,0xa7,0x97,0x37,0xc28200,0x233,0x73cc20,0x53ce28,0x14412c8,0x1efaea8,0x21a6ca0,0x2020c0,0x11412c0,0x283,0x1020c0,0x24c1440,0x85,0x30b,0x73eca0,0x8d,0xcb,0x193,0x11412c8,0x2c1240,0xe2c34c,0x196da28,0xab,0xb3,0x2cf1c60,0x51,0x67,0xc7,0x14b,0x3c1240,0xd3eca0,0xe28100,0x144124c,0x2eaa2c8,0x127,0x229240,0x32c100,0x72cc20,0xd2ce28,0x22b,0xdbeea8,0x2ca0200,0xd,0x4f,0x109,0x9aeea8,0xd3c75c,0x1aa2000,0x2ca61c4,0x91,0x12ce28,0x32c9a4,0x72c920,0x921a28,0x92d228,0xe29a60,0x20c1200,0x147,0x163,0x191,0x34d1c4,0xc21a28,0xda6ca0,0x1441a28,0x20c1440,0x2d,0x2f,0xa1,0xd1,0x228e2c,0x228e3c,0x34d2c0,0xe3c75c,0x1141a28,0x114c32c,0x12ca2a8,0x16d2ca0,0x1a28e2c,0x1a28e3c,0x212c920,0x1d,0x209,0x313,0x229a20,0x2e1a60,0x34c100,0x74d140,0x93ce28,0x9a2000,0x12c0200,0x144114c,0x1a28100,0x1db6ca0,0x20c1140,0x20c9240,0x22c1240,0x22c9200,0x61,0xa5,0x111,0x228920,0x229a40,0x34d6d0,0x5b6ca0,0x92c3c0,0x92da28,0xc209ac,0xe282c0,0xe29a40,0xe3cdb4,0x114d2c0,0x114d2c8,0x16daea8,0x1eeaea8,0x20a0c20,0x20a2c3c,0x20a2cb4,0x20c124c,0x212cc20,0x25b4c20,0x2c28200,0x2cb4d3c,0x19,0x3b,0xd3,0x153,0x1002c0,0x1020e0,0x2020e0,0x34d1c0,0x34d2c8,0x3c5140,0x4020a0,0x4020c0,0x53c400,0x73cdb4,0x75d5d0,0x75d6d0,0x9a6cc0,0xd3e4d0,0xdb6cc0,0xe2c9a4,0x114d6d0,0x114d6d8,0x12c61a4,0x155d6d0,0x155d6d8,0x1c61228,0x1ef0e28,0x1ef2c3c,0x1ef2ca4,0x1ef2cb4,0x20a0920,0x21c1140,0x2c2c34c,0x2cb65d4,0x4d,0x59,0x65,0x6b,0xe3,0x10d,0x1a3,0x28b,0x309,0x311,0x32d140,0x32eca0,0x34d440,0x3a4920,0x3c1220,0x4012c0,0x92eca0,0x96da28,0x9b6ca0,0xcf2ca0,0x11414c0,0x12414c0,0x124d1c4,0x1461a28,0x15d1440,0x1960c28,0x1961cd0,0x1aeaea8,0x1c60928,0x1c61aa8,0x2000228,0x22c924c,0x2ca0100,0x95,0x115,0x119,0x149,0x1a1,0x1012c0,0x12c34c,0x32c400,0x32d220,0x32d228,0x40012c,0x40014c,0x4002c0,0x53eca0,0x74d240,0xd3eea8,0x14d2ca0,0x164d140,0x1ce2ca0,0x21c1440,0x21c4100,0x21c5440,0x21d1440,0x24d0400,0x2ca2040,0x2ca20c8]⟩
def extraWords : Array Nat := #[0xffffffffcccccccc,0xfafafafafafafafa,0xffffffffaaaaaaaa,0x33333333,0xff00ff00ff00ff,0x5555555555555555,0xffffff00ffffff00,0xffff0000cccc0000,0xffffaaaaaaaaaaaa,0xffff0000ffff,0xaaaaaaaa88888888,0xffff0000ffff3333,0xff00ff00cc00cc00,0xf0f0f0f0f0f0f0f,0x505050505050505,0xffffffff,0xff00ff00ff33ff33,0xaaaaaaaabbbbbbbb,0xffff000000000000,0x3333333333333333,0xeeeeeeeeeeeeeeee,0xffffffff88888888,0xffffffffffff0000,0xffffffffeeeeeeee,0xcccc0000cccc0000,0xffffaaaaffffaaaa,0xfffffafafafafafa,0x8888888888888888,0xff000000ff00,0x11111111,0xffff00ffffff00ff,0xffffaaaaeeeeaaaa,0xfffffffffafafafa,0xfffff0f0fcfcf0f0,0xfffffffff0f0f0f0,0xfcfcf0f0fcfcf0f0,0xfffff0f0fffff0f0,0xeeeeaaaaeeeeaaaa,0x55555555,0xff000000ff,0xffffffff0000ffff,0xaa00aa00aa00aa00,0xffffff00cccccc00,0xfffff0f0f0f0f0f0,0xff000000ff000000,0xffffffffff00ff00,0x3030f0f03030f0f,0xfcfcfcfcfcfcfcfc,0xf0f00000f0f,0xababafafababafaf,0xffff0000aaaa0000,0xaaaaaa00aaaaaa00,0xffffaa00ffffaa00,0xffffff00ff00ff00,0xaaaaaaaa00000000,0xffff00ffcccc00cc,0xfffffffffcfcfcfc,0xff00ff,0xff00ff00cc00cc,0x5050505050505050,0xffffffff33333333,0xeeeeeeeecccccccc,0xf0f03030f0f,0xaaaaafafaaaaafaf,0x555555555555,0xff00ff33ff33ff,0xffccff00ffccff00,0xffff0000ffff1111,0xaaaa0000aaaa0000,0xffffaaaacccc8888,0xcccccccc,0x50505050505,0x303030303030303,0x5555555500000000,0xaaffaaffaaffaaff,0xffff,0x22222222,0xfefefefefefefefe,0xffffcccccccccccc,0xaaaaaaffaaaaaaff,0xabababababababab,0xffffff0000000000,0xffffff00ffffff33,0xffff0000,0x1111111111111111,0xafafafafaaaaaaaa,0xf8f8f8f8f8f8f8f8,0xff00ff00ff11ff11,0xffff0000eeee0000,0xffffaaaabbbbbbbb,0xffffffffaaaa0000,0xff003333ff33,0x101010101010101,0xa0a0a0a0a0a0a0a0,0xaaffaaffaaaaaaaa,0xcc00cc00cc00cc00,0xcccccccc00000000,0xf000f000f000f000,0xf0f0f0f000000000,0xf0f0f0f0f2f2f2f2,0xf0fff0fff0fff0ff,0xffffaaaa88888888,0xffffff00ffccff00,0xffffffff22222222,0x3030303,0x3333333300000000,0x5555555544444444,0xaaaaafafababafaf,0xffffffffbbbbbbbb,0xffff3333ffff,0xf000f000f000f,0x33003300330033,0x55005500550055,0x101050501010505,0xaaaaaaaaffffffff,0xafafafafafafafaf,0xbbbbbbbbbbbbbbbb,0xc0c0c0c0c0c0c0c0,0xcccccccc88888888,0xddddddddcccccccc,0xdddddddddddddddd,0xf0f00000f0f00000,0xfa00fa00fa00fa00,0xfafafafaf0f0f0f0,0xfefefafafefefafa,0xff00ff0000000000,0xff00ff00ee00ee00,0xffaaff00ffaaff00,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfff0ff00fff0ff00,0xfff0fff0fff0fff0,0xffffaaaaffffbbbb,0xffffccccffffcccc,0xffffffffffffaaaa,0x3333,0xaaaaaaaa,0xffff0000cccc,0x2222222222222222,0x4444444444444444,0x5555555577777777,0xaa88aa88aa88aa88,0xaaaaaaaaabababab,0xaabbaabbaabbaabb,0xcccc8888cccc8888,0xccccccccffffffff,0xf0f0f0f0fafafafa,0xffff0000ffff00ff,0xfffffafafffffafa,0xffffffff55555555,0xffffffffffffcccc,0xff,0x330033,0x550055,0x5050505,0x77777777,0x50500000505,0x50501010505,0xffff00000000,0xffffffffffff,0xff00ff00000000,0x505050500000000,0xa0a0a0a0a0a0a0a,0x3333ffff3333ffff,0xccccffffcccccccc,0xccffccffcccccccc,0xeeee0000eeee0000,0xf0f0f0f0f3f3f3f3,0xf0f0f0f0ffffffff,0xf0fff0fff0f0f0f0,0xf5f5f5f5f5f5f5f5,0xfaf0faf0faf0faf0,0xfafaaaaafafaaaaa,0xfafaf0f0fafaf0f0,0xfafafafa00000000,0xfafafafaf8f8f8f8,0xff00ff00aa00aa00,0xff00ff00ff00ff33,0xff00ff00ff03ff03,0xffff000033333333,0xffff0000aaaa2222,0xffff0000ffff0033,0xffff0000ffff0303,0xffff0000ffffffff,0xffffaaaa00000000,0xffffaaaaffff8888,0xffffaaffeeeeaaee,0xffffcccc00000000,0xfffff0f000000000,0xfffff0fffcfcf0fc,0xfffffafafefefafa,0xffffffaaaaaaaaaa,0xffffffff0a0a0a0a,0xffffffff11111111,0xffffffffa0a0a0a0,0xffffffffaa00aa00,0xffffffffcccc0000,0xffffffffcccc8888,0xffffffffffaaffaa,0xffffffffffccffcc,0xffffffffffffff00,0x1010101,0xf0f0f0f00000000,0x1111555511115555,0xa8a8a8a8a8a8a8a8,0xaa00aa00aa22aa22,0xaaaaa0a0aaaaa0a0,0xaaaaaaaaaaaaaaff,0xaaaaaaaaaaaabbbb,0xaaaaaaaaaabbaabb,0xaaffaaffaaeeaaee,0xc8c8c8c8c8c8c8c8,0xeeeeeeeeaaaaaaaa,0xf000f000f030f030,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0c0c0c0c0,0xf0fff0fff0fcf0fc,0xf2f2f2f2f2f2f2f2,0xfaaafaaafaaafaaa,0xfafafafaaaaaaaaa,0xfafffafffafffaff,0xfcfcfcfccccccccc,0xff00ff00dd11dd11,0xff00ff00fc00fc00,0xff00ff00ff00cc00,0xffaaffaaeeaaeeaa,0xffccffcccccccccc,0xffff0000bbbb3333,0xffff0000dddd1111,0xffff0000eeee2222,0xffff0000fcfc0000,0xffff0000ffcc0000,0xffff0000ffff0055,0xfffff0f0fafaf0f0,0xffffff00ffffcc00,0xffffffff88888c8c,0xffffffffc0c0c0c0,0xffffffffcc00cc00,0xfffffffffefefefe,0xf0f,0xf0f0f0f,0x33ff33ff,0xbbbbbbbb,0x5000500050005,0x55005511551155,0x1010f0f01010f0f,0xf0f0f0f0a0a0a0a,0x5454505054545050,0x5500550055555555,0x7777777777777777,0x88888888bbbbbbbb,0xa8a8a0a0a8a8a0a0,0xaa00aa00bb33bb33,0xaaaa0000aaaa2222,0xaaaa0000bbbb3333,0xaaaa8888aaaa8888,0xaaaaaaaaa8a8a8a8,0xaaaaaaaaaa88aa88,0xaaaaaaaaaaaa8888,0xaaaaaaaaaaaaafaf,0xaaaaaaaaaaffaaff,0xaaaaafaf88888c8c,0xaaaaffffaaaaaaaa,0xaaffaaff88cc88cc,0xbbbbbbbbaaaaaaaa,0xcccccccccccc0000,0xcfcfcfcfcccccccc,0xeaeaeaeaeaeaeaea,0xeeaaeeaaeeaaeeaa,0xeeee0000eeee2222,0xfaaafaaafabafaba,0xfafa0000fafa0000,0xfafaf0f0fafaf2f2,0xfafafafaffffffff,0xfcfc0000fcfc0000,0xfefef0f0fefef0f0,0xfefefefecccccccc,0xff00ff00ffffffff,0xffaaffaaaaaaaaaa,0xfffaff00fffaff00,0xfffafffafffafffa,0xffff000011111111,0xffff000088880000,0xffff0000bbbb0000,0xffff0000f0f00000,0xffff0000ffaa0000,0xffffeeeeaaaaaaaa,0xffffeeeeeeeeeeee,0xfffffafa00000000,0xfffffafaaaaaaaaa,0xffffff00ffaaff00,0xffffffcccccccccc,0xffffffff44444444,0xffffffffaaaa8888,0xffffffffaaaaaa00,0xffffffffdddddddd,0xfffffffff000f000,0xfffffffff0f00000,0xffffffffff000000,0xffffffffffff8888,0xfffffffffffff0f0,0x505,0xf000f,0x770077,0x55555151,0xf0f0f0f0f0f,0x303070703030707,0xd0d0d0d0d0d0d0d,0xf0f0f0f0d0d0d0d,0x1111111133333333,0x55555555ffffffff,0x88888c8c88888c8c,0xaaaaaaaaa0a0a0a0,0xaaaaaaaaaa00aa00,0xaaaaaaaaaaaa0000,0xab00af00ab00af00,0xccccc0c0ccccc0c0,0xcccccccccccc8888,0xeeeeeaeaeeeeeaea,0xeeeeeeee00000000,0xeeeeeeeeeeeeaaaa,0xf0f0f0f0f0fff0ff,0xf0f0f0f0f1f1f1f1,0xf0f0f0f0f5f5f5f5,0xfa00fa00fa32fa32,0xfaf0faf0faf2faf2,0xfafafafac8c8c8c8,0xfafafafaeaeaeaea,0xfafafafafbfbfbfb,0xfafffafffafefafe,0xfcfcf8f8fcfcf8f8,0xfefe0000fefe0000,0xfefeaaaafefeaaaa,0xfefefefe00000000,0xff00ff00fe00fe00,0xff00ff00ff01ff01,0xffaaffaa00000000,0xffeeffeecccccccc,0xffff0000fafa0000,0xffff0000fefe0000,0xffff0000ffff0077,0xffff0000ffff0101,0xffffaaaafafaaaaa,0xffffaf00ffffaf00,0xffffeeeecccccccc,0xfffffafaf0f0f0f0,0xffffffffa8a8a8a8,0xffffffffaa22aa22,0xffffffffaa88aa88,0xffffffffaaaa2222,0xffffffffaaaaaeae,0xffffffffc8c8c8c8,0xffffffffeaeaeaea,0xffffffffeeee0000,0xffffffffeeeeaaaa,0xfffffffff8f8f8f8,0xfffffffffa00fa00,0xfffffffffaaafaaa,0xfffffffffafa0000,0xfffffffffafaaaaa,0xffffffffff88ff88,0xfffffffffff0fff0,0xfffffffffffffafa]
def p8u4d0 := pageBank extraWords 12 1 9 #[0x1fc]
def p8u4d1 := pageBank extraWords 11 11 14 #[p64 [0x3ec1ff,0x5dc87ee0fb55ecb,0xbb776e9eb37ecdf3]]
def p8u4d2 := pageBank extraWords 10 52 23 #[p64 [0x101ba66087e8,0xc107d18157a30177,0x4607768c14f5040d,0xe33043e46083c8c0,0xab9180bb2303ba46,0xa788006fd0001fa],p64 [0x282a7410772c,0x60eedb821da7041b,0x4e05569c05cd0c29,0xeb1053974087aa81,0x7550156aa017554,0x7728206f58c0df3],p64 [0x3fb61083ac,0x6107d8821db1041b,0x60087e820ab58c15,0x7b102ab6a085e941,0x3d040bab1817762,0x2e6ca10dd1420ba],p64 [0x13d61,0x1bb0027fd8405cc]]
def p8u4d3 := pageBank extraWords 9 90 30 #[p64 [0xc1407724,0x1809e2206083880,0x184ff2c1013bc881,0x8156220602e88818,0x1dc200607f480040,0xdea003037c80080d,0xd200602ee400003e,0xa00001fe800005da],p64 [0x13fe9,0x1820d201013be88,0x18156a606055c901,0x8155220602ea9818,0xbb240602e4b0142,0x1b9206077298181d,0xd200007f6b0380b9,0x96060a78901829c2],p64 [0x614083a9,0x5021ca000027a90,0x5020ca010023a985,0x156a41405529850,0xbaa41402e298501,0xdca006027a880c0c,0xe32020370c81820e,0xa606083c901821d2],p64 [0x40508669,0x14209a205054a98,0x14153a4050546803,0x809ca2030732c038,0x4fda20e083298382,0xda20e0552983815,0x5a20e02e298380b9,0xa01413fa80501fca],p64 [0xa025a8,0x80c146b00a13de88,0x8154b00f0556882,0x8206a60a081e9028,0x215a40a081680140,0x9aa20302aac0144f,0xba20202e2c03c0b9,0xa205082a981420ba],p64 [0x3023ac004,0x4eeb0020272c0041,0xfcb2020832c03c21,0xda00f0836800420e,0xa003083e800821da]]
def p8u4d4 := pageBank extraWords 8 51 37 #[p64 [0x80c0,0xc05514040602e080,0x60701393018181cc,0x2000020fe540c0e0,0x2e24000781732000,0x501fc90040c27710,0x20607f080101819,0xc4008080dc20040c,0x5d48060602ec400,0x80dd40000405ca],p64 [0x41,0xc27654060e051280,0xe0509eb3018380a8,0xa0380a27cc8280f0,0x87240001811d4000,0x809ca0082004650,0x280e13f240303011,0xc40101809c28080c,0x10610000113baa03,0x3028c5010181542],p64 [0x40,0x410650060a021a80,0x10509cd401028094,0xa0041e0aa54040a0,0x81280f05042b2018,0x1408aa0040a27550,0x405026280107817,0x1501014208a03c0a,0x10ccc0605050aa02,0x282a140183808ca],p64 [0x27023a800,0x7813940083c20ca]]
def p8u4d5 := pageBank extraWords 7 6 38 #[p64 [0x1c270232,0x5070284e49c0c0e0,0x23040003c09c9002,0xf02e25018180aa1]]
def p9u3d0 := pageBank extraWords 12 1 9 #[0x1fb]
def p9u3d1 := pageBank extraWords 11 26 15 #[p64 [0xbf6176dcfda,0xbfb43f483e8afd15,0x7a17f42ee8efd1dd,0xa53f4a7a86fd0df2],p64 [0x13fdaf,0xfbbbf71fec1fd83e,0xbdff61fec7ddb3fb]]
def p9u3d2 := pageBank extraWords 10 222 27 #[p64 [0x30177213037,0xc82e06f90b80df21,0x181be401037c8020,0x6f101895f24b01be,0x407036c83206f901,0x879d25581be40646,0x7c8f206f90180bf1],p64 [0x312bf400257,0xe80096fd01c0dba0,0xc81bf402037c8040,0x6ed0080dd2030f3b,0x4001e76800abfd07,0xdf20a81be40046,0x7e80079fd0180bf9],p64 [0xa1abd4001ef,0xa80e14d500829ea0,0x1053941445fa8ea1,0x4f504c0dfa0b81bf,0x42e037e84606fd00,0x40dfa0081bd43703,0x7c80606fd00c0df2],p64 [0x1853f400357,0xe83214f500829da0,0xe053d4150a7a8008,0xbfd000ebfa0a043f,0x214077642614f505,0xc29ea17053d4230a,0x7a86e14f500c29ea],p64 [0x1703bb401077,0x68020ee50dc1dda0,0x183bb40e65f680e0,0xecd0641dda0e03bb,0x415077681ca3ed00,0xe9da0702bb20e02,0xf642e14fd00429ea],p64 [0x2a87741902e,0xe8001fdd0080bba0,0x1017341c02ee82a0,0x5dd0000bf91183bb,0x401077a8060efd00,0x197fa0103bb40051,0xfe8260eed05c1dda],p64 [0x102ab41c055,0xe82a0abd0b80bba0,0x817d40302fe800a,0x1fd0080bda02843f,0x21302ee82e05dd08,0xc0bba00817740102,0xea86e05dd00c0bba],p64 [0xa7f407054,0xe8320abd0003bba0,0x102bb415057e85c0,0xabd08c157a0082af,0x401055a86e0abd00,0xc157a0527ef42905,0x5e8141d9d008157a],p64 [0x8b041f402083,0xe804106d2a420fa0,0xe041f415083e8204,0x77524820fa08225f,0x473083e8260abd05,0xc157a0082bf40105,0x7a8060afd0013ffa],p64 [0x45bf402087,0xe80410ed00153fa0,0xe043f415087e8204,0x7f50008fea0024bf,0x41044fe80089fd00,0xe7fa03841741908,0x3e820547d2e020fa],p64 [0xb857f6010af,0xac0055fd04c20fa0,0xb841f42e083e8461,0x7d00421ea00841f,0x401083a86e107d00,0xc21fa01841f40708,0x6e80054fd00171fa],p64 [0x80bd60007f,0xe82602ed85c05db1,0x80bb6010176c020,0x2e580c05db0380b3,0x6020cf6c040fed00,0x1fda00873d6000b,0x7ec00167d801f5fa],p64 [0x13d4001f7,0xac0137fd00407eb0,0x80df60101bac062,0x7fd0004ffa0081f5,0x60303eec0028dd00,0x49db0009bf60052,0x7e80021fd88c05db],p64 [0x2ced80013fb0,0x27e600507e8004,0xcfd00075fa003c7f,0x400027e80208b580,0x41bab0082fd61800,0xfac02137580409ea]]
def p9u3d3 := pageBank extraWords 9 478 36 #[p64 [0x81809e10081894,0xe2001e00de200a58,0xde20081c0da2000,0x1851b1000900dd20,0x81879c20025879d,0x200aac0de2008191,0x9e2004940df20b9e,0x40df2009e40de217,0x180bb1008180be1],p64 [0x31280bb90301543,0xb90c8180bb90007c,0xdb9010180b99030,0xf00b990e0180bb10,0xb00dd20001875f,0x100018d7f2000180,0x9f1008200d620083,0x40da200818d7e294,0x40de20084c0ce2],p64 [0x8540de20000519,0xea000024bfa0005c,0xf3fa00004f3ea170,0x180bb9008180be90,0x18180bf1010180bd,0x1098180bb90b8180,0xbb9118180bb90081,0x80bb9008180ba901,0x8180bb9018180bb1],p64 [0x8080dc20101895,0xd2038080d9201064,0xdd20081879ca018,0x1879d2000080dd20,0x479ca0000c79d,0xa0000c79d2000000,0x5da0000557ea0087,0xde2000580df200,0x580cf20b8540df2],p64 [0x52dea0081c0d,0xaa0181c0db200018,0x51b9000900dda000,0x980df2000840df21,0x18080dd2008080de,0x2008080dca018080,0xdd20000895da0980,0x80dd20b8080dd210,0x8080dd2008080dd2],p64 [0xc0040de200004d7,0xea004a003ea0084c,0xcea0081809e9000,0xf80de20080c0cea0,0x80c0de20080c0cf,0x20080c0ce2008189,0x4ea001e00dea0000,0xc0df20000494ea00,0xf1ea0000007fa],p64 [0x1050d5ca000f405,0xca03808298a01050,0x1fc9000501fc90b8,0x5117ea001a029ea0,0x36829ca000b00dd,0xa000240df2000187,0x5f900000d7fa0001,0x809f9008200d6a00,0x8340daa0082c0de2],p64 [0x1d41dd9000b029,0xca0002429ea00024,0x29e201850d4ea004,0x2429ea0000c7bea0,0x181c29aa000f40fa,0xa0008429ea118082,0x9ca000501fe90980,0x829ca0b80829ca10,0x80829ca0180829ca],p64 [0x501fd90005829,0xea0005828ea0b854,0x29ea0005d17fa000,0x517ea00000d1fa0,0x1b5da00004ebe,0xa0105021d9001d42,0x1f90000009f90b85,0x1dd9008501dc901,0x8501dd90c8501dc9],p64 [0x383b990a83815,0xd9008380bc901838,0xbd90005099f9008,0xc28ea000504ff90,0xcd4fa0000003e,0xa0000213fa000902,0x9ca0009829ea0b80,0x829da0080829ca00,0x8d5da0106429ca],p64 [0x8701dca000581d,0xda000581cda0b854,0x1dda008541dca001,0x541dd90083947ca0,0x3041dda00004e9c,0xa0000ce9da0000ce,0x9d20083815d90083,0x815c90183815d900,0xa41dd9038381519],p64 [0x82c1dca0c0041d,0xca0084c1cca00838,0x9c9000f81dca000,0x39efda0080c1dca0,0x80c1cda0080c1cc,0xa0042c1dca001581,0xdda001581dd20081,0xc1d8a0181c1d9a00,0x981dda002901dd9],p64 [0x80c1cea0000217,0xea00000adfa00000,0xadf2000841dda008,0x81dca0000997da0,0x547ea0000183f,0xa000241dda000241,0xdd20003899d90003,0x875d90003809d900,0x8201d4a008341d8a],p64 [0x8080b8a018080b,0x9a010640b9a0007c,0x59a0103c0b99000,0x3c0b99008700baa0,0x580bba000580ab,0xa0b8540bba008540,0xbaa0007c2bba0000,0x40be90000c0bf900,0x80bd900001effa],p64 [0x2980baa0017c0b,0xba0017c0bb200090,0xb9a000980bba000,0x43fba000043faa0,0xc3fba000840bb,0xa118080b9a008080,0xbaa0003c0bb90980,0x80b9a0b8080b9a10,0x8080b9a008080b9a],p64 [0x101421d90000075,0xf9000b00b9a00024,0xbba000240bb2000,0x77ba008200b2a0,0x82c0baa0c0040ba,0xa0000477aa0084c0,0xaaa000f80baa0080,0xc0baa0080c0aba00,0x80c0aaa002a80b9a],p64 [0x10293f5a1480815,0x5a010283b1a00870,0x156a00058157a000,0x58147a00854156a0,0xa8283b3a0080c0ae,0xa000144ff9000015,0x5da000014dea0000,0xbffa00000bff200,0x8080bca0003c0bd9],p64 [0x80c156a0080c14,0x7a0080c146a00294,0x156a0041c157a008,0xa4146a008283b3a0,0x8283b2a018283b3,0xa00084157a118081,0x55a00808156a1080,0x8155a00808155a00,0x808154a01808155a],p64 [0x80815ca000093f,0xda000a405da03808,0x151a01064155a000,0x83b9a0003c15d90,0xb854157a0085415e,0xa000543bba000011,0x57a00834152a0082,0xc156a0c004156a00,0x5156a000f8156a],p64 [0x82809e90080c14,0xfa0080c14ea00001,0x4bea000020ffa000,0x452ea0081c152a0,0x181c153a00090155,0xa00098157a000043,0xbba000043baa0000,0xc3bba09808155a0b,0x808155a0080815da],p64 [0x1040a8da5c00820,0xda8900820da012a4,0x20da038408eaa010,0x408eca0124820da0,0x24c20da011cc20d,0xa000b0155a000241,0x57a0002415720002,0x809f90082c15ea0c,0x415ea0084c146a],p64 [0xc8fea0001c8f,0xaa000088fca0000d,0x24fa0000925da008,0x4112ea0000c20fa0,0x24c21da0000513e,0xa0000127da00004e,0x6ea00008e7da0009,0x20da0009820fa03,0x808209a0106420da],p64 [0x80820da0080820,0xca0180820da03808,0x219a00008a9da002,0xe005da0044805da0,0x953da0087020e,0xa0005820fa0b8542,0xfa0085420ea0015,0x421f9018408eea00,0x420ea010408fca],p64 [0x820206a0083420,0xaa0082c20ea0c004,0x20ea000f820ea008,0xc20ea0081c20aa0,0x181c20ba00004a8e,0xa0008420fa118082,0xda0080820ea0980,0x820da0b80820da10,0x80820da0080821ca],p64 [0x3d45da0001c1f,0x9a000641fda00070,0x9ea0000139fa000,0x42ceb0005938fa0,0x138fa00005f5e,0xa0005499fa000540,0x9ea0005cabfa0000,0x4abea000b020da00,0x2420fa0002420f2],p64 [0x84c04cb0080809,0xca0000809ca0080c,0x4cb000084fda008,0x1c058b00008519a0,0x949da000841fd,0xa008081fca000094,0x5da0004c1fda0005,0xc1fda000041fda00,0x41fca0000c1fda],p64 [0x5fda0000199,0xfa0000137fa00009,0xe3da0000809ea000,0x8c1fda000041fea0,0x37db0002405d,0x30000941da000089,0x9da0000937da0000,0x809da00820054b00,0x834058b0080817c3],p64 [0xc09ea0000c08,0xfa0080c106b0080c,0x1aab0080c08ea000,0xc08ea0080c4eea0,0x44fea000044ef,0xa000044eea000028,0x9fa0001c09aa0080,0xc0eab0001c4fba00,0x451aa0000c51ba],p64 [0x540ea0002009,0x6a0003409aa0002c,0x9ea0006009ea000,0x4196a0000423aa0,0x49bea0000425e,0xa0004c08ea000300,0x96a0004409aa0001,0x9bea0004809ea00,0x409e9000026dea],p64 [0x265da00000,0x83fa0006c13d3000,0x2483f20000083f20,0x197a0000023b,0xa0000025fa00004d,0xd6a0000485aa0000,0x51bea000043dea00,0x412eb0000412e3]]
def p9u3d4 := pageBank extraWords 8 345 41 #[p64 [0x818,0x7805c48c0c3c02e4,0x421c030174200b01,0x80bb100580c05588,0x12037c4000060,0x1ae20000440db100,0x42406f080020c03,0x5840010881b42000,0x8183de100040c28d,0x8000067c7480000,0x30bfa2000019e7f1],p64 [0x80c,0xc055484060602e8,0x4203030156210181,0x80aa108189405548,0xf00602ea4003030,0x17620550180b9902,0x980c05d480be0602,0xec40240301732000,0x87c0db900043e06d,0x480061f036c42020,0x3017123010180b91],p64 [0x4,0x63c650002031e30,0x80000080b9400085,0x80ce200540c04f08,0x8c027a4000003,0xcff21018180ae108,0x80c05e080580602,0xe640090301762000,0x1877b908200c059,0x484160602e840010,0x30ef521098180aa9],p64 [0x80c,0x406610002022532,0x8000011e39400006,0xc0dd200080c04e88,0x410020350820d010,0x1b04000808d7c208,0x4c04066104040602,0x7042020312984001,0x1e00dc2081c0406c,0x1000406146442030,0x30f1840008080dc2],p64 [0x60,0xc04f080006b027a,0x40010601ad200084,0x40da90000021ef48,0x606023c4203040,0x18c41018340ca208,0xc0c047080020303,0x3880000080dd4101,0x81c0ca200040c28d,0x4800606146c40000,0x3e3b40000185fd9],p64 [0x4c,0x280fe4802e1407f2,0x40030a03f9200a1a,0x81fc900007a0fe48,0x280f517240070a0,0x3f1200005269c900,0x12fc80000c03,0x5e40000881b72000,0x81885a900000212f,0x4800209033880080,0x3012d200681809a9],p64 [0x64,0x280fe4800001343a,0x800000b6b9400000,0x197900000011dc8,0x2027642030a0,0x39920009d41dc900,0x6c1214e10000144d,0xfa40230a03f92000,0x6c29ca00240414e,0x10004144df2403d0,0x380b140108501fc9],p64 [0xc004,0x1c0ae484060e0536,0x420307029920008a,0x41cc9081c1c0a848,0xc0e0e05464001070,0x77320008383b8900,0xc1c1dcc842a0e05,0x7240150707732101,0x8380ac90000282fe,0x4800414267640170,0xa03fb20008501fc9],p64 [0x4,0x240ee480060e0236,0x4203040389410183,0x41c8a080c1c04648,0x4060707228000660,0x3bb20000005fd900,0x42c0e65002a0e26,0x7640172a83bb2000,0x9541dc90005820e6,0x50002033a3280010,0x19d18410583815c9],p64 [0x4,0x405e48000212b74,0x80000115ba400000,0x582ea0000180eac8,0x1107664000090,0x3bb2000838dd4900,0x41c42c480020e0f,0x7240010483994000,0x8241cc200201c04a,0x4801a0e026240010,0x603a920008441d89],p64 [0x80c,0x4054500021f0166,0x80010f80b1401083,0xc0b9908081e05c48,0x260f02e64017078,0x173200083c0b9900,0x41e05c480060f02,0xe6400f510173200c,0x83c0b9900003e0fc,0xc80021602aa80010,0xf8575400080c0ae9],p64 [0x17d,0xf205d88000cc02ee,0x4000000e37400000,0x471aa00043e0bd50,0x30010fea8001018,0x7d7400080c3eaa00,0x8c1e05cc80020f02,0xea40000d81734004,0x8080b92082004058,0x504040b02e080010,0x10ef141098080a8a],p64 [0x8a4,0x40a2504040a0ec6,0x8202050761400085,0x8146a0854141d950,0x20f02f24000029,0x77200d8240b9200,0x240a41d880028d02,0xea40000084752000,0x8240aaa000412055,0x1040608028a80010,0x18ed540003e40bb9],p64 [0x4,0x2a1dd5000001065a,0x4203068285400080,0xd146a08a4160a356,0x229051a820b050,0x76558008283b2a08,0xc141d1d04060a0e,0x8a80000122ab4106,0x808150a0808160aa,0x1000202455282030,0x102894001294154a],p64 [0x8,0x1404ec84040b0570,0x8213010289410102,0x809c9000004a5e50,0x22901328207010,0x2a140008083b9a00,0x4041dc500260f05,0x5640010782bb2000,0x83c15c90000520fe,0xc800e0f054640190,0x782ab200003c3b99],p64 [0x4,0x120a3100160a027a,0x40010902bd210182,0x808e90004520b750,0x300114ba8001148,0x11d210181c142a00,0x3a04dc80020b0e,0xea80180087754000,0x87409a90004061d5,0xd0002030eaa80000,0xd82ab40048081552],p64 [0x24,0x410690410020812,0x820d010411410102,0xc20c2081c0410450,0x2022a328001010,0x41940038088f8a00,0x526106500000149,0xf28001011cd94701,0x408e8a006c120aa,0x9000012057e40010,0x507bd2000824146a],p64 [0x4,0x160fe100021307b2,0x8001078139200003,0xc09c90004060f650,0x5607f48001038,0x3f1400003c519900,0x1480fec80001602,0x3a800000a71d4000,0x15499f9006c12106,0x900020b2a3a80180,0x951d400006c20da],p64 [0x4,0x412e10026020232,0x800c010129400880,0x8098a00082404e10,0x20202724003010,0x11940008084eca00,0x1c0404c500020214,0x6280020781392000,0x241fd200001e4ce,0xc80000f027640010,0x403e940008341f8a],p64 [0x4,0x628550000001976,0x800007813d200000,0x91da00000441e90,0xc01568001011,0xba94000808858a00,0x4048de100020901,0x30c0010128194004,0x8094a00340404c,0x500040b027080010,0x600a94000844058a],p64 [0xd004750000640272,0x8000068135200080,0xcdc6a00040642550,0x608021a8003068,0x115400080c186a00,0x406115500060c02,0x1a80030881154000,0x80c08e9000410273,0x500020d13aa80030,0x38115400081c4eaa],p64 [0x2491d200,0x3641e900000120,0xba80010d82586000,0x82482e2000002417,0x1000001327280000,0x4811d400002408e2]]
def p9u3d5 := pageBank extraWords 7 134 46 #[p64 [0x418020,0x350401088080d810,0x404061460401048,0x180aa180c1006028,0x84010181876a1004,0x60602a8400000e0,0xdb90000238036a4,0x10f82c0da100406,0x1f032c4010187c0c,0xa180c040602a0603,0x30f00a810042c06,0x2a8400000c80dd1],p64 [0x142,0x472400048501fc10,0xac1407f04001e8,0x1c1f890040606212,0x840304018086100c,0x1a06022840101830,0xc61004061103284,0x10181850a100000,0x1976400060080d,0x5100002020970408,0x101809410340406,0x260400011ac09c1],p64 [0x4060c0,0x712401018441c890,0xaa0e2676001070,0x283dc8004520b073,0x2418008a41cc980c,0xe0e050240105838,0x3b89060020e0ee24,0x1018383a9900406,0xe0ea24010a8383b,0x8900000320a72400,0xa03c99d8000000c,0x1564000485091c1],p64 [0x412020,0x2a0800008e0058a0,0x43e0205e0800048,0x3c0b91004100f02c,0x24010583c0b81000,0x20f1de24010983c,0xa89004060f02a24,0x2b03c0b9100002,0x1f07e64000087c1f,0x89004060e3712401,0x1838848900c100e,0x212403068380889],p64 [0x2030,0x61a4000083005498,0xa4040b0510a02058,0x283b020001205246,0x44000081482a9004,0x360902a080104814,0x82a1000020308aa4,0xb9b900000,0x12e6a400000e017,0xaa000021f46ea400,0x80c70aa0000005,0x2466400008440589],p64 [0x8160a0,0x2704010104815c10,0x4520205b0801148,0x808c9000041d026,0x64010102c3b82004,0x41d02624000483c,0x15510001e0a02760,0x10583c15c100426,0xf05124010782809,0xc8000022907b2401,0x383c1509000020f,0xee64000083c3b89],p64 [0x60f0,0x2324000383c09890,0x20f1462401010,0x2ca8c2000120a245,0x44010d8241442000,0x2290f3a4001482c,0x8e90000229093a4,0x483bb900002,0x1d0f6a4000587409,0xa900002120eea401,0x187408a9000000a,0x2456401048081442],p64 [0x12020,0x2308000680809890,0xc07d6400008,0x3cdd49000020f216,0x2400008241ec2000,0x100f02524000683c,0x989000160f02704,0x8301f4900002,0x1107e2400008481f,0xc1000260f0232400,0x603c0949000220f,0x2624000903c09c1],p64 [0x2,0x924308000086c82,0xc200036090230800,0x4d409c9000060d,0x22a4000080882c2]]
def p9u3d6 := pageBank extraWords 6 28 42 #[p64 [0x1e1d02,0x66010583c3b81041,0xe1d0262010481490,0x8100000b2e6a4000,0xe11ba90002032e2,0xa4000808b9890070,0x205e0810483c0a8,0x100023807e2410f8,0x2c1f8104520e0f32,0x1070743d8800700,0xb036841018e00ca1],p64 [0x124802304004,0x83c08c104120a241,0x690102c08c10452,0x209304205874098,0x10404120ee041048,0x3c14412c1e0a0270,0x10903c15c004520,0xb07b0411483c08c8]]
def p9u3d7 := pageBank extraWords 5 7 42 #[p64 [0x290583c08c,0x4521207b00b078,0x74098004240f0ee0,0x102cb98100020,0xf2e62001c02c1f81]]
def p9u3d8 := pageBank extraWords 4 1 31 #[0x583cb980]
def p10u2d0 := pageBank extraWords 12 1 9 #[0x1fa]
def p10u2d1 := pageBank extraWords 11 34 17 #[p64 [0x45fd,0xd7e98bf509fa60f,0xd417e8abf503fa76,0xfd187e97bf405fa0,0x2ed0e7e857f40bf9],p64 [0x7efd,0x177e98ff447fa61f,0xd00fe807d46ffa03,0xfd16fe81ff40fba7,0xafd12fe867f50dfa],0x4ff42ffa]
def p10u2d2 := pageBank extraWords 10 306 27 #[p64 [0x11817f20102f,0xe40205f48dc0bf90,0x1817f20550fe40e0,0x5dc8640bf90007ff,0x22a02ee40405fc80,0x80bd900197f21c02,0xfe42a05fc80097f9],p64 [0x857d4030af,0xe85a15fd01c2bba1,0x2857f41553fe800a,0x7fd05433fa0d057f,0x400277e80415ed05,0x439f20a873d41302,0xfe42e05fc8b80bf9],p64 [0xb071f4000b3,0xe80e1cdd06839fa1,0x8073d4020e768ae1,0xced000afda09857f,0x4170afe85c15fd08,0xc2bfa00503f4180a,0xfe80018fd0042bfa],p64 [0x11efb519017,0x680460ed20805da0,0x10abb4810176804d,0x4ed13805da0b873f,0x42e0e7e8461cfd00,0x439fa00873d4030e,0x7e82c1cfd0002dfa],p64 [0x12bfb421017,0x680461ed00405da0,0x80b94021bf68060,0x2ed0b405da0380bb,0x407016680510ed25,0x405da01067b48601,0x7680445ed06805da],p64 [0x80bf401017,0xa80602fd01c05ba0,0x11ebb42501768041,0x9fd008c5da4200bb,0x4023b7686002ed00,0x8bdda0980bb41701,0x768fc02ed0b805da],p64 [0x44ff425187,0x6800cdfd00093f90,0x97bd4032f7e8065,0xef900187fa0980bf,0x417017e800affd08,0x405fa00087f40231,0xf684602fd08c05da],p64 [0x313f4001ad,0xe800aced002a3fa0,0x31ff40140fa8068,0x1fd000e3f9009dbd,0x40076fe80676fd00,0x219fa0b8c3f4001c,0xfe80230f500c61fa],p64 [0xa13d403427,0xe8006ffc804c1ea0,0x3bbf403307e8010,0xdfd00191fa00a0bd,0x403417e8008efd00,0xe1f9008abf40115,0x7a8062afd00c55f2],p64 [0x2037400577,0x6800b9fd0010ffa0,0x86bf4010d7a8061,0xafd00c35f200247f,0x4070d4e84662ed00,0x253fa0098bd40331,0x7e800dbfd002d5fa],p64 [0x21867740021e,0xe80024fd09033da0,0x93b4260cfe8002,0x6fd00179fa0025ff,0x401437a80686fd00,0x201fa00917f40122,0xfa80645fd000b7fa],p64 [0x2b7f4005ef,0xe8012dfd08c4bda0,0x897f40112fa8062,0x5fd0027bfa0033ff,0x40018fe42619bd00,0x433fa00867d40062,0xfe80619fd01c33ba],p64 [0x394b74c903e,0xe80e13dd05c0fba1,0x181f740730ee8020,0x7dd0040faa038df7,0x40303ee80e34dd01,0xc51b9004abf4013d,0x7a8067afd00107ba],p64 [0x80df40101b,0xa80637fd00c6ff20,0x18ddf40095fe8022,0xdfd0045bea018b7f,0x400297e800c9fd0b,0x80fba0081fd40303,0xfe80034fd00051f9],p64 [0x1ac7f4c701f,0xe806d7fd08407fa0,0x19dff4003bfe8300,0x3fd00c27fa0b80ff,0x4033f7e85c03fd00,0xcc7fa1180ff40330,0xfe80203fd00407ea],p64 [0x84dd41700f,0xa8027ef50b803ea0,0x98fd42300fa8020,0x4f48046fea3e0dfb,0x4003e768003efd0f,0x86fea000fbd40319,0xfe80033fd21c07fa],p64 [0x84df41700f,0xe80261f500409f90,0x13f201047a8020,0x8b525c03ea00837d,0x40106ea99001f500,0x5b1ea1c807d40105,0xfa83001f500427ea],p64 [0x37bd4006e7,0xe8011dfd00273fa1,0x88ff42331f6800d,0x5fd00411fa00822f,0x400047e80008bd00,0x41bba00037740105,0xfe8000bfd06003fa],p64 [0x1604fb400167,0xe8002ced13c27ea0,0x13fd40909fe8121,0x3f900013fa00027e,0x400857e8013bfd00,0x1c7ea0045ff4009d,0x7e85c3afc80075f9],0x6c13dd0006dba]
def p10u2d3 := pageBank extraWords 9 742 35 #[p64 [0x6e80bb2002,0x332f64000265f480,0xccbf90001197b2,0x21c02fa4002c05f,0xc800580af9170a81,0x7f2021502fa4003e,0x15fc8000497f9000,0x92fd2000325fe40,0x64bf88000897d9],p64 [0x31501762003,0x502ce4004205fc91,0x8080bd90101017d2,0x260202f645c0405e,0xc908080bd9010101,0x7b2020202f240c04,0x5ec838080b99020,0xc817b2001f017640,0x8f605cc810a80b99],p64 [0x55017b200a,0x602fa400be05fc80,0x17c0bf1010381752,0x60702ee4006805d,0xc800900bd9001301,0x7f200010ffe40002,0x1ff48000c3ff9000,0x387e72022a02ee40,0x45405d4818a80bb9],p64 [0xb055d4002,0xc02f64001205fc80,0x240bf100000eff2,0x20802da4041a05d,0x48082c0be9180081,0x7d200011dfa40426,0x574800f80be9035,0x881772020302fa40,0x406057c8080c0ae9],p64 [0x10a867d400c,0x50afe8004815ed00,0x6035fa010d057d4,0x61a0afc8000026f,0xd0005c9dfa000093,0xbd40025277680000,0x5dfc8b8082bda010,0x105794000253f680,0x301cf5000582bea],p64 [0x10685754000,0x1f7a8042a0bf100,0x84c2aea1700857d4,0x1800fa8042a04f,0x48080c2aea011685,0x7d42e070aee8040e,0x15d50005463f900b,0x1057f4021553fa80,0x22815ed0000229da],p64 [0x1a01073a4025,0x70e728002c57ed00,0x58aeda000095f94,0x32bf68000002e,0xd000b02bda000485,0x7e400151d7e4002a,0x1efc8005c31fa000,0x7bf20015027e40,0x41015f5008202b6a],p64 [0x859d4000,0x30b3e8040e1cd500,0x580fba000b01d74,0x21a0e7a80c341cf,0x90005835fa000b06,0x9f400390e7a8002c,0x30f50005860ea170,0x1073b402020e7280,0x2c02ed0005804da],p64 [0x104072d4020,0xd0e6a8043804f480,0x80c38ea0000873d4,0xfa8000003f,0xd0005c2cfa001705,0x9f400230b3e80002,0x16f50085838ea009,0x6059f401690b3e80,0x2c8167d000042cfa],p64 [0x6200bb4003,0x501568018e02ed00,0xa0405ca00011c7b2,0x2e026a7680404d4e,0x50058005da172700,0xbb4014e01768049c,0x2e50053005da004,0xa93bb400022ef640,0x383afc8007009f9],p64 [0x10d00bb4021,0xa017280c3402e903,0x868051a00109efb4,0x1650176804047be,0x500c6405ca00013d,0x3b202023072801dc,0x2ed00a0805ca000,0x123ba40002387640,0x4042ae50180855d2],p64 [0x1010679400c,0x5017681c0419cd21,0x808339a002180b34,0x7d0cf6800007de,0xd000084dda005e00,0xbb4009701768050c,0x2e5008088bca002,0xd80bb40080016680,0x17202ed0021c05da],p64 [0x70118734020,0x701668040e02c501,0x81c059a07010d324,0xe021466402ce02e,0xd0080a21ca008c00,0xb3401210176802d6,0x2ed000852bda014,0xa80b9400024ef644,0xc0419ad0080833da],p64 [0x101809b4020,0x301328025602ed00,0x8b405da011680b94,0x5201768019202e,0xd1701c059a010380,0xb9400021a7480004,0x28ec83948059ac90,0x380b340e13016685,0xc0e02cd1081c059a],p64 [0x10102f94020,0x205f08600202e500,0x84c05ca010980994,0x2e010172804fc02e,0x51700405ca01012b,0xf944201017280404,0x4e4808086fca000,0x10fb940033017680,0x4202ed0080c05ca],p64 [0x680b34020,0x205f4800040be900,0x84c04da170080bb4,0x20230f28040404e,0xc8000809d9010400,0xb9402080152a5c02,0x2e50083405ca010,0x680b159001017280,0x40547e57780405ca],p64 [0x4f0980b94004,0xf01728242602e900,0x2405da000480ba4,0x28576801c602e,0x50000875d9008a80,0xb940153017680042,0xafed0082005da010,0x400ab40008017680,0x1002ad00834059a],p64 [0x10118b94028,0x40172800046fec80,0x808edca007680bb4,0x2e3001768046002e,0x50044c05da000112,0x7b202022f7280186,0x2ed1b04c059a001,0xb00b34001b09f680,0x3602ed0000037da],p64 [0x101013d2000,0x10fe80406027500,0x840fba230380b34,0x207016a8025402e,0xd00808f5ca004180,0xb3400bd01768025a,0x2ed000844bda011,0x280b94000218f640,0x4262ed004a405da],p64 [0x480be4000,0x8afa8004263ed00,0x37805ca008e80bb4,0x2027e4041002b,0x50083405aa007780,0x7d402026c728e402,0x2e50080817e2010,0x9809d4002100fa80,0x40463e51180405ca],p64 [0x3128c3b4000,0x12768006031ec80,0x59bea0001b37e4,0xadfe8002e49f,0xc8000493e9000192,0x7f2002524f640000,0x51fc8080cbcea010,0x1979c4000161ba80,0x1bfd000b005da],p64 [0xab394000,0x356768000152f500,0x135f90101a05d4,0x138fa4000671f,0xc8080cecea007680,0xdf40000b0fe80003,0xcf500000d3f9010,0x18c1d40000a6fe80,0x7225ed0089461ca],p64 [0x101a09d4000,0x1477a800068ef900,0x2bbfa00009c3d2,0x3387e4000090f,0xc800a809f901040a,0xad4022a027a40406,0x2a750080c54e2000,0xb11d400011ada80,0x635bd0000c6b72],p64 [0x30386a74060,0x70d4c80406627500,0x2cdfa0011b6fb4,0x16dfa800012ff,0xc8080d08ea00009b,0xfd2000337fe400c0,0x4f480001e5f9010,0x1981d400ee01be80,0x30df50000133f9],p64 [0x10d013d2000,0x4fe804061a7d00,0x80c34ea0001827e4,0x4fc80c3477f,0x90c00c35f2010186,0x9e402030d3880002,0x91f5000018dfa000,0x1a47f40000a5f680,0x40e1a9d0081c352a],p64 [0x101915d4000,0x12dbe800025b7500,0x501aa0001a0374,0x1577280006aee,0xd00002b5da000056,0x7d40000237e80034,0x4fc800048dea010,0xd022d4021a05fa86,0x21af50000572ea],p64 [0x1209bb4000,0xb1fe8000226fd00,0x44dea000189be4,0x7136e800fa26e,0xd000023ffa000022,0x3f200015e3a80406,0x86750000601ea000,0x49bf40045027e40,0x41a45d50091409e9],p64 [0x101865f4020,0x30cba8018a037d00,0x487aa000190f74,0x17fe4008624c,0xd000645fd9000089,0x3b40001127280006,0x24ed0001c499a001,0x23f3b4002417f640,0x2fec8010c4dba],p64 [0x101895f4020,0x312ba800013ffd00,0x59fea0001b3fe4,0x2318f64000231f,0xc8000463e900018c,0x7f20000207e40032,0x4fc8083433aa010,0xc82fd430010cfa80,0x42619350086409e9],p64 [0x1a0a372000,0x7286e404067a7500,0x507aa0001a0f74,0xb47e80002adf,0x50000d5bf2000048,0xbf40000787e40000,0x2ced0009409f9390,0x89794022505fa80,0x2bd750089409e9],p64 [0x10382254020,0x705ea8600207d500,0x81ca4aa010384d54,0x207026a4000e3ed,0x50181ca4ba010181,0xf54020303ae80406,0x7550081c69aa030,0x38d364012703ee80,0x40e28d48181c51b9],p64 [0x8d3d4000,0x31a7c8000127fd00,0x451e900018a3f2,0x287e4024807d,0x5003000fba0003a6,0x372000716668000e,0x9dd0001c13b2000,0x3b5774000015ee80,0xe04dc8000457aa],p64 [0x19f3b4000,0x31f7a800063e7500,0xb409f9011682fd4,0x300116fa8045a04f,0x48080c5afa01018b,0x5d40000927a80000,0xc0fd0000131f9000,0x38eb720001293a80,0x6527d0080c0eea],p64 [0x10183555900,0x101ba80406d8751c,0x80406ea010182dd4,0x20305b886002037,0x50080c66ea00008c,0xdd50e0101ba80406,0xb1756380406ea010,0x1b5dd4420101ba80,0x40604748080c6eea],p64 [0x10198dd4460,0x101ba8040604f480,0x2cfa0101821f4,0x203041e804060d5,0xd0080c66fa870080,0xdf402033bba80406,0x47c8080c2cea010,0x1821d40203041aa5,0xc0203750080c1aea],p64 [0x1b7bd4000,0xb7e8000608bd00,0xc1bba000182fe4,0x13bfa85c02037,0xd0080cc2ea000181,0x3f20203045a80406,0xdd50080c17e2010,0x184dd42e0101ba80,0x4067e751700406ea],p64 [0x1babb4000,0x7576800073efd00,0xe3d7a0001a6bf2,0x216bf68000659b,0xd0000cffba000c0c,0xff400183bfa80006,0x1efc8000c6dba000,0x18b3b4000327fa80,0x6e3f50000c75f9],p64 [0x1700813d2023,0xd023a4041804f480,0x419e90106012d2,0x1065a4000211f,0x48084409a9000084,0x7520001547a40408,0x4df48084809e9000,0x84bd200013e7280,0xf83ee50000e47ba],p64 [0x10484dc4000,0x104ba8000209710b,0x80417ea170c007d4,0x18bfa800023af,0x480005b9ea010401,0x3d20208025a4041a,0x4d48003409e9000,0x681352020b027a46,0x204f48084c08e9],p64 [0x180083754300,0x105f8800300bf50c,0x43de9000087bd2,0x11b6a800022ce,0x50000413ea000082,0x7c40208099a80426,0xd550084c16ea180,0x84dd4023609aa80,0x45813650082426ea],p64 [0x9a7d2020,0x805fa804100bb500,0x83417aa001c82fd4,0x21605ba805740bf,0x500ac017ca0000ac,0x39430012cfa86002,0x59b500004b36a180,0x9ff5400013fea86,0x208f50c004116a],p64 [0xc0fd4000,0x1447a40002e2f500,0x485e9010403754,0x20806ca80002ebd,0x500b881baa010690,0xb520001745a80003,0x2f50000533e9000,0xd23d4000173da80,0x2e0d50000603ea],p64 [0x32f2000,0x8fe4002204dc80,0x23b900002a3f2,0x426fe4002404f,0xc8000025f9000084,0xdd4000133ea80002,0x22e50000441ea013,0x3822540222045280,0x44008b500005c3aa],p64 [0xb82ff4000,0x16afa8001004fc80,0x200979000681372,0xb027e4003004f,0xc8000419f9000083,0x2f2000108ee40002,0x12fc8005c09f9000,0x813d2000c027e40,0xcfc800300979],p64 [0x111022b4022,0x45e8000022ed00,0x41fa0000822d4,0x2204568004008b,0xd000201bba000403,0x674000106ea80002,0xbf5000601bba000,0xc02fe400010f7e40,0x2097d0000412f2],p64 [0x1b0484fa4003,0x604ec8005809e900,0x13c13e2000d827b4,0x1b04fc8003609e,0x90048013f2000050,0x7f400004a7e40001,0x42fc800020bf9000,0x55ff400236e7680,0x222ed0000441fa],p64 [0x6c,0x2ccd0006c59da001,0x613f94003604ee80,0x5809ed0013c13ea]]
def p10u2d4 := pageBank extraWords 8 717 44 #[p64 [0x3010a80b91001a8,0x80b190000085bbd,0x90000b7405c90000,0x80ccae90000084cb,0xd90000808cbc9000,0x8580ae9000087c2,0xbe9000000211f900,0x82097690000006,0x11e9000080c96e90,0x80c96e1000080,0x897c9000180897d1],p64 [0x6c0bd900048,0x80bd101040080b4,0x901068080b890101,0x2c0bc1000080877,0xc901098080ac9010,0x18080ac901038080,0xb8900010d00b9100,0x87c05d9000087c,0x5c9000387c05190,0x109ec0b9901011e,0xc0b8901010a80b89],p64 [0x71f900000,0x471e9000087c17e,0x9000c0043fe90000,0x80c3ef9000080c3e,0xe9000081c3f29000,0x181c3f3900000a87,0x7b901040a80b2900,0x8a877a901018a8,0xaa901018a80aa10,0x8d40b2900018d,0x40b3900018d40b31],p64 [0x602cea000d8,0x240bd10000001b3d,0x90000001a7f90000,0x3477a90000005b3,0xc90000005a7e9000,0x8240ae900008240,0xae101018200a6901,0x18340aa9000080c,0x76e90101ac40aa90,0x10181c0aa900008d,0xba900018d00bb1],p64 [0x685409a9000a8,0x2c09e100008302be,0x900008302b690000,0x8442ba9000085425,0xe1000005481f1000,0x55edd90000001e,0xdd900000545fd900,0x683df90101868,0x2ae2000013863d90,0x5cbbf9000000,0x4bbe90000094bbd9],p64 [0x80caeca00000,0x405ca00002502bf,0x900001102bf90000,0x1102b7900001602b,0xb9000005c3df9000,0x89790000000b,0x1b9000000025f900,0x302bf90000030,0x2b7900000442bb90,0x5425f1000082,0x42ae200000043de9],p64 [0x5808f900008,0x58106a00008581aa,0xa000085808e90000,0x406ea00008580e,0xaa000085834ea000,0x185834f200000e42,0xcea000b85804da00,0x9605804da0000858,0x4ca010d00839c20,0xb06805d2000b06,0x804d20000858aeca],p64 [0x1393bd9000b8,0x8bbd90000808bbc,0x90000254bbd90000,0x8a3d1000003039,0x79000004439b9000,0x1f7f900040700,0x969000687009a900,0x83039690000844,0x39a90000005f7e90,0x42cea000005,0x874f9000005a60f9],p64 [0x10186804d201018,0x6804c20103868050,0xa030386805120000,0x809e9c9000118009,0xc90000009e5d9000,0x8091dc20000808e,0x1c9000000921d101,0x180854c20000b10,0x4ca00008d4054a0,0x18d40552000000,0x935d90000808e3c9],p64 [0x10cfb9a00000,0x64e5d90000004fbc,0xa000001cfb9a0000,0xe5d9000000911,0xd90000af004ca000,0x96c04ca0000a000,0x58a000000037da00,0xd00809d90000918,0x5ca010d00817c20,0xae404ca010d00,0x809c9000002405d2],p64 [0x103808698201038,0x8518900010d0519,0x10003808a1910000,0xc60058a000000a5d,0xd90000c8404ca000,0x853bd900008093,0xbc9000000881d100,0x106409d90106808,0x338a010106417c20,0x109808324a010106,0x409c9000090c058a],p64 [0x3808759900009,0x4804ca000080869c,0x2000080851c90000,0x8a1d1000380931,0x99000001c379a000,0x3824059200038080,0x99900008ac058a01,0x3820050a0103808,0x17820103948048a0,0x10384c048a010380,0x80989010181c048a],p64 [0x84405c901088,0x809890000844058,0x90000d2405c90000,0x80825c9010104809,0xc1000080825c1010,0x1820044a01018340,0x48a010180816c200,0x8cc04ca0101808,0x8c9001680809d90,0x11680817c2011680,0x809c9000000931d9],p64 [0x82404c217008,0x817c2000080875c,0x9010400809c90104,0x80949010680809,0x89000680809c9000,0x68080989010102c0,0x9c1010980808c917,0x80809c9011e808,0x8c9010600809c90,0x83005c9010600,0x8094900008300549],p64 [0x10b00816c2015d0,0x817c20000964054,0xa00009fc058a000c,0x817c200008083d,0xc900008d8058a000,0x437ca00008240,0x5c2010404c044a01,0x9834048a0109808,0x16c2011b04c048a0,0x86c26ca010484,0xc04c2000082404ca],p64 [0x80885c901040,0x34058a0104034050,0xa0000bac058a0106,0x80885890000ba005,0x4a000080a05c2000,0x80933c900008081,0x7c20000d50054a00,0xd3c058a0000809,0x95c9010400817c20,0x1040081742010680,0x81782007780817c2],p64 [0x3005d900060,0x809590000030055,0x9000880809990000,0x440599000000825,0xd9000104809d1000,0x825d1000084c0,0x4ca000099c058a00,0x57fca0133820,0x50a0000afc114a0,0xb84058a000080,0xa07c2000080911c9],p64 [0x820054a00002,0xfc115a0000834058,0xa000082404d2000b,0x80817d2000400809,0xd900040080959000,0x68080999000102c0,0x9d1000083005d900,0x83005590000844,0x599000080825d10,0xb80809d9000080,0x809c9000600809d9],p64 [0x9e1d90000a,0xf404ca000008463d,0x9000080863c90000,0x808dfc9000b80893,0xd9000080893c9000,0xb0c04ca00000d83,0x79a000006c9fca00,0x1b02405920027824,0x5c2000006c13d20,0x25005d9000000,0xa0bd900000017fda],p64 [0xca3f100000,0x94a3d90000030057,0x9000000595e90000,0xb9c054a0000b8005,0x8a000080a03c2000,0x808d3c9001c8081,0x7c2000082404e200,0x680809a90000830,0x569000084405a90,0x80951c9000080,0x825e10000a0c058a],p64 [0x80ce2e900000,0x16f79000000167b,0x900000011ff90000,0x94d3d9010189460,0xca00000005fd9000,0xe463d900008c06,0x3c900018c063d900,0xc081d9000080c,0x92e9000089493c90,0x189493d9000005,0xca3f90000004a3e9],p64 [0x10181c342200008,0xcdee900000016d7,0x9000000023b90000,0x1a5f9000080ce0,0xe9000000521e9000,0xd21f100000445,0x5b90000001fbf900,0x84455a90000005,0xfbe9000080c6a6a0,0x80c6a62000080,0xd58ca0000001d379],p64 [0x10186808e900018,0x683df1010185834e,0x2180080c34e20101,0x8681062000080c12,0xe2000000412e2010,0x186808e100002440,0x9e9000031806fa00,0x267d90003868,0x93900008ac352a0,0x81c8d2a010386,0x80929010181c342a],p64 [0x308b7900000,0x1fff9000691409a,0x900008308b690000,0x5ffe9000096c1a,0xaa000096c08e9000,0x80d00aa000080d5,0xcca000006825f900,0xc06817e20000868,0x3de9000011809e90,0x86825e9000080,0xc8cea000000412ea],p64 [0xc5fd900000,0x1c5f9900000c85fd,0x9000000065d90000,0x985fd9000009809,0xf9000089817e2000,0x89809e9000080c4,0xcf2000080c4ce200,0x98e5d90000000,0x1979000000165b90,0x1a3f9000000,0x63eea00000064cea],p64 [0x84433a900008,0x6425e9010186408e,0x9000080c86aa0000,0x65f9000010c5f,0x99000006465d9000,0x9009d900008901,0x7ca000089009c900,0x80c48da000080c,0x48ca00003f05fd90,0x9065d9000000,0x45fd900000045fc9],p64 [0x1c80463c900008,0x2c63e9000080c62f,0x9000080c62e90000,0x8c81d9000000481,0xf9000000481e9000,0xc81f100000303,0x379000004433b900,0x6425f9000c034,0x33aa00008643de90,0x686409a9000c82,0xc09e900008303369],p64 [0x10181c08a901018,0x1c50a900008d051a,0x900018d051b10000,0x81ca1a9000181ca1,0xb1000080d06aa000,0x80d5ae200000020,0x9f9000009425f900,0x894d3c9001c894,0x17ca000000644ea0,0x89425e9390080,0xc4aca010189408e9],p64 [0x81c412a00000,0x6057aa000081c3da,0x90000b000eaa0000,0x8ac26aa010384c16,0xaa180081c26aa000,0x81c12aa000081c1,0x2a200000ac09a901,0x384c08a90000004,0xa7a9000081c19290,0x81c25a9000080,0xc56aa010181c102a],p64 [0x80cf8ca00000,0xb425f900008b43de,0x900008b425e90101,0x8b408e90000001a1,0xf9000000580ea000,0x80c50e90000004a,0x1e9000000ca1f100,0x1d2939000001d,0xa1b9000386c13920,0xa7b9000001,0xc1939000001c25b9],p64 [0x183408e900018,0x3408a901018cc08e,0x900008cc08e98700,0x80c08e900009b408,0xe9010183008e9000,0x80c18e901018300,0x869000080c186900,0x80c22e90101844,0x8a9000080c22a90,0x80d50e9000080,0xc24e9000080c24e1],p64 [0x80cd2e900008,0xd60ca000080cb26,0xa000080cfeaa0000,0x80c3ce9000080e46,0xaa000080dd4ca000,0x8cc1aaa00008cc1,0x6ea000c00466ea00,0xb1806ea000080e,0x3c6a000080d34e90,0x10182008e9010182,0x869010183408a9],p64 [0x80c44ca00008,0xc40e2010199c102,0xa0101888104a0101,0x8801062000080dc2,0xaa000080d10e9000,0x80c84e901018201,0xaaa01018201a2a00,0x80dd6aa0101834,0x84a9000080dd06a0,0x80d32e9000080,0xdce6a000080dc0aa],p64 [0x80c58ca00008,0xc74e9000183409a,0x9170080c08e90000,0x80c1969000080c23,0xa9000080c25e1000,0x80c44da000080c4,0xf20101888105a01,0x188010720001834,0x8b9000080c18f90,0x80c1879000080,0xc22b9000080cceaa],p64 [0xc00425e100008,0x4c24e9000b80425e,0x900009b424e90000,0xa1425e9000000dd3,0x7900000cc3df9000,0xc8979000000cb,0x1b9000080c106a00,0x80c1aaa000080c,0x8e9000000c19790,0xc23b9000000,0xc25f1000080c6caa],p64 [0x845ad8900008,0x459da900068109ba,0x900009a008e90000,0x8309be900008309b,0x6900008449ba9000,0x99009c900068480,0x9a900008f424e900,0x83025e90000830,0x2569000084425a90,0x82025e9000082,0x2569000083425a9],p64 [0x830116900008,0x301b290000830176,0x9000c00419690000,0x8302669000094c19,0x290000831fd69000,0x3409a900008f42,0x2a90000830232900,0x82023a90000820,0x232900000441ba90,0x84417a9000c00,0x423a9000084c22a9],p64 [0x7103409a900040,0x2c09e9000402c096,0x9000682c09a90000,0x425e9000c03409,0xa9000c02c09e1000,0x983408a900008240,0x8e9000082408e100,0x568e900008f4,0x18e9000083017e90,0xc00419e9000603,0x4092900008f41869],p64 [0x86c12ca00008,0x24cce2000c00412e,0x2000082410620000,0x8241aa2000086c12,0xe2000086c12c2000,0xb8043de900008880,0x9c9000088009e901,0x1102009490110020,0x969000000419690,0x403409a9000403,0x40929000000423a9],p64 [0x9103d6900000,0x4896900009603da,0x90000004b1a90000,0x687e900008483d,0xe1000086c13c2000,0x84c3ce900008d81,0x2aa00008b012ca01,0xd82426c200008d8,0x12a200008b012c20,0x4ccea000082,0x4106a00008241aaa],p64 [0x85960ca000c0,0x201baa000c0201b2,0xa000c03417a20000,0x9643de900009643d,0x6900009fc3da9000,0xc00489e9000c0048,0x969000c004b1a900,0x8203de90000820,0x3d6900008343da90,0x82c3de10000b0,0x83ce900009103de9],p64 [0x5a3e900000,0x5ebe901110201b0,0xa01100201b2a0000,0x835eba900000056d,0x690000005a5e9000,0x56f6900000056,0x7a900000051fe900,0x88817ca0000880,0x17e20111020174a0,0x11002017620000c6,0xc16ea000085974ea],p64 [0x30233900000,0x45ad9900000459db,0x900000309bf90000,0x309b7900000449b,0xb9000019009d9000,0x3025f900000302,0x579000004425b900,0x5c25f90000214,0x25f900000047fc90,0x8207f49000099,0xc412a000000565a9],p64 [0x11020095900100,0x200979000003017f,0x9000006019f90000,0x30117900000301b,0x3900000301779000,0x60197900000202,0x3b90000020233900,0x4417b90000020,0x25f9000002025790,0x3425b9000014,0xc19390000031fd79],p64 [0x1b06c1392000d,0x93c13c200000047f,0xd900008207f59000,0x7fd900000207,0xf5900110201b1a00,0x343db9000002c,0x3df1000086c12d20,0xc8012e2000008,0x809d9000008009f9]]
def p10u2d5 := pageBank extraWords 7 369 46 #[p64 [0x380,0x5fa4000080c70e90,0x406070f8a401018,0xd40a290040635028,0x8400068087789000,0x1a57240104808,0xac1004043402e04,0x8e005c90043e,0x205f04010387c05,0x980c042a02a0401,0x1a8080b0900c6a02,0x2c44010180896c1],p64 [0x2160,0x8aa4010b06804c20,0xc875e400060,0x5417e1000181505d,0x8400008321d69000,0x197640000138,0x81d1004360902b04,0x183476a900002,0x36cb24000080da6,0xe100000005f76400,0x177f90000001,0x5f724000000577e9],p64 [0x434020,0x9704010191804c20,0x2090130a030d0,0x808c180c0e1a010,0x8000080921c1004,0x63501108000b808,0xa3d1000020228f04,0x4044392900000,0x16aa9e4000005818,0x79000001608ae400,0xb02008690002c0d,0x22a400008581869],p64 [0x40e022,0x8604000000a09d10,0x212074400008,0x881c100018020cd,0x640d010640989008,0x320b027040106008,0x334900422020ce24,0x10106425c100000,0x43396640000004e5,0xc900000073966400,0x3005590003402,0x9744002300809c9],p64 [0x45a020,0x97040000808a1c10,0xe940146400038,0x9a1910000053016,0x6400038300519000,0xe0209644011584c,0x48a81c260205a08,0x103824048200056,0x202626070980808,0x8900002530162401,0x383005090040e02,0x960401010d05181],p64 [0x47a020,0x9304010600825c10,0x418020950401088,0x825810041002097,0x401040082541004,0x1a02096040109808,0x24c105c020209704,0x13680824c10050a,0x209704030680808,0x8900466020232401,0x183004490040611,0x1224010180824c1],p64 [0x47a0c0,0x1124010602005490,0x4180d0142401060,0x817410041813011,0x2401298300509000,0x1a0202624011e844,0x489004181101424,0x104044058900410,0x1101424000883405,0x89004220205e0401,0x984404890000211,0xa2e240d010480981],p64 [0x4120d0,0x1208000086c12c20,0x20c0152408068,0x809890201a02024,0x2400008440589020,0x40b02704080102c,0x941034040b02604,0x80825c104c1a,0x202224010480808,0xc100002b40132401,0x1e83004c90041802,0x5f040c068080909],p64 [0x2084,0xf5240000ac805890,0x20268f040000a,0xd805490000202697,0x40000d580549000,0x350016240000809,0x1fc1000040b65704,0x18d80816c20042c,0xba01308000091005,0x4900002580162401,0x1b02404820000266,0x130801048200442],p64 [0x2b30,0x162400000013dd90,0x84f56400060,0x817d10001808015,0x6400060340519000,0x180205d440008808,0x17910001a0209644,0x29830051900018,0x1101464000600825,0xd100018020954400,0xb80825d10010a02,0x974400000053dc9],p64 [0x25b0,0x61a4000011825e90,0x646023a401018,0x683ce10000091097,0xa400158680929000,0xe46024a40000095,0x1fd9004063018b24,0xe481d900002,0x302072400018c081,0xd1004062524b2400,0x894a3c90000625,0x28f440000adc0549],p64 [0x2031,0x7b24000000465d90,0x11972400000,0xc65d10000007196,0x6400000ca7999000,0x329c7240000030,0x4d790000011136e4,0x9825f10004c,0xb0278400008304d,0x690000211136a400,0x89825e10040626,0x2384002d83408a9],p64 [0x1a190,0xf6a4000886417a90,0x1a19096a401018,0x30326900406110ca,0xa4000010c6599000,0xc125640000044,0x4999000002409764,0x1202c09c900002,0xc12524000084449,0x8900002240972401,0x189008c9000020b,0x17f24000080c5ed9],p64 [0x40e090,0x22a4010382408a10,0x2075a2a400000,0xac25a90040e13092,0xa4010181c4022000,0x62b022a4000080c,0xa6a90040607060a4,0x8951fc900406,0x2534b24001c82c63,0xc90e4020318b2400,0x20df90007201,0x2072400000060de9],p64 [0x406080,0x88a400018441aa90,0x406116b22401018,0x459ca10000233093,0xa401018cc24e1000,0x2b0f6a4000c0ac,0x26aa0040e130f2a4,0x8ac12aa00002,0x7332a800008ac12,0xa20040e093328818,0x81c12a20040e1b,0x4a08001584c08a9],p64 [0x660d0,0x22a40000005c8e90,0x18c03023a40000a,0xd408e9000020c199,0xa403060340829004,0x18b5021a400009b4,0x1869004060c041a4,0x1018301a2900002,0xc5a9a4010194c18,0x29000060d022a400,0x9b422a9004060c,0x88a4010182022a9],p64 [0x2035,0xb1a4000080d6e690,0x20359aa400008,0xc886900002032c2,0xa400008cc3ce9000,0x203749a40101888,0x8c9004062002386,0x311020084980c40,0x802184000080c18,0x6900c100d022a403,0x403408290000203,0x8aa4000080dc8e9],p64 [0x440080,0x9584000403425a90,0x100d094a400000,0x4b4e90000209093,0x840000c7024e9000,0x26d42ba4000080c,0x7ed900406081f964,0x8316a7900002,0x31fb2401018207e,0x4900406671008800,0x80d64a980c4408,0x682a03100201a22],p64 [0x10110,0x5ea4000404417290,0x20908aa400008,0x2422a1000021187e,0x240000d7022a9000,0x211a36240034034,0x8a90000268061a4,0x9a022a90001a,0x64026240000830c9,0x4900002113262400,0x88825c90000220,0x978401110202549],p64 [0x436090,0x2304000096812e10,0x300c05f8400008,0x8819490000220065,0xa400060201769000,0x20c735a4000c030,0x17610000209061a4,0x824186100003,0x5e061a4000083223,0x49000022208e2400,0x88023a90044408,0x8c2401100202329],p64 [0x2c22,0x21a40000b08b0a90,0x18d3a4011b0,0x6c128200002090f3,0x84000086cccc2004,0x360904108010d824,0x1a82088100d02424,0x2004034092900044,0xb02724001002c09,0xe1088100b0252420,0x402c0961000120d,0x22a4000483408a1],p64 [0xc8,0x8d6400000461f990,0xc3256400000,0x4d9c90000208365,0x2401040347f09000,0x20b1ff24010402c,0x7f4900002442cda4,0xb94116900000,0x172da400040343d,0xa9000100d0f4a400,0x5bfa90001a0b,0xf6840000b0888e9],p64 [0x2083,0x65640000000d9d90,0x83656400040,0x347f1900000006fe,0xe400000881959000,0x20065e40000031,0xcd79000002208e64,0x8023b900044,0x808c64001002023,0x3900000220976400,0x8025f10004408,0x956400100202571],0x4d9d9]
def p10u2d6 := pageBank extraWords 6 71 47 #[p64 [0x22b0480904,0x40e66012081584,0xc040444a07048080,0x881002075a009128,0x1c26020920408808,0x320bc08002300825,0xc100646010118200,0x2c08088a4000017,0xc0be4800002ec17e,0x10000101af992000,0x2035db84000e004,0xbe0a031a8080a01],p64 [0xac0ca32,0xec193240004,0x44c0bd0801018304,0xc610020308899420,0x241a020220406020,0x40ba08010483004,0x41010110102f0202,0x220205c04008242,0x202408000096804c,0x10031c0104982004,0xda850130400005c8,0x2648011980824c1],p64 [0x406200404442,0x56130f2a40000,0x40f1a548000c0ac1,0x2a20020704879420,0x4561b04a080081c,0x3666410001582408,0xa90002b048114281,0xc3609022040081cb,0x409508001584c24a,0x9000010396952000,0x222405e240080c18,0x2424801018444889],p64 [0x21b0483082,0x441105e240008,0x220bd0822040441,0x709040080882e420,0x4360908a0411020,0x1a12848200403425,0x2140608068fc1388,0x8100d02027100201,0xa041080101888184,0x90020310030c2004,0x62208a240080c40,0x1150a03110202209],p64 [0x4100d36424003941,0xd9480000021bf2,0x9036090681102000,0x21b2d3040008018,0xbb0800063981761]]
def p10u2d7 := pageBank extraWords 5 7 42 #[p64 [0x158243ca,0x1ac3609022040159,0x6812a1040e1b2d20,0x40afbb064c1ac120,0x2022041039680481]]
def p10u2d8 := pageBank extraWords 4 1 35 #[0x760ca62c0]
namespace Cp8u4d5
def R := chunk book p8u4d5 (fun _ => none) 0 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d5 i n := chunkSafe noNext ok
theorem c0 : R 0 6 (p64 [0x100004804110042,0x284080000402080,0x1e,0x800000000c064,0x8420c85084050242,0x1024108a42348041]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp8u4d5
namespace Cp8u4d4
def R := chunk book p8u4d4 p8u4d5 6 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d4 i n := chunkSafe Cp8u4d5.safe ok
theorem c0 : R 0 8 (p64 [0x18c012,0x2000de50eae7d5,0x433a9eb530cc0874,0x2106310cad99ed71,0xd2652cd43301b808,0x4200811088423460,0x94cc705e6004d433,0x23108418c4108c1,0x2998e0bcc349a866,0x3998c8320ca120c,0x9141ca042209c2,0x3186921b46208840,0xaf10844118842090,0x600484108880d480,0xe604210021908418,0x25331c179b86a198,0xf08420c82182d33,0x1c179833350cc069]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x2421024108a4234,0x830ee619dc2799a7,0x370cc09142106328,0x8430ee6235c27994,0xb30666603e800000,0xe00780600000000,0x105280,0x140a505a090840,0x904211084180733d,0x6e0bccd39a866046,0x2108320800180535,0x1c179803350cc073,0x3190641944419a74,0x282341088238c620,0x2a8218c01a1080b4,0x420c600cc8320c83,0x20c8320c80d54a52,0x8c8302a0a98c6305,0xc884210844304641,0x840888441104211,0x44129428414a0af]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x1402bc0468,0x1dd015e00b54c073,0x10610080208041,0x810101482101b80,0x2e0,0xea018c03b80070,0x4a6604d80080000,0xc02bc0318077,0x2b600b4cc087318,0xc602144219457b84,0xd511aa7b54c33020,0x8c60090010006001,0x47eb84d51baaa298,0x6604380000000202,0x800f1843189f5009,0xe00bc017b9812c00,0xa5000218c4268,0x4f01d200bdcc07d]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x63,0x88010060784050,0x16e025446a9eb530,0xd409100000201400,0x784275c404804f00,0x5e00bdd408c10809,0x2840100408,0x101080782210,0x821948469061b4c4,0x6b84f334e6e1a810,0xe6511a0020004208,0x85181e0100642100,0xf0020080220c005d,0x21044108441280,0x288840910000000,0x1807e804d00e,0xe00c401299810e00,0x2000000c02bc0268,0x71000a0094cc07d]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x60,0x1880510060080a37,0x5c27a88d50cea61b,0x8118002000018002,0x34038815500ee00b,0x4c19841210832142,0x11955311ae13cca5,0x98333501f4c63180,0xa519446b84f511aa,0x2354c30660fa0300,0xca23406501404190,0xa00828210c6318c6,0x910000020000108,0x43b884f009e013c0,0x17bb810e00000a10,0x871109e013c02780,0x2f70660f00000000,0x5cc002c0eb8,0x6d000e0094d4091]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x3,0x18c602146515ee13,0x5446aa8a61980e60,0x2000af0,0xee075c031802510,0x5e11820084050040,0x842bc42788091,0x3eae6082f0910000,0x40015e01c403,0x18063005a20bc208,0x14a000431898,0xd009e03a4017ba80,0xfa210840500042bc,0x427898d109ae6082,0xf07d00802131a010,0x8040284010011008,0x4200806004880000,0x180037403b8,0x6d00ee0094dc087]) = true := by decide +kernel
theorem c48 : R 48 3 (p64 [0x110,0x5780dd001601d40,0x12a9812200200000,0x301dd00c60554,0xad802d35021cc63,0x18085084653bae63,0x5446a9ed530d4082]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48))))
end Cp8u4d4
namespace Cp8u4d3
def R := chunk book p8u4d3 p8u4d4 51 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d3 i n := chunkSafe Cp8u4d4.safe ok
theorem c0 : R 0 8 (p64 [0x210844180d,0x411042108f411044,0x1104411045294aa4,0x6a4ca864cb4a3cb6,0xa4cd06d608498c64,0x190a020c0589433a,0x1000080000800318,0x91186f3287f5306,0x9225403aa81f4000,0x100c2120c0588,0x42008441ac8c2308,0x5f900525143f9181,0x90210842110c0490,0x4210d62110441084,0x41104a512525298c,0x1b4a31b4c31b683c,0x8fe36b044d08420c,0xa01cc37a00536904,0x79908419061bd123,0x69123206d338c37a,0x6d264c3368ad525,0x36990ec387970da,0xe1e4c8368c379b46,0xd0cf83c007800019,0x1c400000024006,0x58001000010046,0x4671dc67660831,0x9f833d18c1130000,0x8064180310840,0x108446118427c9c2,0x5143f91815e21084,0x2110c00904210d62,0x11044108441104a5,0x294c2cc6d28c6d23,0x46da0f2438dac109]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x10,0x842148506886f10d,0x6451364108581485,0x210de29104410a42,0x9086f14882209c3c,0xb86d20da21d6455b,0x87971324c0da0888,0x6f70866810000000,0x2c017a000400000,0x408000000810058,0x2129563bec5ed8c,0xfb36e3f8ee33b046,0x433884338842518,0x833d8421bc422088,0x358842208822126a,0x209407888f3bc6d5,0xec8f8ec8f9258c19,0xd828a6501e000804,0x80010008b08425,0x20ef42f683051471,0x9e86118190800840,0x10806f0882209c00,0x1993330267d4697b,0xcc4ba188605f0200,0x2400000000b,0x421ac000008478,0x1600844048bd92f,0x762a6cd591241e18,0x21c21bc42119041b,0xc4219c4211093410,0x421104410e64d188,0x22089333c938ec6d,0x2a49369c07e0cec1,0x3110de210de23208,0x210ce2108849a082,0x10a4411044110460,0x34449b6e49c9236b,0x5649b4f4a0cec12c]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x842110607,0x5044108441104410,0x6b5291ad208a5208,0x841867993254932d,0x28f268932468dac1,0x2201806029c73900,0x38a0cc0a143ea01e,0x5008441106411063,0xd0a1f506411c873,0x803ca10431899310,0x6f420c642cc8d18c,0x2ee6319064284830,0x3245126840844108,0x44118c2f18c0b914,0xdaa834912a0554c,0xf51084211884409,0x606484208842228,0x8a22514406a83514,0x2302f8842110605d,0x44108423d044110,0x4411044114a52916,0xb5113264a3264131,0xe411266836b0460c,0x6528155126680d43,0xe98af51946519449,0x9b4a1f4da5194626,0x5c36b8797132e1e5,0xc6519456a8ad24d4,0x750faa24d45695a0,0x9a87d50faa1f54a1,0xc200000000005080,0x1200000003988cf,0x10fe22f44688a0d0,0xfea606680000000,0x8c3e800398000,0x80000002002d65,0x294a1fd23c17b834,0x70da8ea438f2c113]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0xca094001008,0x100020008210940,0x2097414e842d147,0xfe8611819a00580,0x1100000000,0x1100005ac2200021,0xac8807929f1e7e8d,0x47548fc59b182088,0x84010808110441,0x3800100c53989732,0x2634ad663bd0c430,0x30c0000000000011,0x801603800001c000,0x21002c010880117,0xa229c05480891a58,0x1ea0000000000410,0x11800040003990,0x4bd8993015209440,0x5e809f23035c0000,0x840011000000,0x415e00001eb088,0x2008014e948ea5,0x48eaa18ea5e8ea51,0x8dac122319064194,0x24181f2289340844,0x13846303a4368c41,0x108a3454738d254a,0x8155303e84211046,0x210824181f210422,0x208f220c1430282a,0x5101a8d14708c0d2]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x8421084430,0xfa4108421104410e,0x6a5104a510441196,0xd88da658dad7e0d1,0x1e48dc10e21c2108,0x4a21042111021080,0x21cc816908b22ee4,0x31c506aa821fc30c,0x2b002c03000,0x0,0xa400b014a528084,0x80bd01a2006d4c0f,0xa021080204422108,0xd182b301ee08cc0f,0x981930061368420c,0x6208460a4c13b821,0x303a6034c0084129,0x4a328ca01842209c,0x2110425282722893,0x529421c54a0948e4,0x246929dc73ba8a60,0x8200401008051084,0x110442208f008004,0x1de864d0c0a28e1f,0xd0c2303340401004,0x19413a004208822,0x10825009b1108829,0xd061a28e1fd0c0d2]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x401004e0084,0x210842109400cc8b,0x5915d21a2422c43f,0xb9821fc334020080,0x20088600e2210040,0x10040500310115d2,0x19640d443fb9819a,0x80000000000cc5e,0x8001000000102000,0x2040000c44252,0xac95d8bdb18f622c,0x7f33c67609100100,0x420000000,0x420004200042705,0xe0b24766c6d1cc12,0x31d4b321c870ff00,0x2c000000b0040b00,0x2058000bc0,0x11000839de6a7c7,0x3fa3d424efb0ee47,0xb043800000002080,0x4000422f44a,0xe80d102ee02f404f,0x887f0be000000000,0x1c4420000000084,0x7800010800108425,0x75231d4cb1d4bd1d,0x4bd1d4a3c10e2262,0x1084a21042111020,0x84221a243448689,0xc711a2ae087f0b9]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x424c8424,0xc8a3208824fc4269,0x441104791044110,0x45106751067420af,0x8f4998b4afe52492,0x3d849d04ec040100,0xa301024110022104,0x7a10644cd159a297,0x1166a2188a06182c,0x4580000001,0xe8002211e0000082,0xbc00040444006f5d,0xc6f8b7c54912d5d8,0x831b682440000000,0x2080007a0000c000,0xe62107628ac05481,0x7704a2027d140cd2,0x688642088d108499,0x1080e50441104411,0x41acc41bd044207,0xd31c7de1325482ad,0x3927c24e824e4210,0xc622088307284108,0x8411e8306e68a4c5,0x4a8c734068e22819,0x10c0008020004,0x8400014422d64,0x2f4868902d119ee6,0x87f0cd108421088,0x61f4821086b10882,0x2084220882528508,0x2941ac723697a36b,0x5f86d479a6087118]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x4010032849020c,0x2208822804d9108,0x420c549847719663,0xd0c0cd000000000,0xb09000000240000,0x86b40002318038,0xc36389e63ab62389,0xe7e2cd2723443800,0x16022c0000001,0x14001108f0004300,0x440004414903798,0xe37953e2a4a92a6c,0x418dbc1220000000,0x1040004500000008,0x422a445480a901a2,0x2a404fa38186000,0x21800000900000,0x24000001800008c,0x21acc54c363a9523,0xa9963a9523a9464c,0x91a2300b00000004,0x1000837d800b0000,0x81600000102c00,0x414a403d1ef977f1,0x8e0db6f61dc93a09,0x10908408864211a3,0x8260fdc1e983930,0x32600c244ca0fc00,0x2010020804111480,0x5840410c89983b30,0x6ee0b4d4431140d2]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0xe2010800,0x4200000148400,0x8460421b8227048,0xe094f8b329ca30fa,0x580000002880041,0xbec00000004040b0,0x2680022000a508,0x16f1cfe31fc639a2,0x67d87724f824e242,0x1023290841851309,0xee114c1c981f3006,0x1186509e00100021,0x404108450040210,0xc4b98a9306ee344c,0x60a188e069210832,0x146134c24b843309,0x66074c0083c21063,0x966419064190641,0x906411ea52946418,0x6f1bcc6318473cca,0xd2a4796bcad69499,0x23499a0961093210,0x8a3209322093f108,0x8220835a08f22142,0x4a0882208a20ce84,0x15e739325495fc39,0xe3b23d849f051404,0x200a40102211080,0x110841897315268a,0x5c6899814311c0be]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x2e80161,0x420000000f0040b0,0x2c800210004108,0x16f353e31fcbb97a,0x5ed8779106244000,0x2028001085d10b,0x6011401e80237006,0x118210b600000030,0x8001080200000210,0x85388a9107622f44,0xbda18227c35c0000,0x14a10b2215402180,0x570042e0041e0000,0x57000001200000,0x3136000000300,0x10808c600a6898ea,0x548ea5e8eaa18ea5,0x1933412214842108,0x4890892f0842120a,0xf1104210aa421044,0x2105040ada6a46f2,0xa46f8b4a75ec6d64,0x88312c0080200900,0x1084610800208442,0x9c4548a2b12ba264,0xd0c113e186010040,0x1085500880308020,0x803580404004548,0x85312ba229d0c0cd]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x8000003002f00b2,0x134031802930021,0x48420c82000618c,0xc30b85730966034c,0x84118c63010a32,0x82f70aaa125430a8,0x2730021040401003,0x2861020c04208822,0x804d90424210830a,0x6611dc1a9a886069,0x1e000000004800,0x480000010d,0x6804202318038a26,0x389e63ac7238c6be,0x2ce9411310ce210c,0xe21094620cf61086,0xf1088220d6210882,0x2088a17c82508712,0x3d2b1b48323f847d,0x18c19d8276010040,0x2014411044210022,0x1104ba0a7412e8a3,0x87f4308c0b901004,0x100650be0210822,0x8825009b1108829,0xd093a28e21d0c0c8]) = true := by decide +kernel
theorem c88 : R 88 2 (p64 [0x600,0xca01740288041005,0x6600c230c6009001,0x6001432b85b50,0x9ea0fd4079803096]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88)))))
end Cp8u4d3
namespace Cp8u4d2
def R := chunk book p8u4d2 p8u4d3 90 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d2 i n := chunkSafe Cp8u4d3.safe ok
theorem c0 : R 0 8 (p64 [0x280a4,0x280a4280a42808b5,0x2e41b2689610a421,0x844112428084211,0x4490a0211344248,0x5023885cd9891410,0xc8ada727487ea85,0xda3ac60d7420a3c2,0x1085a129421085a1,0x29421659ed2958c3,0x924b205fcb3bc2b3,0xb9eb3c8690c7ac39,0x58c1278421084015,0xb18329421081870d,0x32f0842cb2987291,0x8661ea1a30dc9785,0x213dd217e52142cf,0x1344d360a2ca5291,0x7a5a827a37752948,0xbd96a5a91f25e973,0xa65cbbd48bb31f52,0xd17a87b9e899ee89,0xbeac5a3a03f0d360,0xaa4a52917a5a823a,0x37752949252f65a9,0x6a45ecb52d48bb31,0xcdd91ce0797b490d,0x137e5137d58b8169,0x434d829508421085,0x8c1916acec207cc2,0x1684a1085a128596,0x530e45c98f84763d,0x34d0b34d1d34e053,0x34c54e5828042108,0x4221406a2c402d12,0x217242176422088b,0x12089120422088b1,0x20891208722c4c17,0x604a2473a4a4c38c,0x3718eec38c7630ef,0x3c4ef01cefa1be66,0x8eb4210842162fc0,0x59007081f3085a12,0x8421684a16306580,0x7063b0e534cd134,0xf869d1393158c127]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x4210842218472084,0x22e4422088210882,0x2094a24a4a50821e,0x9761a97617976079,0x8e10976008938100,0x4010053845103c44,0x86436880b204220,0x9041088241044408,0x2436888209c47380,0x6391082ed02b2101,0xfa09231ea60b4d42,0xdccd19f003c00000,0x80200b020240000,0x200802c0809000,0x200b783d058bf59,0xc161201001860b00,0xc3161022f4c5e983,0xb078bf5dcbf504bf,0x5852f5c58c1cc000,0x3904001b82c,0x304480000001860,0x800c3040c7d80000,0x400619861a82c61a,0xca030c480186030c,0x6180c330058317a,0x6d00c33d5774bcf7,0x4bcf14bd0b3bd840,0x6842106506662f50,0x189b48374c8420c8,0x317a891b4891905d,0x99c62f505d9ce179,0xb47db2e82ecc8761,0xc63b8bb718e641b4,0x62f4da3682d50551,0x3dd51094df47cef6,0xff210841941598b,0xd40526d20dd32108,0x39cc8317a891b489,0x1906418bd448da44,0x8c8761c63b8bb718,0xee418e731ce5eaca,0x639ce709cdaa2c2a,0x89e2a884a6f83e77,0xb07e400000000400,0x1182c03044a3a400,0x30c0004010058101,0x40100581010,0x100186618420b18,0x6b280c3139c63bb0,0xe31dc5d99ab89d68,0x59d68f9d60f9bec1,0xea07800f00003200,0x5f800000045aa000,0xb000200002008bd3,0x16a0e96a0de0152d,0x4132d4110340512c]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x4632c0,0x304000004000000,0x1014a5285d167029,0xe04fc0c261842638,0x22122b0a4280a42,0x80a428085f26885a,0xd9bf10a421084411,0x242808421104490a,0x210ba4212428388,0x4c0a08376c2d8ada,0x6af48ae8d93351d2,0xed83710828f08421,0xe817b284210b4252,0x84059b5a5230ed29,0x1ce2bf9679b5677f,0xd67a35718f521394,0xc53144eed6b5bc2a,0xfacdf97b2b58c3b7,0xada65ede30c53f58,0xbd918661e245e97a,0xd5cdad6a2ad6b8a8,0x5a16909a26998a2b,0x3294a45e8a3a386a,0x7d4a522f65a96a47,0xc97b813f46eea463,0x977a968bd455ff44,0xd1544d1547d1d62f,0x86998a2a9294a45e,0x89ba386a7d4a5249,0x4bd96a5a917b2d4b,0x5231cbb2ee47c9fa,0x5e9b346a26e2a268,0xa83f02b17434cc51,0x59318c8321404184,0x9128b54200010000,0x10006308e2317a65,0x96a114b70e5419a,0x82b1040000000806,0x1090612442100422,0x1724064821903720,0x6240a541190030dc]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0xb5ad61efc3cfa,0xc5eead6f1863bfac,0x5ee8c330fd632ede,0x30f07097a929967b,0xcced69eed6a2a7b9,0xee909a289f057845,0xe8845e88c820845a,0x8842220732084291,0x44110441185e384,0x753846f2ec6b3846,0x70ac112d40513610,0x8421190241873210,0x8221085ca07140da,0x81a5032a84d40524,0xc3489626896268,0x9621c26e8de82fd0,0x36a0cb25884d1088,0x22088d1244220882,0x2344921c8220ddf4,0xc2491885e98e7217,0xa8d234659a265f0e,0x736694d30732d659,0xed6f5bd62f756b7a,0xdeb17baf187eb17a,0xcae8bfb3da5a9c26,0x5f99d4fd9d56dada,0x356190d673969414,0xab5ad61afc34fac5,0xeead630edeb19754,0xd8c330fd632ec61d,0x8f9c1c265f8d14fd,0xad3ddad714f17e52,0x134513a0aceb4709,0xc23399632997a32f,0x470e8cbd197a32f4,0x929ce639fba32f47,0xd9c2ca9967099665,0xf15b774f7ab51509,0x5f544f889d060400,0x50800120000,0x218c42f885510,0xa22134011a8030be]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x1,0x3200088000000020,0xfd00002200080090,0x4891e618ee6192e6,0x18a66186a5d80223,0x280a4280a4280a5,0x22545011264d12c2,0x10842120cb112428,0x842112242124280,0x8481125e49450210,0x981411a158bd3dcb,0xd344bd6acf57274c,0x1bd84210843ccec2,0x528421023ed694a1,0xf4252fcad6948cb,0xf3db33bda9fbdb36,0xaeef0ace729a2688,0x9888bd10846410bd,0x108b510844411641,0x84411046090c439,0x4411c2469c24197,0x63d9c2338660996a,0x28a00842208c412,0xc45908211084411,0x2820503ca06550a2,0x80c4801864108422,0xc43a08821088220,0x882172a5208a5208,0x840fe3e9ce3b9ce4,0x298e279ce1797600,0x88c12c4d12c4d12c,0x4384dd20d05fa081,0x41964b1084220882,0x491a248844207f41,0x11a2490e41106efa,0x612490431ce42f51,0xa468cb3dccbe1ce8,0xa85a87e983ad6b5a,0xdeb7aca397bab5bd,0xe1f7d62f75e30fd6,0x2f595d7ac5a9c265,0xf99d99d9d56dad7f,0xd4173d673979c145]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x210,0x84418ad41104210d,0xd411044110441104,0x5294a45ac5494e73,0x92e7390a638c2738,0x1e5d80224e22d442,0x2d442128c42d6c21,0x17a2110442e44211,0x44111455904a117,0xe6e8ae5d92a6e906,0x6e8de228365a80a2,0xa801004020144110,0x442100221101da09,0x3410281b5c2fa043,0x2006190020080200,0xca2ac04210441104,0xa01d22211048a07f,0x4152e17502086900,0x1600000000440000,0x440004400045,0xc9048f11fe1f7c53,0x9862cf83d284010f,0xf140521405214052,0x14045a9725293c42,0x8c42908421104490,0xa021084411242808,0x442142490a04710b,0x9b3122820bb15b46,0x8eb9aa17662b1836,0x6080000000900000,0x4e8845c8000,0x10dd00004c88421,0x489f912b61eec358,0x720ae00511d00000,0x820009d000080,0x4226c449807900,0xd2015401b90030c8]) = true := by decide +kernel
theorem c48 : R 48 4 (p64 [0x20000000000b3,0x17a0004000000408,0x810000af10,0x94ab0af627ec46d8,0x7512c1d2d4051270,0x2108010c8420c599,0x8b1713a622cc3998,0x4908c328b1000402,0x40008002084250,0x80ed04da08940e,0x2e18d00c90030dc4,0x2106410c5798ab71,0x32621cc569847078]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48))))
end Cp8u4d2
namespace Cp8u4d1
def R := chunk book p8u4d1 p8u4d2 52 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d1 i n := chunkSafe Cp8u4d2.safe ok
theorem c0 : R 0 8 (p64 [0x5014,0x850148501485010d,0x2368ba4f105b10a4,0x2108441124280842,0x1104490a0211082c,0x9242811c41b6c9e8,0xa081bc56d09ba10f,0x41c8de1683a078e3,0xc207dc21085a1294,0x21085a1294216b0a,0xf29587791b321c47,0x146c4b46c4146c37,0x3542b06c0d154011,0x3b8421084053b0a3,0x29421080ef0d2970,0x842c3b89f290ee3b,0xea181c44d12cd50f,0xcd50d4d50a41902c,0x8700452a52948711,0xa449d08fa94a438c,0xb52d48ad1c46dd0d,0xe22ea4378f7a9687,0x110c4131c3f31c33,0x4fc2705c0921c011,0x5e94a521c4690f74,0x1dea5291b238cb52,0xd487196a5a90de3d,0x923226c71464390d,0xcc70d4c70cd3f094,0x1501c8700457a108,0x4210b06321a55184,0xad842d094210b42,0x50b0ee17c86d1ef0,0x16856438524384e4,0x384a0980a7680228,0xa421084221411a2c,0x40851220da420de4,0x22088b1208912042,0x2088b12089120872,0x2c4c0de0fa244d9b,0x24c387770f6ec387,0xb0741b28c1928c17,0x28c1524c131e5842,0x10842c3982321b61,0x2b610b4250842d0,0x942c3ac8d9c607b0,0x3c0d21c0b21c0921,0xc073b40500c01140]) = true := by decide +kernel
theorem c8 : R 8 3 (p64 [0x7800f000032,0x39800000048194,0xb000200002008c,0x308d2338d22ee053,0x1a4491a43d08c111,0x2c00000008064186,0x5108401084418c82,0xd9051208e40ed418,0x90210c8108421088,0x6184821086d10882,0x20842208825294a1,0x64571bc4f1bc451b,0xc5f1ec2f1bc1f118]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c8))
end Cp8u4d1
namespace Cp8u4d0
def R := chunk book p8u4d0 p8u4d1 11 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p8u4d0 i n := chunkSafe Cp8u4d1.safe ok
theorem c0 : R 0 1 (p64 [0x842,0x10842c1082b204e1,0x16e10b4250842d0,0x942c11cb008e0290,0x3c0d0d40b0d4090d,0x40726c0500c01140]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p8u4d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp8u4d0
theorem close8u4 : ¬Possible full target (MorningSuffix.rootState 8 4) := Cp8u4d0.safe 0 _ (by decide +kernel)
namespace Cp9u3d8
def R := chunk book p9u3d8 (fun _ => none) 0 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d8 i n := chunkSafe noNext ok
theorem c0 : R 0 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d8
namespace Cp9u3d7
def R := chunk book p9u3d7 p9u3d8 1 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d7 i n := chunkSafe Cp9u3d8.safe ok
theorem c0 : R 0 7 (p64 [0x4028000,0x100a0040280100a]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d7
namespace Cp9u3d6
def R := chunk book p9u3d6 p9u3d7 7 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d6 i n := chunkSafe Cp9u3d7.safe ok
theorem c0 : R 0 8 (p64 [0x4780a18,0x8023581910841180,0x640100c0500100a0,0x2800800f]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x92a4a0280480,0x50120380603c4210,0x40300f080500f1ac,0x284200a01403014]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x160140281,0x2028038050000018,0x640d0240500b01c,0x500d00a0340b014]) = true := by decide +kernel
theorem c24 : R 24 4 (p64 [0x8,0x3c040000019,0x108400180780d00a]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24)))
end Cp9u3d6
namespace Cp9u3d5
def R := chunk book p9u3d5 p9u3d6 28 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d5 i n := chunkSafe Cp9u3d6.safe ok
theorem c0 : R 0 8 (p64 [0x64d802225,0x4406401800028001,0x803c000a8c050043,0x308c63284f05a421,0x8520c45211a4020,0xa1082210a420c452,0x10804b108c211008,0x285088812884028]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x108420c6208405,0xa841106311021019,0x2108519025208440,0x1e210822044410c6,0x5211a42100b42420,0x482288a423480411,0x21024108a4234840,0x2089084090422908,0xd2010505100b501e]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x84,0x11004088442108d0,0x258908409041088a,0x4211a40282844401,0x403c240842100f21,0x6418c82200b4004,0x400c00180f00,0x4000020000301ba,0x948320c6018c6037]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x1020000504,0x4000403280004000,0xf1080000a090840,0x4821148469008c0,0x100018001,0xc00a00000000000,0x40000218012c0842,0x10a408844211a046]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x2100501421,0xc01e45194a20ca4,0x3100a309e6055200,0x280c0001403c0002,0x4084028220002019]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x242108510c,0x8423407824208811,0xc84211a04100001,0xc050141000284210,0xe0320000002000a,0x3c22023188200f]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x21084294a4234803,0x741044108078c722,0x80500b5012a52800,0x32000000100a003,0xc250209108400865,0x211a401e00000010,0x180010cc08c000,0x100000866041]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x84208c82,0x7504aa87b401a860,0x2f81ea8972088b60,0x592a08c079325cb0,0x5b024950412200d1,0x840468419045084,0x508320c80250802,0xd420c85084802831,0x8ca4200d4204203c]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x2104400864210803,0xc1000031c8410168,0x800b884204c40002,0x2404b001e5c82e2d,0xa6a0182a0960a984,0x4a8808c003cd0904,0xc5b4d40104641040,0x144208832088028]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x1084214432108,0x37421083208046f,0x4b19544d1360190f,0x23c8b62db05b0372,0x201910040466020c,0x600144018c4a9800,0x10017c4211884e90,0x19212aa1ec8c05a4,0x21084100001104a8,0xa31908d2108078]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x1f6cc0500,0x11801d09c0a00000,0xa40652800046,0x9c2106c25028529,0x41198ca528000841,0x18000000a0014001,0xf10a403e032a07,0x54a528801081b041]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x10,0x6220b427028005e0,0xac250280c5889f0,0x23601680000c54a5,0x5e1081e10c731c1,0xf0230b582d83ace0,0x16802d0294158220,0xd81e000148008023]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x1780798e01,0x4a108050190102d0,0x2e0462305602840,0x4128c0981908c,0xa00000184de8,0x89100f600a54c05f]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x21980f00001000,0x200f108429,0x8429021200f0fd6,0x719f6300a0420cc0,0x401180003088f10,0x66224403da980b40,0x701900620014]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x1464,0x106318c63182704,0x642108320800016a,0x1044190440000648,0x420c8320800940dc,0x1a80ca0000,0xa046001060000030,0x16800830000000c0,0x64a320c83180602d]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x80000036c0de,0x809d006a8602f800,0x8000040180b48821,0x1e0000002940,0x280c908400c8508,0x405a421046406a8a,0x2829401a8602d000,0x80000801800301e0,0x80000400006037]) = true := by decide +kernel
theorem c128 : R 128 6 (p64 [0x8420806,0x406e8a2833403246,0x2f9084208c81451,0x4512282548c05f20,0x6e014404780,0x9d23016800400000,0x5a0000000100,0x180dd084184636,0xd44898953510c05a]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128))))))
end Cp9u3d5
namespace Cp9u3d4
def R := chunk book p9u3d4 p9u3d5 134 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d4 i n := chunkSafe Cp9u3d5.safe ok
theorem c0 : R 0 8 (p64 [0x18c65200a000c,0x8ca90800000000c6,0x3181f41ef03c0000,0xc8022e000000121a,0x8002c00380000802,0x454c1720f001eb00,0x640117000000090,0xd400160004007806,0x915305f18c6320,0xca520caaa0403784,0x378c2303c091510,0x8464111510911108,0x444d504122a21113,0x51091945489a9882,0x2183854221144432,0xa85750b3b9754310,0x83988421084889,0x841085210882208,0x4220882238824316,0x80af000440004200,0x80a1004220140064]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x6320c83194,0x441805429234188e,0x238c65a504420c14,0x8228c842108220c,0x2a0884d508210c6,0x4210809110942108,0x4200c8210042122a,0x6218820781084210,0x848a90c410842108,0x4200d46208023102,0x58421084200d4620,0x8421088620919109,0x115282a20889aa88,0x2228320c0018c000,0x294050040528,0x19010000000001e1,0x800800008008000,0x1000014842505,0x7800000000078420,0x200000020020004,0x4000029084a0af]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x184421042208822,0x218b21b441288a41,0x442046184421042,0x208822218b21b441,0x288a21082210245c,0x221082110444110c,0x5a0dc209c4710442,0x43822473b3c5016,0x25a44059c4e28320,0x1ee03567e38ae701,0xce0244e445c00080,0x8007396913911,0x7064000204000101,0xd9109c0581221000,0x222221046320c832,0x8c8300e652668339,0xc8718da318c60912,0x1084518884108830,0xe420844426a4078]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x318,0xc8320ce32939339c,0x8718c601cc6e18c6,0x3182584842102109,0x821046519083246,0x83208e42139404d8,0x8c8898c6308c2418,0x8e4200b318c648cc,0x6318c12c800d0e05,0xd064192341815439,0x115190648d39320c,0xe721393380932460,0x2f0c6318c9188729,0x46519442208a7114,0xa5a50a48d4630268,0x221012c611084108,0x82208885a486d114,0x65288221021c4211,0x462108241813210,0x4222135203998442,0x1042208822218b21,0xb441288a20884087]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0xc6418c85190a321c,0x8338c631884318c6,0x8240884208885a4,0x86d104220882310c,0x4110810e2220c0c9,0x42108845a446210,0x8220844427223188,0x40a5308842084411,0x444316436888128,0x8a41104404899064,0x1942418172293943,0x84e221c23196921b,0x46208840af319483,0x28423006a4084068,0x846454c64208208c,0x3190642848302a45,0x272810882708c65a,0x486d18c4310c15ea,0x5194650844138c23,0x1819229393184a52,0xd245272a208840b9]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x108420885,0x1106421084192533,0x1c979b8661a81224,0x21b4446888269484,0x11043111541908d2,0x4698b18a0a5291f1,0x23a0692108320864,0xb4cc725e64ccd433,0x1a4000180202049,0x289824bc4018a866,0x398000338c03000,0xa00140528845280a,0x503c014000840200,0x40008a009442108,0xdc0009400084010,0x1420104401140c82,0x3190632046418864,0x3908338c63192331,0x8c9198c6319230b9]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x18c6,0x521064084a495cb2,0xa98a5a5545301f4c,0x940600460518ca,0x84ca520caaa0ce3,0x3e63181d210c631,0x8cc0d2318c83108a,0x495c97a9695514c5,0x301b902108c46112,0xf22d24a292523019,0x842114820042432,0x686201b7310a5a18,0xfa4210883036822,0x842208844484445,0x355291ad208a5214,0x8426a19084210442,0x90421888420c9299,0x8e4bcc029986a04b,0x2108318821192533,0x1c979969350cc073]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x2108429,0x621108468c92998,0xe4bcc039a8660461,0x8c641908525ae4bd,0x499aa8a62980dc81,0x188c225e44cc9452,0x5a4602d104211184,0xa11d722d264948c0,0x5f00006718060008,0x2505200104a55d4a,0x4114a528405294a0,0x85ca106311421182,0x5331cc32d26a1980,0xdc8418c4108c1199,0x8e4bccb49a866037,0x2106318823042666,0xba949b86a1827073]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x2324a6300,0x3501801980063294,0x1308c432048ca106,0x71831318c60bcc64,0x8cc6318c91887010,0x84010221108468c9,0x2998e4bcc099a866,0x460108400864210,0x6494cc725e6e1a86,0x603c008420004110,0x221115432686202,0xd7310a5a1812c632,0xc833848305a4526,0xa830846444824d44,0xe308c606c864d4c4,0x310c1b8210882310,0x84120c1690841084,0x4221352041284422,0x882121884a51c724,0x286202b073708842,0x2042208422084e23,0x908400284316808c]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0xc,0x800c080006328ca,0x52906418c63181e1,0xc652820758465180,0x5000a52821008c6,0x2094a096318c6419,0xa020c1889486a10,0x603800008003181f,0x11915305c98c8320,0xc8501060bc4a4350,0x80004031806000c6,0x7446454c17c6319,0x48328c832aa8100d,0xe100de308c630410,0x3288a01800328,0x5280a529415004,0x528244084010222,0x888423460d4cc730,0xc0b9a86604381080,0x204422108d183333,0x1c979837350cc087]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x6100c6100401014,0xa55c4a02940c8430,0x421108401000008,0x11029122420284,0xa091300421100010,0x84200800088ab89,0x1210142504898c83,0x20c0509060dc8a4e,0x5021104e118cb490,0xda31846205a18c65,0x290a100c8ca0c91a,0x401004031827087,0x4210820088128c64,0x2108d20c92998e59,0x4c0c9a8660528000,0x6a005806000000,0x6000000280000,0x4a00580a529417c0,0x198016018000,0x200000,0x23002c05294a0b9]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x2108c210842444,0x42107a4319552004,0x8c80011821084411,0x421284000230842,0x128c410844408421,0x48c83208861108,0x2208821008204b31,0x8c8320c8328c8320,0xc85203932948318c,0x637bc13661008411,0x4210881d9144504,0x17c4210842220392,0x848888c22084244,0x482208c614206305,0x7884210844324641,0x848888441104211,0x44129441414a0af]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x80286c420,0x892512c625c50c06,0x4118001084010800,0x1004002880be2108,0x4010886110481084,0x10000c8400aa310,0x7e275c4b88125330,0x17c040000286c492,0x896312e220f4cc06,0xe100c00084200840,0x802b2940be4221,0x884b50b8a92d4072,0x864c17c421094611,0x102108020091905a]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x42,0x1284420842444422,0x880123200039810,0x84010441925331ca,0x299c5350cc073421,0x6411069bccc728a,0x6714d43301b81000,0x1e10800800,0x80080000001000,0x108431282d00000,0x3c210010000,0x10010002002000,0x109571282d00001,0x9460180020942180,0x4129575294a5284,0x5294ab85790c9a9,0x8c651884320888a1,0x46718c6318c648cc,0x609b108425084212,0x2261084211046064]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x209a2122331104,0x709a25a104201084,0xd501044038040092,0x4101912231248430,0x1c441108702810c6,0x418c8219064390a3,0x38c648cc6318c919,0x8c648cc60af10842,0x108844348210a421,0x1084108442104e21,0x423a0415e201082,0x280f0848208a03c6,0x12822309111194a0,0x98c451946320caaa,0xce318c6100c60b9]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x2008410055009,0xe2c82090820380a1,0x35c65181048e0394,0xe43889aa9ce2222e,0x70053029ca0b80a7,0x384b3394a099491b,0x9c60e61222212222,0x1222215c55208486,0xa1a2444441222410,0x8488904411044138,0x48c87a82c0000004,0x5800b000014c0041,0x1350000045955001,0x1111111420334000,0x4100000a6000,0x6001351101e084,0xd11d11a084468842,0x104d210820204941,0x104104d913520a22,0x7a0884d4844d4887,0x96822089aa08821,0x25671111411080d7]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x108441204822624a,0x112f270d41301b88,0x216c0508216c050c,0x632888328c441955,0x41044108463101e0,0x4842048200064c4d,0x4725e6e1a866039a,0x1081208a220c8420,0xc989a8e4bcdc330d,0x4087210da2234442,0x2e452104410c4454,0xc4469091a634a282,0x94a47c48d81ae051,0x570008288882041]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x63194,0xa428823222832468,0x20882208c607d000,0x6500c0039400294,0x528040294a0a941,0xe24204451108468,0xc319a8e19cdc350c,0xc07d121022190846,0x8c309a8e4bcc329a,0x86603e90c9898c01,0x8c0600c203291932,0x804320888a146718,0x5f318c6174c648cc,0x6324663082088420,0x8443111521115434,0xa852d1c70a6852d0,0xc09b710844088220,0x844508484218b203,0x4884210848890841,0x852108822084220,0x882238824202b0af]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x13443210446bc4,0x4e48840ca8220882,0x208822226222a622,0x1017c631948328c8,0x32aa8208c8a90464,0x54c631882c84b210,0x8410445210842108,0xd1931351cfd9b86a,0x19812c421b444688,0x8219082209232139,0x3110848d31a51414,0xa523e246c0cd0580,0x318004456c0,0x580000204456c00,0x8227200414a40,0x348160000000c20,0x1115b0016000004,0x2c0000049580082,0x9480061891545448,0xa88c820848688422,0x205f208429184411,0x441185e0c3122a2,0x122b232082121a21,0x8881748210a4411,0x46111151185e0c8]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0xc64,0x18c851906321c833,0x8c6318c63181e082,0x2508c22ba44ccc96,0x9180aa0120421118,0x4574899928a4b48c,0x690210802088419,0x1d331c979b86a198,0xe62908421091521,0x8210a4290902208,0x42208822288240ac,0x168210842122a421,0x421484220882148,0x48112422288240ac,0x1686208c62088222,0x84a5104a502d02c0,0x45bc0000033,0x8002226a00000855,0x40004044426a00c3]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0xe1dd061d,0x5064187341871519,0x379906419ce419c,0x349915454c631835,0xd08518c8321061bd,0x841088426a806e3,0x2046420ca3492421,0x8c3698c0be871908,0x420c832109a99084,0xd4420692108440d6,0x34a0882388822088,0x22088239ce722d60,0xa0108421200822da,0x47748a7938600c4c,0x7802c3c6738b0ac,0xe06e231906320464,0x190e428ce318c648,0xcc6318c6319230a5]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x421,0x85294832ee6c3dc,0xa7986f300e6603eb,0xb2252e2e6b1491ad,0x715a41547d50f6a5,0x29715c5cc6b98e4b,0xdc34b96908242146,0x418c84210422109a,0xa0168c6418c8328c,0x8319067390e318c6,0xd18c0fa8419438a0,0x863195531103c988,0x84d4c4426a2104b1,0x906419064210a208,0x408c642828329413,0x28c6349285194672,0x6b318c6318420a5]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x108318,0x46410c8321044088,0x2110190c64188832,0x8c8311067104e118,0xc6318c2110812241,0x21994106853ccb8a,0x16923017c881fc42,0x119922d2453c83c,0x99711301e1083214,0xa32e26635c999877,0x32d266039a108320,0x7b32da66378a7987,0x532d26603c210642,0x906894cc6ba8b30e,0x665a4c4083c18c65,0x21081fd0a5c5ca7a,0x93350e2a5a54c087]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x30884208441104,0x4431643688251144,0x110810ee21082208,0x8821b44111421108,0xc800000003b2215,0x1e22345868a09138,0xe08ace1180011200,0x10a00007d138e282,0x44458b0d141207ac,0xe140449803d816d6,0x35897f00d21c17c0,0x58561e339c59c0f,0x4f5b162b6adac,0x20582580855180a0,0x22e63194b0aeee77,0x5cc725eee380909b]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x220c489040000,0x845a406000441110,0x9c88c621026cc641,0x8ca3290648c8a4e4,0x44110e632d243684,0x6310814a0f001eb0,0x64011700000009,0x478016000400780,0x6008c4085f210822,0x44421484207f420,0xcbb9895729e6e181,0x9330294843688822,0x3443210424d04420,0xc648d0848d6d2456,0x75054f48f891b037,0x484094a5210832e,0xe6775dc370c0b998,0xfa2420465210841,0xa3f33baea2cd0498,0x15311e1186110841,0x8822088862c86d1,0x4a2284220884091]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x5289b5294aa5f5,0x3731d34b9e773cee,0x603ea9085354d525,0x5d5258a4828132a5,0x294a5354d729ae4b,0xdc97b98e4bc1f400,0x22004a6894d0,0x29e04bc0978980fa,0x45354d4a55d5259c,0x413190632146418,0xc8720ce318c6108c,0x6318208ca2540421,0x210402216921b,0x440288a000402102,0x804424c0466484b9,0x169229e85c44c06e]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x114d5355f57d4,0x962b608c43294a21,0xca3194d535ca6b9,0x2f725ee6392f0910,0x1100129a099c1408,0x3690502410c1b800,0x29425344a6812f0,0x25e04bdcc06e0000,0x26c99129a25340a,0x7812f025ec603e80,0x5284a6894d04ce,0x8c4118b89d07300,0x50142129a2534,0xa7812f025ee603e,0x8080400025340a78,0x27d06da09f48c073]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x247589,0x489290b380780f78,0x1e00006401170000,0x904f8016000c0,0x401189d0b9000,0x2028001094d129a,0x4bc097812f73020,0x8000280a00042534,0x4a68267046208c5c,0x4f843889b157ac9a,0x5e779de760280842,0xa5e9764d2f3bcec0,0x4b31099229aa6a5e,0x97a5ec4bc1688453,0x5634a5294bd9c046]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0xa2d54,0xa528802cd2d731c9,0x7b8a1731c9984100,0x558080001190000,0x8c80002c40002324,0x4180000502008720,0x80701c028dc62bc1,0x55c0715ae401c55a,0x9c6738a773805281,0xce039c509842339c,0x62a4320842113522,0x8822084239c5390,0x6e00000294000,0xc800008c800032,0x32a0800001800465,0x1911935318349c04,0x20c03232a0100832,0x8c90021039a106,0x28ca1320c8320c83,0x20c8426a8cb9ce71,0x9c645515318c60c3]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x2000442dc80,0x4324215e0b402ec,0x5a97ece15ac0410,0x60994a12,0xc605140a780ab02c,0xae604880002fc001,0x172e109c59b8bd33,0x8a9073120422188c,0x24fa44cc94525a46,0x34a94a2ecc65294,0x5ca5ae639e77266e,0x29dcc08700000028,0x508496898281c0,0x52818e603e91442d,0xd8a494690b13304b]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0x227a4100,0x10882248042dc8,0x2423a02080e33484,0x211a17c6116a2325,0x8978a2c67012c423,0x2d1d625227b38082,0x40580021928e9016,0x210c520888888441,0x11112cc82618e421,0x8b0cd1093d62be2,0x6a42c56c1184a329,0x4243446200ca318a,0x8eb98e4bdc25b98e,0xe04d810251446181,0x4f03ae075c8c05f0,0xc1000825144b28,0x14f0162058c4c078]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0x1e00006f00,0xd5320003246,0x61190d58d657a517,0x53d174a541607088,0x43444001925f800,0x4b009467800231,0xcbd1001188000000,0x10421284e315c65,0x19c0d202ec068b1e,0x7e0aec6023000034,0xd1d63cfc155808c2,0x400204002040001,0x1a28e88421080246,0x4420091910048c97,0x22030cf0e1000000,0x800500021091d13,0x5038053031cc08c]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0x18c63010a,0x318ca6bdca6a98d5,0x514c3301f5084190,0x4420c96998e4bcc9,0x99a86603998c6119,0xa535ee5354c6aa8,0xa62980dc00019905,0xaa052c0c03049682,0xd0006a904a288d71,0x2ca053c0b18980dc,0x8cd8644002d11,0xa6e1084658842164,0x11800000001000a0,0x6098c2a444b28,0x14f03f60595cc0aa]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x300,0xa2819905010d8980,0xc8631808528ca6b5,0xca6a98d5514c3301,0xccc63010a329af72,0x9aa63554530cc06e,0x318c6120d9329d16,0x29aa63554530cc07,0x84210802108520d2,0xc9a59730ca599886,0x3ea946ca94a55d2,0x96b98e4cdd39b98e,0x603c18c63010a329,0xaf729aa63554530c,0xc0732200002b204c,0xc0c029606212d064]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0x9c82204241,0x1065548802102021,0xc5a01f400000421,0x180623a245348b69,0x131524a260438842,0x10842118047448a6,0x91dd2514c1301f44,0x216c050000028060,0x1450332086c4c05a,0x364407459c9cd8c6,0x208842ba51d6727,0x3630104000646051,0x40cc82a30308c05a]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0x210632088418,0xef350ad4bcc3a9a8,0x6603c18c6521083d,0x500028e77156aa28,0x715514c087300f30,0x1807880ca3bcca32,0x8c832aa8338c7698,0xc63ac42318c7498c,0x5487080e70000001,0xbe00192345c00374,0x40394000004,0x38c10829470a941,0xcc84210a22908468,0xc6f9a8e4bcc379a8,0x660412040200086e,0x50a4a06d50768a11,0x80dc42108a210800,0x20dd4296836dc52a,0x14b43021d08318db,0x320c8320c8321553,0x2109aaaaa5294651,0x915454c6554c60d2]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x2000000,0x1009640b8812d01b,0xa064d0c0874210a4,0x210a420cb89a5974,0xe636cc0da1810e0,0x1800000000,0x14a002ca52,0x821c883d40011284,0xa10b120f260f44c0,0x6e001c4020804110,0x4109084204506400,0x6518060010451f,0x600208a62d4a5288,0x1094a5316a515e1,0x86841904200063cc,0xd471f261dcd43301,0xcd0832080018f135,0x1c9798f7350cc06e]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0x8,0x4190632088325a66,0xb4bd4a4dc31d2660,0x41000000007f9940,0x50163035e05c4073,0x8125530244004180,0x30317029a05c407,0x2823b313a0fa0020,0xc0000c06b40a6822,0x501c608fcc408412,0x8c8320c60194d6a5,0xaa6a97151c2a084c,0x138461809680c03f,0x40a3194989946419,0x55419c6274c63102,0x6318c609c3340000,0x1818c814d02e,0xe037c0929980fa63,0x18c8528c632b1972,0x9aac3d54530cc07d]) = true := by decide +kernel
theorem c304 : R 304 8 (p64 [0x4210831,0x8c4420c98998c4bc,0xcb49a86603e90841,0x1907fa101518281f,0xd07a83218c63014a,0x18c6329af728aa4,0xcd545314c0870010,0x1003180d6814d,0x2e203cc01299810,0xe00200001006035e,0x5340b880f100466,0x604128c8020c6318,0xca744bf5354b6a8e,0xf526266046210841,0x904347666b5d1899,0x7131da607c1f5082,0x20c8220d1299ad75,0x326d24c75981d082]) = true := by decide +kernel
theorem c312 : R 312 8 (p64 [0x90840846469,0x48421065dcceeba0,0x7370c16a1812ca11,0x1005219742528e38,0x4743100083700000,0x6000000000000,0x940029,0x4409b41000464683,0xd041a83f4508c06,0x4419011084461165,0x22d24a29251301b8,0x4810898f928122e2,0x43ed51d902906e00,0x2942129a2534,0x9980f9031cc0784,0x2100321465c4cc6b,0x92f31ee65a4cc078]) = true := by decide +kernel
theorem c320 : R 320 8 (p64 [0x108220043210,0x841a3f335aea64d0,0x4985d305e12c0100,0x6062e05341,0x1d822b0476627c21,0xc02000000000606a,0xa053411f8253047e,0x623c230464c4c602,0x3a030103000c6523,0x26119024650a338c,0x4f98c6311e6318c6,0x319230fa30048528,0x400180053fae5354,0xeeaa8a619810e600,0x900100060014d7b9,0x4d53baaa29866041,0x45c0002,0xfe8177023a0694,0xc9a1812c8400401,0x11610100019fd33,0xbae6194b3310c091]) = true := by decide +kernel
theorem c328 : R 328 8 (p64 [0x13d029a05dc098,0x82013301f4004000,0x6bc0a68177,0x20a0804cc082040,0x2062f400,0x800000101000000,0x15a0001fa2129418,0x6000000101400084,0x25344a6838019c0c,0x73021c4842002329,0x84197733bae4bcc,0x3298373302300000,0x8000c00180fe81,0x4d02ee018c01a998,0x1220000000100001,0x80d7814d02ee0184,0x199981180421085,0x10c8420d1d99ad74,0x626584c2f9831091]) = true := by decide +kernel
theorem c336 : R 336 8 (p64 [0x1108488,0x422309422ca45a4c,0x928980dc63010650,0x20000632026001,0x4d7b965512aaa298,0x6605508423110722,0x16442546a909305f,0x4210841000000044,0x212a319084234832,0x4ae594c489a815e0,0xf001e0000640008b,0x8002000020091532,0x1abaa32f4a2eb3a2,0xf463035d08419044,0x1a6f331ca299c535,0xcc06e000c000000,0x1fe6301af0,0x52205dc098812533,0x2a8000000041cc8,0x3c000808b80020,0x22e2324abaa32b1a,0x32b6a3298a46c0e6]) = true := by decide +kernel
theorem c344 : R 344 1 (p64 [0x8842c0011284a1,0xd7212e61044c06e]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (appendSafe (cs c112) (cs c120)))) (appendSafe (appendSafe (cs c128) (appendSafe (cs c136) (cs c144))) (appendSafe (cs c152) (appendSafe (cs c160) (cs c168)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c176) (cs c184)) (appendSafe (cs c192) (appendSafe (cs c200) (cs c208)))) (appendSafe (appendSafe (cs c216) (appendSafe (cs c224) (cs c232))) (appendSafe (cs c240) (appendSafe (cs c248) (cs c256))))) (appendSafe (appendSafe (appendSafe (cs c264) (cs c272)) (appendSafe (cs c280) (appendSafe (cs c288) (cs c296)))) (appendSafe (appendSafe (cs c304) (appendSafe (cs c312) (cs c320))) (appendSafe (cs c328) (appendSafe (cs c336) (cs c344)))))))
end Cp9u3d4
namespace Cp9u3d3
def R := chunk book p9u3d3 p9u3d4 345 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d3 i n := chunkSafe Cp9u3d4.safe ok
theorem c0 : R 0 8 (p64 [0x21084,0x6408421110b7c821,0x95990441104412b,0x321959adb62b962d,0xb5deb6d86ae7636b,0x6e82406301065014,0xaf50a400000084a6,0x36a62b58a2a61aa6,0x2a8a605f08421284,0x400840100c20118d,0x91845de461a4a298,0x258e15c000000000,0xf2840000403004,0x44c12ef130d150,0x4c6d4c0bd0000c63,0x186d18e9d8086631,0x80a820c25014af50,0xa40000000de3194e,0x9d4c62d5530d5514,0xc53036c521485214,0x84aec522685224b4,0x21084212bb210921,0x48421088220a0211,0x3442088a2088211a,0x12b310959895d884,0xa311598bc256e212,0xb312bb1088b6cc45,0x662f0b0257621104,0x4566258225662566,0x4572256645bea22b,0x312bd22b312c11b4]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x12b3831b1404ac,0xe106c501404acd4c,0x6cce9c4adc421084,0x45b6617959b61109,0x5d8844111598960a,0xb301a21104456625,0x7aacc05916fa88ac,0xc4af540254c1e412,0xb310959884251842,0x56e2110445662108,0x822088b7d4412db6,0x36ae56aadb61ab6e,0x8c62b76092800000,0x784200200000,0x2000000080000a4,0x252a4cee4b564c36,0x5456ec6d8c0ff021,0x8400000201e4190,0x62110842df331b33,0xcc56b144cc34d43,0x3034816002c00010,0x40580057e00004ad,0xc80020000095b804,0xadd0aed8dabb62bb,0xf862bb5e2c6091,0xca5292bb56601f4b,0x6f529495dcb4e565,0x25eec8d5dab7d395,0x573a92b958ba56fa,0x5ca2140000000000,0xafc4200200000020,0x8000100288,0x4e933b9303930d90,0x3c31b63042c4aec,0x4257623208257625,0x6621088b7d0b7c82,0x1095bb8441104412,0xbb5bec6d6fb15cad,0x55bec358c5674146]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x210a50108421,0x2b32105080852108,0x4220892140421088,0x2142421134424850,0x238921409215848c,0xc6100c20080a5080,0x21080a8399db177b,0x986ba8e636e6380a,0x8618a02108421420,0x25664572a12bd808,0x4acc421405020892,0x1415b81310850140,0x822485056e044501,0x2b722db7124257e4,0x636e74e2841cc85c,0xb146f41e00006401,0x5e80000004acd000,0x580057e240002009,0x5d9959b1b566cc45,0x1566c3559d18c11e,0x78000190057a000,0x12b3400160004,0x4612bb32b383,0x6acd985aaacd86ab,0x3a31822663204a52,0x4a566040802018c,0x20298da98c5aaa61,0xaaa298a01e190807,0x8080780807908421,0x231888330ce9ccc,0x62d5330d350cc0c1,0x2bd0015e8000518,0x57e00080007800,0xf095999648002009,0x59a95bb1bc38f56e,0xc56ec355bd18c134]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0xa703720959,0xa102576422086420,0x88330f42964a0c87,0x39ce338c0d508066,0x8221063083288842,0x1002110441904419,0xeea14b2506418189,0x1c8718ce302f410c,0x8d18c0b508323463,0x2e512342b5320482,0x2108108824190605,0x6241987914b7d025,0x6a456a232bb42186,0x90da4215c9908572,0x4110827642108422,0x148274588095122,0x2b72115a91162411,0x2240844111624112,0x2410ad5162615cb0,0xf44972b232615aac,0x156ac355ae15ab6b,0x1a14210832811997,0x2a010996ca16d990,0x8419065ca857265c,0xa8572642b9738cb9,0x57cb95321cb15cb1,0x5cb15cb14c832e53,0x2e532e532e51a031,0x94a03ea5be603aa5,0x9265f6a328ca3297,0xc9b4a5f26d28ca32,0xe572c572c572c572,0xc55397ca8c65cab9,0x587a964a96fa964a,0x964a94be46a84210,0x8420362576203380,0x2ee5104210842576,0x29114412c110b025,0x76296191b962b882,0x22b972e5209cb956,0x29342576470bd800,0x584200000,0x5210010000400,0x4011a4cee54937,0xd930d566c6d8c0ff]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x108457246,0x624221413d044321,0x22b722b922b92110,0x44110ae49822b922,0xb942e522b942e522,0xb97391ad215c930e,0x7215c93085728572,0x3448429c10444211,0x2110444210134ca,0x52f91195d91012c8,0x6d110ae4c442b911,0x10c3c86d104e2388,0x221050d083204657,0x6244886d09123210,0x8708842084411044,0x430f21b44130d236,0xb208840fe420ca11,0x95d910c3c86d110b,0x6cc8420c22108810,0x8822088861e43688,0x81288a2088410852,0x162a10a53962994c,0xc54ee194b9d46092,0x8729c23281d91cb6,0xccad4c211040a54a,0x1294c3c8a5bea128,0xda94c348ae294da,0xd4a208841a856a11,0xcca328229986ab86,0x6d6a08665041728c,0xa566607a0fc1ca96,0xf837e1a2aa8ca56a,0xac2b5c2b55726c29,0x5a82752b3530f046,0xc3d4b7c0ff14dad4,0xa52df5614b7d4ae4,0x84908421ca41b464,0x1940fd0657682215,0xca08821104402141,0xb845294a421080ea,0x248922488c3d5833,0x3142b9d234491084,0x220c0f41d83942b9,0x22b94108441104c2,0x80950a42b903bc2,0x208a5208842b9174]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x18c05410632,0x80a4290000000318,0x4250575318bbd4c3,0x55452c7530344425,0x8c2200420080610,0xc220552308b3c9c,0x2514c12c70b20000,0x784600006,0x18420a62609678b,0x82a0963a9816e000,0x18c636ba3165b010,0xcc630150418ca029,0x5ea0c80000001bc6,0x3084a596a63175a9,0xb5aa8a62981ca842,0x106408caec48910d,0xa122483184421108,0x1088220888662436,0x8825114411081f8a,0x5194651946728c23,0x282891cb6cca32b5,0x308441295aa94256,0x4a566452b912959,0x894a09e452df5294,0xa22b350960a88acd,0x44c0c90844148829,0x882510842484281,0x865051210822104,0x4110882110ae4844,0x2b9208822109811b]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x8210946211060be4,0x4108411044318821,0x218862175a38a596,0x862281aa21084641,0x4adc42108885beb,0x242e904adc4256e4,0x110441104adc8656,0xec62b962b959eae7,0x8be56bab9a0a5084,0x210844305b208425,0x6e21104410844110,0x4a5294c5feae577a,0xb95b2ae68b1569ab,0x9608a18c04194052,0xbd4190000004110c,0xa586a62b55aaa6d6,0xa62a8a6064000050,0x59100000000,0x78c23096589825,0xaa20362a018a6066,0x3c230,0x2ca8c,0x18426098261620,0x322a0965a981d400,0x16546001,0x5f8000008c00000a,0xafd4b9d4256e,0xa633bc2efc017c53,0xb2d62b049c00631,0x81b0da2c758ec04a]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x383aa0c1c,0xd0641838a0c1bd46,0x419060d687203399,0xce418c63195dabb0,0xdab2d8c62d509ec3,0xe946304e406506b1,0x84110442104a22,0x881a50c430b430f4,0x51cb2d0c43032042,0x1084222033904211,0x84456e21088222bf,0x118c4948c66315c8,0x65572c572bc57cb3,0x9572c11e13882208,0x441115b90445fa41,0x104862181a187a28,0xad563a188606498c,0x641906509060c645,0x2df420c270842208,0xc6306152cb5315aa,0xd5501f5503b48210,0x9462108441831904,0x456e421044110c62,0x218862185a00ea96,0x5a188a0758842108,0x4430612084256e21,0x1044108441104a51,0x2525298c572bbd5c,0xb0f573458ab2d5cb,0x4744aec42576232,0x825762566210888,0x5be17c2e904212b7,0x308822088257660b,0x6aed6fad75bec572,0xb3d6ff18c5674166]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x18c041,0x9065010642900019,0xc0018c4110caecca,0x596aa2b55aaa61ea,0xa2a8aa07818c6419,0xa320c1fcca0fa84,0x19ce418c6318caed,0x4b2d4c56ab55408d,0x540e310842109461,0x1048307f10840108,0x8adc8c2308c2c808,0x49452cb230348065,0x7d0088411044128,0x8a207b1090c42eb4,0x2d9451cb4d0c4303,0x2042328378842109,0x5b88420f243197d9,0x257e2111846164,0x61187928e5964607,0x98842110441084a1,0x844611846118792,0x8b1d6591813c2108,0x4a30892109021084,0x456e4a12845de461,0xe4a2965928170612,0xe71184adc4a3194b,0xf4ca32948720c631,0x88231941dd4c62ef,0x530f5514b1d4c101]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x4210800,0x403c8408c8411,0x48420cb2ccc3315a,0xad53455350cc0d14,0x21044110e0110224,0x4656e4401000010a,0xfc4056e0021019c4,0x856e83339330c21d,0x5ab0cbc448800000,0x202042111022442,0x1000222b72308c20,0x852308bc4cce48c0,0xd24210832843995d,0xa0429b485b664210,0x64195da24b95919b,0x5872a89215cae533,0x8caed0ae57286536,0x97cb9542b9321d87,0x2c572b972c5338da,0x32e5368cb94789c0,0x1084400040000402,0x88bf48810620384,0xe4310c0d00ad0205,0x5aac70de009c0100,0x20000212fd20142,0x1108c2303230d250,0x8c56ab1c8c0c8000,0x1842120421088,0xadc942508bbc8c3c,0x9452cb2502b84210,0x8028088611242009,0x2000422509422ef,0x230f2514b2c940c6]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x195f98c630,0xc04184872106318,0xc63196498ca12aa6,0x3177a81daa8a58ea,0x6078a02ca1c24d06,0x1228320cb250e57e,0xa320c832c9566e40,0x89339c85be631964,0x98cb243185d308f5,0x96c6316a8510734a,0x3182f4a528ca3184,0x2209421104252835,0x914b7d46308d72cb,0x56ab55c0ddd47303,0x8cc0108440004000,0x4000881a4489094,0x65290c42d5403545,0x1cb2c33000000020,0x1842418468842008,0x4456e46118461640,0x664a296591819a25,0x66212b31084a3084,0xadc422088acc4211,0x4411141f482308b,0x592b6d61ab959eb6,0xf8b6e8c62b7609d0,0x7842002,0x2000000080,0x841ed469324b3,0xe5c9515bac36303e,0x4000000201906116,0x2108021088c2308b,0xac9c2514b2c8c0b2]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x100,0xf0100f0008419084,0x20c6220c024c27cc,0xc62d5330d350cc0c,0x231948520cb244a5,0x66040802018c1c44,0x42142754c62cf57,0x154531429c38900f,0x100f0100f210642,0x1084190441986596,0x66317599b59a8660,0x65a94a328ce00040,0x3180630a51295998,0x1000a506f12959,0xa9cb2d5ab0b731c1,0x5d4107500518140,0x14200294e5966509,0xf5384e994b2dc232,0x84791cb6cc652f93,0x8441295aa84d884,0x41294a1322528369,0x14b7d4a5294c5280,0x7a9425d4a60e6800,0x785610010,0x10000000400,0x52128d264977c9,0x86ca8add8dab9608,0x218c6320c87194ac,0xd0673906318c6318,0x3f98c17cca596a62,0xb55aaa07eaa07401,0x84200000008408c,0xa320c841964a0844,0x210b7ccb2ccc3315,0xab0b303d350cc0fb]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x20021,0x802207912242200,0x200002000c23218,0x8a21bea026a96586,0x6004830a51000000,0x21079018421080,0x20088acc06311846,0x11859025928a5964,0x6080200a11084201,0x211048208441110,0x22219090da220827,0x11c82209240ac824,0x904908018c201840,0x1014a5fa20294202,0xa063398c59eee3a8,0xe58ee63857866000,0x5094e12a456aae5,0x4a0280010882411c,0x2b40010882411c2a,0xc0e139c1dc8e5b6e,0x4384e596e7057238,0x2ab9cb2c8073962b,0x9c055ce642e72c51,0xc731906428083093,0x12959a10e0384800,0x40018c1d4465766,0x50a35315ab1411d5,0x40fc319064280830,0x9112959a10000800,0x308c03183988caec,0xca142a62b55aaa15,0x2aa07e98c6521400,0x182ca90800000000,0xde3190852cb5318b,0x554115545314c0db]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x46008401004010,0x8dbc8ea48c5c82e,0x44b2dcc12d30ab31,0x8c8320c8328c8320,0xc8520619946518c6,0x32e762d35a6b4d81,0xae762eb9c5bae759,0x6216000000000024,0xc30000afc060000,0x2bf100c631969c,0x47c317c2d3c0b358,0x2ce57cb043c42108,0x5810c11088a5ce45,0xa6257e2160581604,0x22089812c1160581,0x8822604b05cb15c,0xb15ce12c1c36372c,0x572c516a17e2f70f,0xbf02ec5cae716e2d,0x55be302cf1858b85,0x738c615ce15ce162,0xac5c2f75eeb15628,0x8e8800586dbd81b1,0xd5aee9d8b2c18400,0x50148178824,0x20c602965a965ac3,0x612a63aa5aea74ea,0x6067800000000008,0xcb240057e0000020,0x80002bf529,0x4a82adbf0c0f0c77,0x2c560ba758ac123]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x800000000022000,0x80000202bf12061a,0xbb62bb586aed89ab,0x7586aeda5b396362,0x2c00000a10100000,0x10cd1371130913,0x1312d702cb5502ac,0x80000008c,0x20000096b89b88,0x984898988658165a,0xa8192210842c0865,0x884452e72484afc4,0x2c0b02c084411242,0x80b02c0844112428,0xa181608ae5cb144,0xb070e70a1072c572,0xdb17500006000000,0x2bf00003240000c7,0x118cbec4f044c244,0xb4c4c5c42fc0b2dc,0xc0f0000000004000,0x14012d312d312d31,0x31710bd02cb58ec0,0xac00000518004000,0x10c513711303131,0x710c102cb5502980,0x5180000900,0x4b2c4b2c4c0c4,0xc7442ec0b2d4c0ba]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x2108421,0xd112bb12b772882,0x10b021095d8a4456,0xa410842576293844,0x1115cab922b972e5,0x2088b6c4aedce58a,0x2b80000000000215,0x8000000019221001,0x400004030a51,0x264b5e4c264c4d65,0xb1b566c111000000,0x20000000000c9508,0x6398c2,0x9b225962612263a2,0x5ae0596a607e8000,0x95fa34000,0xcf32000f000,0x200002008cadddba,0xcb636add84ab7626,0xadd6bae7609a0002,0x108421127f91d491,0x8e916b8965b98259,0x61240000c0000000,0x142109b789,0xd4898e896b816581,0x65b9818880000000,0x1084188a42106596,0x661965b984998e99,0x6b996585d0000000,0x6100001100002bf,0x4ce44ce44c744,0xb0c4d2c0ce4cc0cf]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x280,0x15f9800000000,0x184b0c4dc44b3c5c,0x10d11314b1c3240d,0x440e03840582a737,0x10390ad58a02bf50,0x84822b550848239c,0xe739ce739ce72c57,0x969b9ce739c355c,0x858a2b2010040100,0x426e2212bb102007,0x842100421004270,0x8042110226002205,0x300ace70810a0210,0x84214202566452e3,0x12bd8084acc42140,0x50208921415b8d91,0x850140822485056,0xe35c5012b72386a9,0x24257e45aee58628,0x41cb15c2bc6f4841,0x1242249042234224,0x9042104420882110,0x4211048722815042,0x2103608b7e517c92,0x22df93232494b14c,0xfbd0b7f485f64911,0x6d908441869a16f9,0x15dadf72682109a4,0x110b7c984110442d,0xf22b34115420d151,0x159a16fa16f8eb90,0x842288ae4ca7dea7,0x3dd3115bb8823286,0x9a908750c61095aa,0x821290452942529,0x4a5f2a40920a4210,0x852148422115b904,0x2148422689220852,0x14a4c8c424108212,0xbb139124a44d0a12,0x5eead4841410214b]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0xe1,0xc6e53962a870b94e,0xa2973b94ad54be55,0xa8df561cad5cb155,0xaab956aa761d8739,0xcb95cae5ce72c572,0xc572c572c572c572,0xc572b757ee58ae58,0xa398000000028020,0x842108422188012,0xbf1180022d722d72,0x305231322d752cb1,0x303dc42108425188,0x257a212b71088e20,0x8425088252973904,0xafd4257eb5dc5ab9,0x60aae589ab95aeb1,0x565e1828a002c358,0x6c0d83b91586b1d8,0xb820098c636ba2c,0x363010cc6318c241,0x946120c375020080,0x6118c36d4b2d4c62,0xeb536b5514c53037,0x2020ca120,0xc37448318ca6298c,0x5d6a6d6aa2965a98,0x17a210842110c36c,0x821095b884411042,0x110441294412b752,0x98bfd5caeb572dad,0x5cd162c15572c129]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x3c,0x78000190057a00,0x120458016000,0x40000401182dab35,0x86acd9859eacf8ac,0xe8c608e180211000,0x200844119486,0x2177a388a3965a18,0x8605600000000000,0x84af400800000084,0x21000cc4427,0xa53564c164c4e43,0x9d63b1bc30444000,0x2800000000000cc4,0xa01051144c0c4c7,0x44e444b1c0b1d5ab,0x3400020872b5160,0x6c5c71ac70563017,0x380c057e0518ca5c,0xe630946320cbed06,0x718c6318ca5a6a6e,0x2b1d81a98ba870a9,0x63a9824600188420,0x882208c60b642218,0x85de85b28a3969a1,0x8460570000500420,0xafc0003310004,0x13c11303131710d,0xf02d302c756ac0db]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x6b4b7c,0x798f15923bd64e96,0x4e96fe964e964eb4,0xc8db1ae51d6b974b,0x255caf95bee4d64a,0xdf592b244d40c149,0xb476b9cad55a816,0x915ae880b2b5001,0x5aab50108ad55a8e,0xb72b522b5469c492,0x10ad5cad5cad55ab,0x85608b7c845be4d2,0x8c82216f915d916d,0x908b7c9a41874a08,0x85be457645724d20,0x882216f93085ca45,0xbe859245bea22b34,0x2df2610b7d0b7c6a,0x84413482688a311,0x8d1092420ca1d28,0x4208841104321065,0xca8321044215ca10,0x85728408b8002210,0x4201042208401088,0x2208441ca4110485,0x8642484283044110,0x9221241e4232b731,0x8ca308464095fa14,0x6718c6318c63194b,0x2d4dc563b0553075,0xd352c753040c4a7,0x3710010ad58a5014,0x2101042084202084,0x109c0721c4739c47,0x2b973990b9c2039c,0xc848ec0938004110,0x8431845890c42ef4,0x711472cb4308c08f]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x7800f001,0x190057a0000001,0x216f905206002bf0,0xc00780202b35ae,0xace9859eacf8acd9,0x4a0969000028c802,0xc41504410824104,0x319144510bad1c5,0x2d7431140cb10842,0x32096108421110b7,0xd649032484212b72,0x8822088b6c4657e,0x2a515cd15cacf573,0xc5f2b5d5cb04f884,0xd00962134456b0b5,0x42234224804b108,0x41fa411304202c42,0x2b9202c022004211,0x3cc481da82110ae,0x44456622088417a2,0x2b92588ae484047f,0xa08857245764b2b9,0x59e45b642215a8fb,0x4110b7c985723e48,0xae48ae6c3dd0b948,0xae50b94964110442,0xb95ca3c48acd5a93,0x85724c215ca16f9,0xa09a4134421216,0x9888468849010ad4,0x7e8fb4210442003d,0x4c00110ae4c0420c,0x3bc882210ae50857,0x284205245290a526,0x4629095d8a44d0a4,0x4d0a4290a4210858,0xc0f92108210a4211,0x441084411044710,0x481584d2d6b587ba,0xc11ebeb2c9d5acb0,0x6deb2c96c729d60a,0xc1f5964d960ac172,0x785bee4d64ac9116]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x1084410c411087,0x9082208c42115da1,0x6ba2885aa8e2a88a,0x1181842108421095,0xda88410842108422,0x1e431042110c4a12,0x8459e4e116baa826,0x750842108443d46,0x2084256e2111c410,0x84a1104452b722db,0x1294b9e8cf55cb05,0x572c055cad758b4c,0x304e44221acf582f,0x85b91a30140c612,0xa4832942520c8108,0x42308ca722aa0ed5,0x9eae2884aa8a6063,0xb885b94e5109729d,0xa52e77295aa97cab,0x55395abb4ad64ad5,0x4e739ced3a4e73b0,0xb95ce58ab15ce763,0xe72c572c57685c4,0xc63110a3110620e8,0x208821014b5d5456,0xab555c5514c5502e,0x421084641102418,0x839044001144510b,0xad1c52d74508c0b2]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x20,0x87a1c46d06232832,0xc94190e56ea320c8,0x7208a99cb9dc832c,0x9318c6310559240c,0x8bad7a507dad51d3,0xca528c15f1084210,0x95d9084108521088,0x2208422088222882,0x40ada67ba59fae2d,0xb5af4a4981fe6110,0x8422042208422088,0xa2290815908158cd,0x7ccbacdc72d7350d,0x443037c421084257,0x642105010a421104,0x4108441104451048,0x15b4cf74b3f5c5b6,0xb5e949304105210a,0x42410821484256e2,0x2108a90481104412,0xb72090257fa697a5,0xe3ae2b91eebc578a,0xbb60918842109081,0x108822a42104456e,0x422b742f142f1471,0x3d4cd2d0bc48c0d,0xf111c2208441084a,0x408504110cf50b3d,0x1c411356ae451423,0x2f8922108422b94,0x211a249042134424,0xa482235a41084411,0x1a592e54924110ad,0x51af20865ca45766,0x22bb46b44451a166]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0xc64194a4,0x1964904621e82088,0x2318861794b5d542,0x2b555c551545303,0x710257624095d88c,0x24210632088312d3,0x3913507facf370d4,0x3303104acc425662,0x518821095b904410,0x84aec865924ac949,0x5e208825095eadb,0x5aeae567adba2dbe,0x528add828a45bf62,0x4e4b116fd89292ca,0x5ae672285f64b116,0xd90844188ba08457,0x6b7dc9909a411044,0x2df2616f92341104,0x42df22b35be48544,0x566aa288fa16fa16,0xf8ef08421084aec8,0x4910421484220882,0x108822094a20902b,0x699ee967eb8b6d6b,0xae5a498214621088,0x2088222840421123,0x35f32eb371cb5cd4,0x431140ad12108408,0x4211846519083190,0x4521085be65ae6a1,0xa8ad5759b86a1981,0xb6232b7318ca1184,0x84390a318c6318c6,0x32c9511d5507eb05,0x530150d35514c0ed]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x100c410,0x9062722108446118,0x45d64e128a586460,0x590888312b208421,0x846408502104411,0x8c421159a288a217,0x5a38a5ae8a1181d4,0x2108421111a5924a,0x4821084232082f08,0x4aec8220882208c2,0x5b74a516dacf5b7c,0x5ceb5d5bb049c96b,0x10842115ca108212,0x5621344220882125,0x6211044111a24904,0x3504468923115da3,0x445768d23426a421,0x3562108b7d084109,0x2b109a211044111a,0x248844110424b487,0x2088d124622bb468,0x8aed1a4684bc9621,0x84b588b7d0a23a8,0x21159d8845be4b12,0xc822088d124b6c9b,0x92c4b20882234492,0xdb26a85aee72285f,0x64b12567115bb962,0xb899a16da3437a25,0x7623208212b31084,0x4411b20842911c41,0x5882208c2f2df24e,0xb7e8ae498adfe528,0xacd8230257623208,0x212b310844411920,0x84291044110c4118,0x5e5be4956fd15cac,0xf5be4be94566c119]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x8c6320c6408c8321,0x6729c8318c6318c,0xb24c631964a96baa,0x8ad56aab8aa07800,0x78420020,0x20000000800,0x84bf44a9324b3e,0x5c9515bac36303e4,0x8600842200020000,0x20084410884ec4a1,0x290c43034711472c,0xb4310c0da0000000,0x2000784200200000,0x200000008000084,0x4f44a9324b3e5c95,0x15bac36303f84210,0x846221042088422b,0x74511442eb4714b5,0xd142502a0c6120c6,0x4284831908109c81,0x8c6318c622bb52d,0x75515aad55715455,0x1540ea010c420882,0x208845117e908427,0x6862181a16ca28e5,0xa686118186631848,0x5184831394080200,0xc6305b52c35315a,0xad5571545314c0cd]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x42108,0x4228aa3104210844,0x7104afc4256ea52e,0x72088a56e41114d5,0xdacab95eaae580ab,0x9626b140be1828a2,0x171a8b97e30760ec,0x3580a0612a48328c,0xa12906108a188c62,0x94c1d5ce2f55714,0xc1d4c354c0cd037f,0x28600000073842e4,0x6f56ab1d5ab0356b,0xc56ac1d5ab0756ac,0x343584acc4256625,0x762128c45662f095,0xb884acc4aec42218,0xa091598bc2c095d8,0x8441115989608959,0x8959915c89599144,0xfc8acc4af48acc4b,0x46d04220a441484,0x41288490850210ca,0x2824210442088221,0x1042215c90842088,0x2210981062108ae4,0x8cc4844289fa0886,0x42456e4572457242,0x20882215c9304572,0x457285ca457285ca,0x4572e7215c930e72,0x15c9308572857232,0x6430844100400104,0x4128842410c43034,0x711472c34308c0b1]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x716741906,0x2ca83163418b0a8c,0x8320af9906719c67,0x15b318c662ec5d6c,0xb335b2bd4ab94f04,0x6c3c9fb050884211,0x4641088315f21042,0x221b9a17fa17aa0a,0x6a98ea01091818a4,0x7208421104433141,0x10422b7333f33973,0x14956ac5ccb64cc3,0xd0c0d11084210885,0x74ad904213844108,0x441104e739cdcd9f,0xab962b95deae4a3b,0x1762eae587888a10,0x85ca82b265157320,0xcb650b6cc842e542,0xe5320c832e542b93,0x215cb962b962997c,0xa172b9ce58ae58a6,0x41972ae572a63197,0x299728d01552a6b1,0x4a894f5f2534a5af,0xb9d2beca4ae55f2b,0x957cae55f2b94a3a,0xc558ab1562af95ca,0xbe5c9b935f2be57c,0xaf916b2108421882,0x2145208462088aec,0x844313433342f547,0x1406d0c048c0d410,0x8421084aed442084,0x2108421145218820,0x8c22357235722f5,0x2708c4d40644c0fc]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x21,0x8c4111041108443,0x5742e342f54714c4,0xd0c3c940a5210449,0x1106220882088810,0x8486e687c685ea82,0xdea626861e4a0649,0x848320c650906418,0x42339c4120c63298,0x9a999ab55eaa2daa,0xe2987aa81c484217,0x2a0b79945b4c8369,0xb6cc842e542e532,0xc8369123215c997,0xcb962995daf942e5,0x42b95ca65f285cae,0x7396db9629906576,0xaecc6368da1bd210,0xca2c24110842d683,0x197da0442d281115,0xba19fa17aa16ca0a,0xab98ba1879181f64,0x2208822084228486,0xe686a2872e82a6c5,0xd8ba187918158422,0x8c821088208886e6,0x85fe85ea82b2a62e,0x861e4a053188b9c8,0xa3194b9cc6433122,0x8ca3390574c6318c,0x6531753735b2bd54,0x5454c5d4c3d4c10f]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x2108,0x4212bb2108210842,0x2088280844233120,0x88a2484416971e97,0xaeb8b6d8982f61b2,0x608b184421042208,0x8422198908866245,0x1144110466a265ea,0x6e398e98c09816a1,0x81e421084212bb21,0x821084220882808,0x4423312088a20882,0xd2e3d2f5d716db13,0x2fec364c11110842,0x1095b90841084211,0x441404241198904,0x471044169ace9cbe,0xb8ae58982b61b260,0x88888e1084410884,0x6624128824219fa1,0xcba3882faad58ea1,0x869181940017b000,0x100000e6fe000005,0xcc00000002ba2286,0x260e26ae260b82e0,0x98382961a20802f2,0x2bf00005dcba81,0x5f800afc00009c5c,0x400100001004e2b6,0xc1d89e39866398e0,0x2761a24800081000,0x406fee2e65c4420,0x42235722e32309,0xc27183b1d20250d5]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0x4095d884,0x84115d8908320c82,0xea8330733073738b,0xd4dc330d3303284a,0xec42119025662108,0x883064108441104a,0xfc862c6412bb2196,0xfb6d5beebd5cc315,0xbeebc21b0d56662c,0x5204acc42128c456,0x62108822095f884a,0xec86592624c3905e,0x228b0904412db626,0xae57aadbe2dbe041,0x61aadd82a2210842,0x12bb212441084211,0x44140422116d904,0xa51044169ace97ae,0xb8b6d89ae561b260,0x8b09084204212082,0x328c8418c8539084,0x198e99ab9b8ad57a,0x9b8607a6606e08ca,0xdcc651846121c851,0x73318c6318c63297,0x1a9abb015eaa602a,0x60ea076a607a20a2,0xa1c6150641964a0c,0x60d0e56ea320c833,0x8ce5ce6717132c93,0x15f318c6592c1d8e,0xb83707c5ebce03f0,0x7250582cc2108421,0x2bb2108210842208,0x828084423312088a,0x20882d2e3d2f5d71,0x6db13062c364c111]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0x1,0x8079089c204014e,0x6a60420d38c80b21,0x82208841906420c,0xb948864282208823,0x80b1488421084321,0x4215c8ae08429404,0x21084acc84142021,0x4842108822485010,0x8422085090844232,0x1248502389214092,0x1584a44210842910,0x841084211085ac82,0x1088220a04310441,0x69aceb9a5eab7d89,0x84d61b2608588883,0x1892084211085ac4,0x620882110442d263,0x108867e832685ea8,0xe298ea0259182042,0x108421111a59261c,0x8210842322641042,0x1104412bd2188220,0x96db5931ec356daf,0x55b7c5cec4d5bb04,0xfc42108425764210,0x4210844110501088,0x466241488a20a444,0x6a1aea18e9d7adb6,0xda12586c86b89388,0x464115d884acc421,0x110614821095b91c,0x412bf218b3904412,0xdf626b7f8ae78b7f,0x811d86ab3609818c,0x83194832c9208c51,0x4822ee63165208ca,0xec8253135333e2f5,0x571411546354c0ff]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0x23190632,0x464190e428ce318,0xc65926318c6318cb,0x254b2d4d4d5abd55,0xe950510fd4214e6,0xa600208402100410,0x82420c801bc821b4,0x244808410844108e,0x4201610088911121,0x140000000000f084,0x40000004000000,0x100001097e89525c,0x7259f2e4a8add61b,0x181fe0000000001e,0x1080080000008000,0x2c0100001097e89,0x525c7259f2e4a8ad,0xd61b182086008422,0x200802008445f,0xa21117e894252188,0x5d68e228e5968621,0x81c00000000001e1,0x800800000080000,0x20000212fd12a4,0xb8e4b3e5c9515bac,0x36303fcc6418c851,0x906321c8338c6318,0xc63194b4d4d4d5ab,0xd55195504f0ce421,0xb950fbcca32a641,0x9067ba85b685ca85,0xca64190641972a15,0xc997ca172997ca17,0x2997ca172b9ce719,0x72a15c995dabb32e,0x532e532e532e51c0]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x110061004000802,0x342201179897a897,0x789848985a1825d6,0x176422db00088000,0x8e719f20108621ba,0xa17aa177b981a177,0x9181808418ce99b3,0x20c8321ce320c873,0x8c8338c631979b75,0x5f2bbd81b035f2bb,0xd72b172aef111000,0x332400100,0x101104bcc4bcc,0xbd40b540b540b54,0x8c0d400000000100,0x82000000000664,0x108800004bcc4b,0xcc0bd40b3c0c140c,0x2c4c0fc00000000c,0xc800410000000045,0xb600015f800afc42,0x15f900212f36f6,0xb057aac160ab0582,0xac15df860a280008,0x380032,0xe00008012f312f30,0x2f502cf030302ef6,0x303648f24cb91ce4,0x110442179c7156ab,0x3d5ab0356ac0d5ab,0x356ab1d5ab030e2]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0x11,0x4792846888238d7,0x9ad42108420cbccc,0xbcccbad82b09330b,0x4311c0db00000208,0x2000109798979,0x817a817581848177,0x9281560000100000,0x44000004084b,0xcc4bcc0bd40bbc0c,0x240bbc940c900000,0x700000,0x38420004e130912e,0xb02f502d502d502d,0x556b40e800000410,0x10212f312f30,0x2f502ef030302ef2,0x502980057e000000,0x57e0020d58000038,0x33a00000e00979,0x8979817a81778181,0x8177b18212035200,0x69c0e34a00000,0xd189c67c0000,0x1c66c02709cbcd79,0xaeb5e6f557aad55a,0xab556ab182780000,0x2080000d18000,0x4084bcc4bcc0bd40,0xbbc0c0c0c2c8c0c5]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0x104000000009c0,0x700021309130b12e,0xb02f502eb030b56a,0xc0e80015f8000000,0x1000035e000000,0x380212f312f302f,0x50305030502ef630,0x3b80664003760000,0xaf40e3720000007,0x395b800057a071ad,0x15e80d189c2566,0xe5e6bcd85af37aab,0xd56aad55aab558c1,0x7200000002000085,0x20001000004d0000,0xd088400120010,0xa51a6cbd6cb3ecc2,0x611c239304680000,0x180000000208,0x425e605ea05d6061,0x2061606168605f89,0x5b884adc4211b736,0xa456e212b7108441,0x2b71088222db111c,0x67c8220a1ec63572,0xc57303d5cb8d71ae,0x370c157211cf2488,0xd1088d108435e421,0x8675065d044110b,0xcd0bcd0b3d0c1577,0xaef2309c104210d9,0x9b142db2216d9084,0x438d6a08b6d045b6,0x8719b41104411045,0xe6c2572acf5cab3d,0x6aad5572c573c148]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x80e,0x806fc40586ce0e,0xd58ec063134137e2,0x11802738822118b8,0xd5ab0356a3ad5aac,0x756ab1d5aac756bc,0xe00000000200008,0x52000000009a0000,0x1ab10800202024,0x4979da06da08da84,0xc2784f21b2236000,0x48000000000376,0x212b70000022db00,0x6a44210a4bce4b,0x3ecb3ecb3d6aad5c,0x3044c000000002bd,0x664db8006cc0,0x34e000202109798,0x979817a816a816a8,0x16ab1820a0040000,0x9000000000da9b,0x1009798984896781,0x7a8167816ab181a0,0x800000000000000,0x372212b70000022d,0xb00006944213a4bc,0xe5046d036d045ebb,0xd7c1bd1190000000,0x2000404200000000,0x9a0000002bf10800,0x20042937bb2f5b2c,0xfb309582bbe4c110]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0x3,0x80e3bae401c76d4e,0x339c755ce01d3038,0xe738e798ce338ec,0xad356ac56ab655a9,0xc956ac11b010c420,0x88411044510eb908,0x862175a16ca28e5a,0x68611816621084ad,0xc42110441084e71d,0x5111845fe45de45b,0x2438ee5a64606500,0x74c0041000,0xafc0857ebec0,0x410004004856ec8,0xf7875ab04e2ac15a,0x6b058ae58254e010,0x880215f980443850,0x804100cdd4ce5cc,0x70d5ab0333033303,0x43036c842110744e,0x7a08821088220845,0x6eafdce411ce4390,0x862ff5cabbd729c1,0x58eb4d72b15cad91,0x2641cd42ef420c72,0xce4990641a8838e8,0x5ca85cab04e298e1,0xa1609960a172997c,0xa1609906419065ca,0xbe4e0a15cab556aa,0xd55a9972a162995d,0xabb32e532e532e53,0x2e520410181af372,0xec1581b03606c05c]) = true := by decide +kernel
theorem c304 : R 304 8 (p64 [0x4210842,0x56e4210421084411,0x3421090470a4111c,0x41105a6f7a72fa60,0xaae582b036072608,0xb808e108080108e1,0x48200808221baa1c,0xba167a181ab56068,0x6064606808521084,0xe682224842108f38,0x842000423a2437e4,0x110f7918459e41e6,0x458ec60b8204256e,0x2108f69eb22b7109,0x5b8842238f2904ad,0xc4220856811c73c8,0x2208f4ac3572c572,0xb3d5c8f16331c145,0x20a421104d048271,0xe73ca42084021088,0x621885d681deb1d6,0x1a184e06c80076c0,0x20000afc0001e300,0xafc0001e111100,0x12eb02eb02f501cd,0x309030b23041480,0x110001082510884,0x2ef42f3439742ef6,0x6b4d0c2302c0802,0x38820380e01d1718,0xefb16c9cb58ec082]) = true := by decide +kernel
theorem c312 : R 312 8 (p64 [0x2,0x2c205880b00043f,0xab0c80b081011244,0x3f24110f98898210,0x5211044212422608,0x83d22208983b2411,0x44130fd908acc84,0xc0c488400380a3ce,0xe31971b1808fd58e,0xc0731380e5390e12,0xb7539c257ee700f8,0x81c053973a9ce3ca,0x6538ce32964b8fca,0xc356ac56bc56a3ed,0x5ab04f8100000000,0x1e1080080000800,0x4000016008000084,0x75d4a9324b3e5c95,0x15bac3630420c010,0x8820004010842209,0x4862175a388a3965,0xa1886053815f800a,0xfc0057e0000fb9f5,0x2bd57a057e00004,0x57e002bf0004000,0x40138ea9f358786,0x61c6e3981f2c60aa,0x200000002400080,0xf8904adc00,0x905b6001d3208,0x4257f25872649d6d,0x87bb198609000000,0x4100003e20000,0x8000421304c13ad,0xf502c30308c0c7]) = true := by decide +kernel
theorem c320 : R 320 8 (p64 [0x2004010042,0x4afc8e0108832f,0x3333f335f56adbcc,0xc3310c0bf0000000,0x200008400000001e,0x3108000009a00004,0x85259f259f65eb,0x6612df5bec982160,0x804000000001,0xe30004200100000f,0x800420975898581,0x7a81758184818591,0x82100000000001e5,0x7a7fc420000040e0,0x1040000045be200,0x422015bacf616e3,0xd5faf557eb3d5fb0,0x956ec145102c4000,0x8b8c820404021052,0x11004b0056110849,0x892000883de2208,0x92010ef904412161,0x9016102020104ad5,0x29092212430e050,0x8fb80023da774420,0x1fd67080b180f020,0x84001f501eb406b,0xd9c1fec06904000,0x480000800100,0x15ea013fe257aad,0xc000008b6c4001db,0x108829309b2cfb2f,0x5b2cf616e3f0c148]) = true := by decide +kernel
theorem c328 : R 328 8 (p64 [0x88010056100,0x4100401375133f1,0x35f13c11310c12ff,0xaf01004202c4010,0x8420008621faa1b9,0xa1afb9b7a1846054,0x90040108057e4208,0x86ea867e8621afa,0xb56de8611814c401,0x4012c42088057e,0x4200804375433f43,0x5f4315ab6f4308c0,0xc900000000800000,0xb00020000824001,0x84020bcd67d1ffc,0xcf58ceecc92c30ec,0x10480000000200,0x200004108,0x412ff6eb867f86b,0xf86318add6987690,0x420080200840110,0xbcd0dcd0d7d0c56a,0xdbd0c23029400b00,0x2200000000,0x220000b02c220002,0x56e4123cdd7ccffc,0xd7d60b6ff318c10a]) = true := by decide +kernel
theorem c336 : R 336 8 (p64 [0x18c61214,0x320c22d00100020,0xc231906a965a98,0xad56aab8aa298660,0x6e084210844320d2,0x84256e211044108,0x441104a5115b895b,0xa94c986ae577ab95,0xb2ae68b1569ab960,0x9a015e800af40000,0x15ec1460015f8002,0x56e0100001004010,0x4a416addbbe167a,0xb7e2b7a2b7631825,0xc232905908411082,0x208825017389485f,0xe85e685b28a3969a,0x1886067001000000,0x4200000000420,0x70a210002b08,0x42b37bb359b33db4,0xd5633b9304140000,0xe14000084,0x80dd40cfc0cf4,0xc04450308c0be00,0x580820000000,0x1611000110001209,0x2091e67fe8f7e5e2,0xafe23f98c6078800,0x20000b000070a00,0x480375033f035f,0x3c102ff0310c0bf]) = true := by decide +kernel
theorem c344 : R 344 8 (p64 [0x21800418458,0xc2601805d6,0xe02806196585b80,0xacaec00,0x8000000808000,0x21110886b2e3b72c,0xcb2f16315dac30fb,0x305b5c,0xe002110000010000,0x405294a62ff63,0x358ab6562d162b1,0x73ad311401080100,0x421108b8c8bbc8b8,0xc94231cb2c8c0901,0x1084308441104411,0x445fe45de46e64a,0x118e5a646054a94a,0x50886301c4100820,0x288a520f501cd555,0xaaf37333751cc531,0x4c0d7008020100a2,0x88221080110885c,0x685e685c68a3965a,0x184605e808020080,0x3290780842088221,0x8250173888442f3,0x4357451cb4d0c0d7]) = true := by decide +kernel
theorem c352 : R 352 8 (p64 [0x421084110822,0x104a2088acc44211,0x59a1bba179a199a2,0x8e62184606900401,0x40109598082108,0x401004a1004222b7,0x29445c645e646ae,0x4a116bb982608000,0x4d4579b5167ad456,0x1b180aca50816328,0xa11842708425294,0xa5ce253a21b179bb,0x8ea39b8b98a606b0,0x1a881c07014e6e20,0x7115ae94057ea209,0x5aa882739c4739c2,0x439ce72c57084e73,0x9cc85c4909200000,0x2111400000010,0x1425c605e605c60a,0x1806296585c0959,0x884acc42128c4567,0x61095d88441115b8,0x8422088222909904,0xa12bd5b6ddd5cacf,0x5b7c5b7463159b05,0x240000000000ca42,0x60000000004002f3,0x3730500c52d30ae]) = true := by decide +kernel
theorem c360 : R 360 8 (p64 [0x5015f9140b,0x100a5015fa942338,0xce5294a5294a5cea,0x5397fb179b9b9ba8,0xe6e2e6298216e43a,0x6521b328ca432652,0xe756ee32175394e7,0x2153294a5294a529,0x482da9b5562f36a6,0xcce946318c139010,0x40100a208822100,0x22110bfd0bcd0bfd,0x1472cb4308c0b821,0x40100832170108,0x411082208c042222,0x110dcd0c42f152d3,0x430348047390a888,0x42088adc82208844,0x2ff4310b651456ab,0x4d0c230310421090,0x21084252b7110421,0x117f91845d646e64,0xa296991817221084,0x6108421094b9c445,0xfe460645b246128e,0x5a64605508421184,0x21084212b71094b9,0xc42208930c8c0c8b,0x6494231cb4c8c0d3]) = true := by decide +kernel
theorem c368 : R 368 8 (p64 [0x12b71095b8842,0x44a88c8adc4212b7,0x10882108822095b9,0x1c854822095fc8f5,0x86ae58ae78ae60cb,0x19860a2804010144,0x110842108042e342,0xf342e3451cdc5142,0x502a404010408100,0xa200841104220808,0x7c685e687c68a39b,0x8a284a063a942328,0xca500c2129ce1094,0xa5090a5294e6eead,0x575b999ba8ea3a8a,0xa070000010000b00,0x44200015e80004,0x3e2200405d605fe0,0x67e0a01e08184607,0x4008020080210442,0x10086a285e686a28,0x6bed4569a1846058,0x80201441108421,0x85fe85e685fe8a,0x39b8a284a05218c6,0x30173a94a328ca32,0x1c8318c63194b4d5,0xaaeb52d95514c0c3]) = true := by decide +kernel
theorem c376 : R 376 8 (p64 [0x256621094622b3b,0x84aec4256e47115,0xb8842208822290e9,0x4a12bd5b6d4d5cb,0xf55b7c5b7463159b,0x4fc4acc42128c45,0x6761095d88441115,0xb8842228822290d9,0x4a12bd5b6ddd5ca,0xcf5b6ccd6dd18c56,0x6c13a52946528462,0x912904a52192094,0xacd4a2284af5cddd,0x8bcdcccdd4731cc5,0x303c8c2566230959,0x88463297398c6519,0x484466329a9aa21b,0x167ab8aa29866071,0x8016000000008200,0x4200000b08,0x4000ac210ade6f7e,0x6b3e67ab05c5f992,0x608208c6318c0108,0x42118ca429c8318c,0x6318c631964a965a,0x98ad575ab8aa2986,0x607a095d884aec42,0x119045776108c222,0xbb1084412b722b71,0x10c85c823095fadf,0x7feb7f8ae58b7d78,0xb18aed8294010040,0x200c41108222b721,0x22110b8d0b8d0c,0x42f153394308c0cd]) = true := by decide +kernel
theorem c384 : R 384 8 (p64 [0x8421,0x8823088acc02100,0x403088aec060116b,0x91845aa46024a298,0x4606e080d4581f08,0x6a29586c60280000,0x328c03000a001405,0x294a0294e886b0d7,0x9b983b9c8b961b82,0xba981bc202296a2c,0xd8390b586b1d80b,0x863194241946120c,0xbed0200806118005,0x2c3537158ec0d4c1,0xd44254b1d4c0e900,0x44221001,0x1080000042,0x561085698f659,0xf66b36892c677260,0x8280000000044200,0x84000000000087c,0x8840300bac0c,0xfc1404d90308c0eb,0x113800410,0xaf400000420000,0x108001084afc4af,0xd8ced60acf582d65,0x60d160bb756ec134]) = true := by decide +kernel
theorem c392 : R 392 8 (p64 [0xc4021044110a43,0x311090846a66be65,0xde6296e16a6a2188,0xa05f908422108cd0,0x4410c442db220882,0x208b6d04318c645a,0xcbc578ae5462b94e,0x2af9166b9578ab96,0x9811c8220844110,0xb6d044108adc0033,0x5f31c3314956a37c,0xc8bcd44303540000,0x888b440200040008,0xa000901288443774,0x2f3431342d772cb4,0x2d72303a00200802,0x848ac0a0004200,0x802508021100a011,0x71917991ab92845a,0xee60981ea0000004,0x10245a245623322,0x28a221e60b211001,0x40100424560508,0x401004a1004222b7,0x29445e646ae4a11,0x6bb981b800400000,0x1080000000108,0x8000afc4200202,0x9084eb37bb359b33,0xdb38b582ced8c115]) = true := by decide +kernel
theorem c400 : R 400 8 (p64 [0x842114622104210,0x442115ba288a2177,0xa0aca860a284a059,0x98c6418c85190632,0x10673906318c632b,0xb524b5515aad5515,0x7550334043108220,0x8442288bf4842768,0x62181a16ca28e5a6,0x86118172421948f4,0x842108b6d0632fb4,0x889250222b70011,0x441cd4510555c2fd,0x142303cc84411044,0x1084510004247435,0xf42ef41531c62f51,0x42302c0c45ce4311,0x6d90ca5ce6519465,0x190e418c6318c002,0x922aa872d77a8a8a,0x870aa8a6083b921a,0xc9050647e8320c8,0xf54641908dcc8721,0x1999ce418c631bde,0x4768e694392b54ca,0x94fa528c13321084,0x519044191b908420,0x88422b74511442ef,0x414d50bb4508c0c8]) = true := by decide +kernel
theorem c408 : R 408 8 (p64 [0xc63290842136,0xa92eb8eda935a8b0,0xa91ea8378499809a,0x4060267028c65265,0x328c832fb419c64c,0x663193098c63192f,0xa9a99d95e6a62ea4,0x76a0da25404ba000,0x1299964abd0,0x1278000008096c0,0x404b2a529495,0xd69b555a6bcd69b1,0x74968e565acb4aac,0x15d4210851148325,0x3325171a3315f323,0x7307f08801949448,0x10082208841104a,0x510885fe85e686e6,0x8a3965a184606690,0x842288422127a10b,0xa126b8e9a119a033,0x8441084220c93504,0x41084411045b6456,0xeb6d4a4114a42908,0x5b6dcd9fae575ab9,0x518ac562eb9432ab,0x9609e01c41100020,0x8885b622216d8880,0x2110bfd0c0d0b650,0x8bd5aad34310c0df]) = true := by decide +kernel
theorem c416 : R 416 8 (p64 [0x1109b4000090f89,0x3b88f088b4892498,0x638421086526b200,0x84200885b622216d,0x89405ce22115b910,0xbfd0bad0b651472d,0x34308c103001c201,0x402088220884435,0x142ef437342471ca,0xb4d0c2302e880308,0x421044208445288,0x49217fa179a1b9a2,0x8e18a8a12817a000,0xca300c00104a4ea,0x104a5faa5294a5,0x80a5297eb97f9df,0x5e6e62ee48ae5a6e,0xeea609121064114,0x64d2643ae4e662ce,0x648660ea0fc84190,0x43267321b71a9327,0x1324130730794210,0x6410c994c864ee9a,0x73165323f326f084]) = true := by decide +kernel
theorem c424 : R 424 8 (p64 [0x421084256e42104,0x2148422088210882,0x2088e209084fba67,0xba60bae2b91ce204,0x1c98222e1084400,0x8020104890802500,0x862181a0bea089a,0xb558e86118190430,0x8042080410004110,0x4a0010b8d0bcd0d5,0xd1470cd450940bd1,0xc2010441088220,0x84a11084921f1a17,0x9a1b9a28e5ae8a12,0x818e000000018000,0x14200,0x4a501bb81848189,0x813d816b8165aa81,0xd842108830104120,0x881108010008a228,0x85de82dea1968a12,0x8178631906121464,0x1848419c2018c200,0xc631800527b5515,0xaad5516d55154550,0x3bc822221227921e,0x3216b30c9207906a]) = true := by decide +kernel
theorem c432 : R 432 8 (p64 [0xa50002019c60094a,0x29405294252b750,0xe5c6c5e6e6aeea,0x39b8b98a60733943,0x994a14ca3295e994,0xadcce32815394e57,0xee56ee5294af54a5,0x295ea928a94a57aa,0xf5a9ba362f36a6e0,0xe946318c16f00846,0x1000000042100422,0x2e32303236b23094,0x72c32302b8100020,0x5062b40000,0x80800000404080,0x93c4231acffecc,0x4ecb0ecd2d9cb1b5,0x76c1260108400086,0x22bb2110a0d0a050,0x9fdc7c5045502242,0x8888328100040208,0x24040010421180,0x42e343574310bc5,0x4ce50c2303704aec,0x4211904576212b71,0x844427f2095d884,0x412b712bf5764324,0xd208865bec4d6ff1,0x5cbad5bfc10e01d5,0xdb05704211046209,0x64fe42104456e22,0x1084435742e343ad,0x4714c7502148c0de]) = true := by decide +kernel
theorem c440 : R 440 8 (p64 [0x5,0x800000000010600,0x602cb02cb,0x309031d02d702cb,0x3303b00001940300,0xe5000a5014a5014,0x20294e5c6b8d79b9,0x71b88eb965b84aa9,0x81da042004529084,0x194a9943b94c98c2,0x988d984984901080,0x10c8420ca4cca15c,0x6ecca5cc464c2442,0x344645a63014a80c,0x5260018ca57e611,0x90257e8519c65226,0x318ca3cc6318c632,0xc953533f2bcd4c1d,0x445d423c56010000,0x28d0001418000,0x2bf10146800057e,0x10145815f812989,0x4a52e7746e8d61af,0x3596c756bad7596b,0x2d44b05b0c6318c6,0x4394a328c8739c63,0x18c6318c6592a746,0xad585a9c1aa8a606,0xb98c61214a519460,0x28c8320020004001,0x8460014b2d4c56ac,0x2d4d5d54530cc0ef]) = true := by decide +kernel
theorem c448 : R 448 8 (p64 [0x18c65290a,0x100cafd065928100,0x40100c64bea586a6,0xa67ed67ab8a23ea6,0x280787a001000000,0x10200040008000af,0xd51aa112bd56e000,0x2040004ba2139d,0x661366ef662765ae,0xb2d8dab760a40200,0x1468bcacc,0x80000000000081,0x12d884a55a75d,0x979d983d9e8be19e,0xeaccde8940200000,0x1458bcacc008,0x10100400000,0x9644252acd4ed3,0xb6cdb6cfe5f2cf55,0x6662c4b5ca308ca5,0x3e65080a82840541,0x4a1014a744273555,0x86bcdcc75cb5dce9,0xd4c52cb0fe7004a8,0x194b9cca3000a001,0x40129495c4273535,0x86bcdcc4dcb5dc27,0x5cc6d429c3e84ace,0xb0c5012b3829b14,0x5012b352d732c31,0x2b710842110ca245,0xe566d84425762110,0x445662582accde88,0x4411159895eab331,0x64525522b312bd53,0x1429c79000000000,0x202178008000000,0x800000020000afc4,0x252a4e2e4c264c4e,0x4b5d60b1b56ec116]) = true := by decide +kernel
theorem c456 : R 456 8 (p64 [0x959884acc42128,0xc456761095b88441,0x115bd8422088b7c4,0x4526b22df1295e89,0x5eadb6eeae567adb,0xe2dba318add82d40,0x800000000052a2f4,0x800100005e800,0x104acc004d221,0x29566a7661366276,0x24e28d8dab3609b0,0x20000000001498bd,0x2000000404000,0x56800099c4252,0xacddecbcecc4ec49,0x450c1b566c12b719,0x4afc02522d300c00,0x2800529499400541,0x4a5294e6ee7f579b,0x989b96bb965b96ba,0x9822660400604000,0x3194a320c8318c63,0x2961aa21ac3612a6,0xea722a13e6606f0,0x3de078000190057a,0x1214880160,0xc00004011931ab,0x37a2acda9e208ab3,0x60eacc9189b01a27,0x40f001eb00064015,0xe80000004851e005,0x8001001e01802326,0x1566db559b53c43f,0x566ebd5992113202,0xc4fcc6318c8328c8,0x30dd40806f0806f1,0x84632a552cb5318b,0xad4dad54530cc0e6]) = true := by decide +kernel
theorem c464 : R 464 8 (p64 [0x78420020000,0x20020004004000,0x212fd12a50d650f,0xe4ebe44d55bb6d15,0x6044484c2018c200,0x8020294bf44a0294,0xe5c681567bb8e266,0xe586e6380a867820,0x242c000000,0x2991095b8000011,0x6d80004e62908429,0x30993f5b72c4c591,0x470c11b12bb10846,0x4115dd84acc42111,0xa5c82108822095f,0x90c9c4823096fb13,0x5beccd5cacf5be4b,0xc54b0d566c14c318,0xc83194a41964894a,0xcc08100403193788,0xcaec063296ba98c5,0xaaa31aaa298a6080,0x98c6520ca320cbed,0x201bc201bc6118c,0x652c35353406bcd4,0xc1d44b54024cc0f3,0x421082008a421084,0x2109b4ca8ccab5c8,0x4c624c4acc2942d,0x88436888d1104321,0x441155990b7d084,0x2164aa1552a9d739,0xff59261d649290f2]) = true := by decide +kernel
theorem c472 : R 472 6 (p64 [0x8421,0x84aec8420842908,0x4411042110441114,0x412056d4c7d2cfd7,0x16dad7a524c0ff32,0x9568042110001000,0x100022277122420,0x284a0010c430b419,0x3451cb2d0c2303e8,0x445560122712b112,0xaf1207119140cf07,0xa009065522000000,0x4255e030840100,0x4456603188c230b2,0x18f2514b2c388000,0x3caf553884,0x40000004000000,0x10000148425499dd,0x9c7d986da8afd8db,0x1822a08000000000,0xf084004000040040,0x80000849d4,0x4a94c59411930791,0x3756ef4456813121]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (appendSafe (cs c56) (cs c64)) (appendSafe (cs c72) (cs c80))) (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (cs c112))))) (appendSafe (appendSafe (appendSafe (cs c120) (appendSafe (cs c128) (cs c136))) (appendSafe (appendSafe (cs c144) (cs c152)) (appendSafe (cs c160) (cs c168)))) (appendSafe (appendSafe (appendSafe (cs c176) (cs c184)) (appendSafe (cs c192) (cs c200))) (appendSafe (appendSafe (cs c208) (cs c216)) (appendSafe (cs c224) (cs c232)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c240) (appendSafe (cs c248) (cs c256))) (appendSafe (appendSafe (cs c264) (cs c272)) (appendSafe (cs c280) (cs c288)))) (appendSafe (appendSafe (appendSafe (cs c296) (cs c304)) (appendSafe (cs c312) (cs c320))) (appendSafe (appendSafe (cs c328) (cs c336)) (appendSafe (cs c344) (cs c352))))) (appendSafe (appendSafe (appendSafe (cs c360) (appendSafe (cs c368) (cs c376))) (appendSafe (appendSafe (cs c384) (cs c392)) (appendSafe (cs c400) (cs c408)))) (appendSafe (appendSafe (appendSafe (cs c416) (cs c424)) (appendSafe (cs c432) (cs c440))) (appendSafe (appendSafe (cs c448) (cs c456)) (appendSafe (cs c464) (cs c472)))))))
end Cp9u3d3
namespace Cp9u3d2
def R := chunk book p9u3d2 p9u3d3 478 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d2 i n := chunkSafe Cp9u3d3.safe ok
theorem c0 : R 0 8 (p64 [0x280a0,0x280a027830802278,0x2a79667e22108421,0x10c0648f06c213c1,0x10882209e4884411,0x1e0888a23c17ca03,0xc4a53c36318f0ef3,0xbc382ef0e8f3e12b,0xc360f1421084216f,0x1793c1841e3c1e1,0xc210b4250b61678f,0x285b8c40364457b6,0x55edb1edbfb9530,0x958c137040000000,0x3cb0581011000b,0x840400000005,0x810b401100000581,0xb01313c5209df8a,0x44c3c588af1606bc,0x582ef168fce12bc5,0x6318367294a4f15d,0xe811d3e501fa94a5,0xb5e2c9f7cb5278b,0x2d4b5285af3de7e9,0xe0c2d6445836fe60,0xdc179270958c89b4,0x165108421404f044,0x2228069042160501,0x4042208821405010,0x882209cf24582389,0x2939cc88af5ef3bd,0x782ef5d8f5e8f9e1,0x2bd760c488421084,0x2100b72892100910,0xb021084451242808,0x421384490a02139e,0x7b89213c973c1782,0xc88af5e06bd782ef,0x5e8f5e12be77a2fc,0xde88d63803b94e53,0xa0a7e2e5005729df,0xaa01b9dfbbf82a0e,0xfd4efd4e73a0e839,0xce73a0f3e00bb0e7,0x3cf73cf739e0bc16,0x44563f97cf05df3d,0x1f3b1f3cb17cec1d,0xf94a4f6e400e5278,0xaf0400e9e1e99280,0x327b727b7293c596,0xa5a7b727d727b727,0xb6f1626c9edea0dc,0x9edbc5c6a0dbd7d3,0xdb93eb7aef9f4f6e,0x4faf4f6de2c291f0]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x9a12dfb8497ce11c,0x22c5982e10c2083f,0xe3efabe0f5f7bf77,0xee0edfbc5989afdd,0xedc59836fddedc59,0x7ee0e62cbe78b313,0x5fbc1906f0662cc1,0xb06bc7ef1d62cbf7,0x7ce0cdf3c177cfc7,0xcf1d62cbf78b306e,0x2cc4d8b306e2cc1b,0x2c4042000000003c,0x7792084420020000,0x2001001004210041,0x4200c41603c778,0xf1ac5213c9c4a700,0x100001484274a,0x22ca4cc99282f2a6,0x212b183960802008,0x200b02029020084,0x79221001,0x1000000040,0x5210803c99264,0x99282f2a3d184ac6,0xaf020080200802c,0x80a408000084000,0x3c210010000001,0x400005210,0x95205f288b27f320,0x72a3c1a4ac60b20,0x20080200802c078e,0x2909e08000002100,0x3c2100100020000,0x8008000010000148,0x4254a92a49fcca0b,0xca8f0612d282dc07,0x8f094e0801e3c200,0x8200801e3a81699f,0x881e480000000f1d,0xe489e09800f00007,0x960f0800001e381e,0x3880078e078e277a,0xa100b50057820ade,0xb18fe5e0c177834,0x782f458c2297960a,0x7cf1c13f9e3f8128,0x2378e085e4bc7f3c,0x7f3bd03a065e5f80,0xbbc77978796f1de3,0xe1e3bbd0220340fc,0x256318f7c00c17a5,0x18c1a01084210842,0x77af040e91e0d842,0x908421104490a021,0x8441124280844d1,0x92141ce2484f264,0x6f51175267505f5,0x47870958c78ac19c]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x108,0x420ca0ee678a80ea,0x6d21f2990843ef32,0xcfbd1233ef448c8,0x320cf15123691232,0x1f7b9e7b9e7b9e7b,0x9e799cfbd0f0de18,0x736322cbf98b20d5,0xf3bd58b341ee94a5,0x278aef438e83786d,0xd4a5285af164fbe5,0xa93c596a5a942d79,0xef3f4f0616bc30d7,0xb58c836f660df24,0x9be163226d05e842,0x1085013c11088a0d,0x2410858140501088,0x2208501404220882,0x73c91608f1644711,0xe28b0e731f6bd77f,0x2f5e3abd763d7a3e,0x779af5d835200000,0x19c16006579,0x618dca001e580000,0x2c08094000000b0,0x20e0000f2c16041e,0x5c0173cf70b0e786,0xe786f3d9115f9bf9,0x7e60cdf9d1f9bd58,0x6ec7cec1f1706172,0x9ca741501dca0bee,0x53bf540373bf77f0,0x541dfa9dfa9ce741,0xd0739ce741cf3dce,0x73cf739e1e1cf0dc,0xf3d9755e8c0d7cf0,0x5df3d1f3bd17cef4,0x5f3bd11f01084210,0x8420bae512420b62,0x160421088efc9214,0x42109c224850109,0xce79e4909e491e1b,0x9e1b9e7bc363ed7a,0xef65ebf1ebd1ebbd,0x17cef45f9bd11cc7,0x59729ca7414fc5c,0xa0aee53bf540373b,0xf77f0541dfa9cefd,0xce741d0739ce741e,0x7c01761ce79ee73c,0xf73c3c39e1b9e7b1,0x8c7eaf9e3abe7a3e,0x763e77aaf9d83e68,0x421fba02aa106705,0x333c540513690f0c,0xcc43c343f743f742,0xc833c5448da448c,0xfdd0f5d0fdd0fdcd,0x1650fdccf162cc4d,0x449fbbdb36a2cc1b,0x449fbbdb33bf33c5,0x43d77ee13cda8b30,0x6d0f5ccfdd0f5ddf,0xbf377ef9ddfbd777,0xef9ccfdd0f5ccfdf,0x4f6ccfdde2c2933f,0x7d3db33f7d3db379]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x29c2ac40f10,0x80b2042209041088,0x241044407d21b444,0x11ce7390e40a9210,0x53998682a607e6a3,0xbf7aa660a4084210,0x84213bd7822949e2,0x6042908421104490,0xa021084411242808,0x4420892485073892,0x13c990a320a1c699,0xa7b3ae6a8f0de6b1,0x8f158354280a0280,0xa0278308022782a7,0x9667e24783210842,0x1088613e47822c08,0x4f04422088279221,0x104478222288f044,0xf054a786c631e1bf,0x978757de1d1e7bd5,0x786c1f1210842110,0x613a8b104da24478,0x24228887864821e1,0x920422088b120f0e,0xa24f2e16920852,0x2c4c3c30f6893ef8,0x5a4c29e5aa01ab0a,0x806c63f7132fdd8f,0xddfdc83886416477,0xe820082220840004,0x4110f0c00101044,0x9701101e44678a4,0x3bf13bf022c4209,0x512244260cc340d3,0x3b3521abd133060,0xc421085010931604,0x2448a11e41085814,0x501605820882140,0x50160582088273c9,0x73cf23c5911e1b9e,0x791e2bc385a2c39d,0x4a3d77f2f5e0cbd7,0xa3d7a3e77aaf5e83,0xf242108422142350,0xf0c822d02248f048,0x47864220887864c2,0x1e19304220887864,0xc21e1930e721e1be,0xf85ae79ee79ee79e,0xe79ec63f77f2fdc1,0xbbf7a3e77aa3c821,0xc42e203e041bcf10,0x21fc3ebc1c603de3,0x1e70f0f18c3c3c3,0xc3c3cf79ef0e16c2,0xd79ef3d8c63f909f,0x66947a2f558c17d]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x8421104022c0240,0x4890090211c01084,0x4000400004000882,0x1448908018441650,0xc4310c404b451e8b,0xd51462108441008b,0x90122402408430,0x421100010000100,0x22407122420284a,0x40cb4310fe501551,0x473d514021084428,0x8b08824c489088f,0x484300421108000,0x8040004000882444,0x89080a129144510f,0xe501251473d51505,0x11e7914478642294,0xe79e654075386499,0x4fc5ca700ca15e27,0x3c1319df98001014,0xa000405280a50811,0x29dea80a0cea505f,0x1282ea9415dc31dc,0xc63f97047751cf44,0x809df8c532861994,0x650c130bf50bd30b,0xb50b9728ca329e39,0x8588b315aa77a2ac,0x52984fbbf309d53b,0xf53cb77ef2ddfe0c,0xf2d4a53cb53c7561,0x4f1d4f1d423c4687,0xf53bd0ee1c541a45,0xbbd56318f7c29845,0xa50a000000000001,0xe38bc47820058000,0x16040400000005,0x8101000005810b40,0x113c5202c0793616,0xae711e0bc178ac78,0xafe5e2c1778b4c42,0x5f31fbb072084210,0x847288891942cc88,0xb1044c1082208822,0x882208b22037894,0xa5290c4311055010,0xd1473d5132140501,0x4050140424d4f2cd,0x1c9890842108443,0xb115e2b49816042,0x13621104413cb108,0x822604451301d436,0x894a6318c64150a2,0x106947a2f558c1cc]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0xac2108421087,0xb91ded8429084211,0x4490a0210844112,0x42808437c8424850,0x7109210f5d495d41,0x3d41dd3e17ab095e,0x1b24f34635e3bc77,0x8fe78fe7e2f1de3b,0xc978fe78fe77a3cd,0xe4f877bc7792f05e,0x5bc778ef05e3bbd7,0xe237648b1e6bcd79,0xb04e48c1d922f85e,0xac251aa84210842c,0x3c64f1477c20f2e0,0xfa61085a100650b3,0xcb1b7277b00f0f36,0xa8bdb83af6de6bdb,0x8ab10e12ca960aa8,0x2001da07960,0x1d600094fc400796,0x802007960796000,0x8008020079607960,0x80e79ee7820f3c,0xb161cf3dce79b255,0xf9c137e7795f98e9,0x7e6f861bbd57cf41,0xff1ce395e5c3b796,0x38de58e11befc46e,0xbcb79636de5bcb79,0x6f2de7bcb796f2de,0x5bcbc3cb79ef3de7,0xbcf7bb1e5eec0d7b,0xb0846c8d77aaf55e,0x8b0709c355ca729c,0xa729f8ba4a1a6efd,0x500dcefdcefdcefd,0xd277f0739ce739d2,0x741ce79ee73cf749,0xcf2de78d173c1796,0xf563cbd181af9e13,0xbe77c2f9e58be763,0xe77aa3fa21084210,0xa02782e5104f2442,0xc084280a0477e410,0x84280a0e11042809,0xe0b9cf3c8273c179,0x6f363dbd7966f5e0,0xebd77c2f5de8be78,0x4afcde88df108a70,0xb900842210001008,0x423c3210833d0a54,0x3022c220cd12242,0x2600010002208712,0x2420384e43110550,0xc404d451dfbd518b]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x258916c9623c325,0x88f0c92b42923e57,0x871ed10ddcfb51a7,0xeec23c1b401211f2,0x9084912482234492,0x1eb91e0908491248,0x22344921e1930491,0x1e1a1df90d468984,0x3c32610f85dfbcd4,0x3c37df24c9893cd7,0x7ec210b77ef9c984,0x3c37864250f0f510,0x4bf9e1907786f95e,0x1c937ca415f79037,0xdf47cb245f7be57a,0xef96b5bd7202f95e,0xdbf77aefbe49bd77,0xb6fddf2bc37b6f0d,0xedbf7786fbe0dbc3,0x7b6fbde1bf77c2f9,0xe4dbefb6af0dedbe,0x7a3d71fef9de1c41,0x7df24df7c1b29e04,0x2000000000ac278e,0x40000004080200,0x8420082008407e82,0xc07923ec7c8a4278,0xeef6358000008000,0xe7109c294c19413,0x93cd941d93e17ab0,0x970c1d8040100401,0x58101481004200,0x84f240080,0x80000002000,0x394421aa293cd93,0xcd93cd941d93e17a,0xb095e8b060810040,0x1004016040520400,0x42000000217800,0x8000000800000020,0x10ec4250a4f365,0x1ee504e4f364f85e,0xad25782c17604010,0x401005803b45213,0xbd00000042000085,0xe002000400010010,0x200003ac4250,0xa4f864f86504e507,0x64f85eac25783418,0xc000000000f26c22,0x3bd002c000000b02,0x200000002c08080,0x3cb05810b40111,0x1ce14892783005e2,0xc9578b04de2c1d78,0xaf861bc25f3cd786,0xc1c0040100401004,0x3b5539ccf04000,0x3c9b087b987,0x98003c400001e588,0x1e5804003cb0,0xe11294a7aaf55ea,0xbd579b04deac277c,0x2f85eabd57a2c1e4]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x8421094a,0x160ca876a742b309,0xe480ca26aa211c4c,0x4c6001df90400288,0x20294a2294a529c4,0xcdcfb5e8c0f74117,0x10373d117f140421,0x842809de9084c44,0x2908421104490a02,0x1084411242808442,0x123248502384f1dd,0xe92f24904b74cd3d,0x9d7354786f358c93,0x668100000000200,0x8000213c90020000,0x290a0000200842,0x80041020084095,0x8004844205804a45,0x83bf14a60ca07ca,0xec880d9e6bd184a,0xfcd8382e24ee5394,0xe79ea24ae53891a9,0xf8bbf540373bf77e,0x4854f2dcefdcf3dd,0xfe1ce73cb73cb739,0xcf0dd873cf73cf73,0xcf73cf73cf73cf73,0xcf73cf21b025e8c0,0xd7cf085f391f7cef,0x448ac84210847291,0x6211d78646d04782,0x423c32110efd1624,0x104211c445890411,0xce79e8b120f0e00a,0x9873cb26098c3e1,0x92afde07bf783afd,0xdf0be77aafddf0bd,0x760fbb88cb94e53a,0xa876e5394fc5dfa,0xa01b9dfbbf82a0e7,0x7ee77ee73a0e839c,0xe73a0e79ee73cf73,0x9cf3de7b9e7b9e1b,0xcda9ef4606be7822,0xf9e4dbe779af9de8,0xbe77a2404e22ee53,0x94e5115729d25113,0x77ea806e77eefd4e,0x77ee93bf839ce739,0xce93a0e73cf739e7,0xba4ec3cf222e796e,0x79ee79ef3d8c63f5,0x7cf1d5f3d1f3bd57,0xcec7cec1f9000000,0x21e0b01e4b94,0x3cb00000058101,0x3bf0000005810700,0x580f25ce79e2c,0x605873c3216fb5f9,0xbd97e7c7e63fdf9b,0xcd7e6f45f3bd11cc]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x8421084,0x2bee523442baf0ca,0xda08423c32110efd,0x1a24904211c44689,0x2411cf0de1a1f791,0xce79e8d21e1ea16d,0x223bf781efde05bf,0x77c2f9e8fde8f5d8,0x3bae2b2e53a4a876,0xe5157729ca77ea80,0x6efe4a93bf539dfb,0xbf53a4e939ce739c,0xe79ee939e1bc3739,0xce79f488e4f5ecbe,0x7e3e72aaf9e4dbe7,0xa3e77a23a0842106,0x5153320c83690545,0x87de64190641b48,0x9190641906d224e7,0x3906d39e799e2fa9,0x1a62cbf98b3c7cef,0x862cd1fbb1fbd063,0xed6b5bcf1ca7facf,0x14a694bb5a36fade,0xb3efb7ade8d7678b,0x6783006cf3de7d22,0x3c4d7b31379105f0,0xc4d65282b3a7b3a8,0x1fad3e929251de99,0x457a7a7a74d143d4,0x1bd41b852505f4c0,0xfd4297a7397506de,0x9ce5d4297d3a7a7a,0x7a7a7a706e7293fd,0x3db7ee4f5fbe9e9c,0x1bd4418b2fa626bd,0x3836fa626bd3836f,0x4e0d9356b5a837a8,0x16fa5f293b7a64e5,0xe9e9e9d350b7506f,0x506df4e9e9e9e9e9,0xe9c1bd3db7d35af5,0x6de9ce5d41b7a73,0x97506dfbbe77dfa7,0xa706f4f6e2cbe989,0xaf4e0dbe989af4e0,0xdbd383647c210840,0x1400281042248028,0x840108020004000,0x400089388042324,0x5c0426e48b6481e4,0x822420ef45e88a50,0x9dec2488a0277b08,0x2280a0277aa79e6,0x876477b213c11084,0x2110c4d48ef45e77,0xb1ac4278a2110447,0x7a279621104477a2,0x78e4512523bd13c7,0x5115110f7caf35f2,0xc7b7a303df2c117c,0xa415e8bd1782c277]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0xa42909e28a44d0a4,0x4d0a4210a52109e2,0x9084108521088220,0x842208822288240a,0xda30fabbba7b3a81,0x6f95f0d29260b809,0xdeca488a4277b285,0xa2929e79a1d91f28,0xa4278221084ef5e0,0x90c5c482109e28b0,0x278a41104277a277,0xa4110442bea2ae47,0xd2277aa13c77ca61,0x5f2d0a4bd97cbc7c,0xa41694782c22fc18,0x378aef4c0bc52fe5,0xf5f4bc577a5ede0b,0xbd78afa4b996f7d2,0xf170f14b3bc3c3c3,0x78af0ddebe977a54,0xdde94f2f2f869428,0xef649df294a306f8,0x84210847d287cba4,0x1084d10882234492,0x8422088d1248239,0xc8d11e0e8bba0862,0x3c54688f15e2c6d7,0xa711de9bd97a7c7d,0xef862cd1e9d34c1b,0xa2489224892560d0,0xed05d49221084418,0xb99712de87cba410,0x842ca82209841104,0x43c32208a5288841,0x4d78652e94a50a2b,0xf5273c206f8694a3,0x6f884210847d284,0x1256213442208822,0x3449108822088d12,0x4872088d11e0e8b6,0x988f151a316bd169,0x7a711de9bd97a7c7,0xdef8694d33541a29,0x4a5278af14b3e8b2,0xea4ef64fbe5a93c5,0x96a50b75278700df,0x4c9f7bc58dafee23,0xc1be41b2835ae2ab,0xfb7f6f6d82ce2908,0x4210b0278a291104,0x1084f14529104410,0x84278a293c585a41,0x104477e4113482c6,0x4d0ad28026179f4c,0x477d303df4f1eb90,0x17d25869478ac1c5]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x290a4290a4,0x278a277a4d10cb92,0x5a10842109e29084,0x90a4214842208828,0x844112422288240,0xadaa6a9a7b3ae3e5,0x7c34a4a8310277a2,0x13bd109de89e2a8c,0x477a2f09e0884213,0xbd13c5218cf91de8,0xbc213c513bd16082,0x2605e13bd13bd208,0x8ef44f1c8fa54655,0x46444f1df2be17cb,0x47aef65f2f294209,0x1084220a44219712,0x888342214084328c,0xf908411084110442,0x1082428887864508,0x84261144510fd51c,0x73e1450568421085,0x1484277a4208521,0x842208921404210,0x8822485010884326,0x28488e2484f26467,0x492419b9199d334f,0x675cd51e1bcd6324,0xc19e21084248865d,0xa32a8220c991e09,0x8f0c92249044110,0xf0c9824892411044,0x3c3261cf05cf3d0f,0xdf7b9ce79e4c21e,0x1a1e1ea16d28fddf,0xcbf7e3f7a3e77c2f,0xde8f5e8416421084,0x221464504448863c,0x8478642208822244,0x8108822088912087,0x22c47864c3c30d6e,0x7224e79ec7dafddf,0xcbf7e3f7a3e779af,0xdd8f5d8368294842,0x109debc12f642104,0x2148521104410a42,0x94a1689e289debbd,0x93a4d11e098d3164,0xd0a1280221104411,0x1c412056d534f675,0x4d71e1be1a524c1d,0x11485213c51489a1,0x489a148529084213,0xc12108210a421104,0x410844110442b241,0x2056d189d447d40f,0xd7083be1a524c170]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x2,0x1084211f4a104958,0x842110441248d124,0x4221139d0446892d,0x1e14391a22344783,0xa3be8223463bba3b,0x6f4df6bd37fef4f8,0xfbe0e83d82fa66b8,0x38629084210b0278,0xa291104108429488,0x220ac2109e28a4f1,0x4ec9106ec8223bf2,0x89a41d726856940,0x1209f4c637d3285f,0x4f1ebc1d7d3c0770,0x5de2b072e1084210,0xb1d53a723a3083cb,0x84a1085a12859e5c,0xb06e706a7918dedb,0x1edf1edf208c1d07,0x305c4b084248873c,0x8f0c87350a396822,0x849124478647868,0x22088261cf05cf3d,0x1a2490fbdcf3d0fa,0x5f7a1f791e1b9c82,0x211c892fddffbf73,0x92fdf8f9ef2bf783,0x2f5e83f271ce2bc3,0x386f3ce09bf7de6f,0x673be5786f0cddbc,0x37def0df7bc3372f,0x3de7bef786f3de7b,0xef786fbdf7c7d892,0xf8dff9b736b08610,0x83783268d8390421,0x8421b37291a21b1,0x7866bd042108443b,0xf468924130423c37,0x39e7a34493c385a8,0x239e1bc34110e469,0x1a8c318dfbbff7ef,0x2dfbc1d7ce0cdfb,0xc0b7aec1e971ad72,0x9d2543b728d5b94e,0x539dfbbf92a4efd4,0xe77ee77e6a5d273c,0xf739ce79ee73b4e9,0x39e1bc3739cee579,0xe4a17cfc7cf045f3,0xc117cf05df3bd11d,0x94a4f6e502e5278,0xaf04d3e8d2e99280,0x327b727b7293c596,0xa5a7b727d727b727,0xb6f1626c9edea0dc,0x9edbc5c69eb9a3d3,0xdb93eb7aef9f4f6e,0x4faf4f6de2c291f0]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x962689ab46f26,0xb4fb4962689623e5,0x7871750f1d0fb51a,0x7a6fb492b44f2689,0xa210844111a2491a,0x2489a2688fa49a43,0xd32691a7a706c92d,0x7084420ffa344923,0x44921dfa344921e1,0xfa499248d11e299f,0xb91e2a35a3fa8d69,0xed95f8a521084277,0xaf04f59084108429,0x88220a0290a523f,0x6278a277aef64e93,0x447827e4fb934284,0xa00884421c72088e,0x20882d463d3ffd73,0x5c78707426c17930,0x7a4521484f145226,0x8522685214a42108,0x4f04842084210882,0x20a0211087148221,0xad20882d735cd735,0xc82307425c179305,0xc0521484f144ef49,0xa21cf26852108529,0x84f148420842908,0x44110501088439a4,0x1488a20882d735cd,0x3ffd71f2c1d09305,0xe5418613bd949114,0x85213bd53cf343b2,0x3bdd1f51484f0442,0x109debc1218f2904,0x210b0278a4110475,0x44ef44ef48a38241,0x10d9a8d591f489de,0x904f9608be58c3c7,0xfef978f960884782,0xef05847783e6f15d,0xebc53e27bdf49ed7,0x8aef4f5bc177af15,0xf49e73c6fa5e2bbd,0xc3c3c3e9c1d37d27,0x2cdfbe977afa7104,0x60ef39c7ffce0458,0x2e69d83704210842,0x3e943e5d20842108,0x8223449209221108,0x7de8d125a85a8239,0xc8d11e0e8f4a0882,0x234478af4e31bd37,0xfef4f8fbe0ec5982,0xef4f9a60dd124491,0x24439eac1a1da344,0x91084220c79cf29e,0x343e5d2084220882,0x61043a28521e190d,0xea08a5208843c38c,0x31878fb78fff9c82,0x309c2184134ac1cb]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0xf2e47bcb44ef2d,0x12a237968850fa1d,0x796f2de5bcb796f2,0xdf7a1b796f2de5e1,0xe1bcb796fbde5e1f,0x7bfd8ff37dffbf97,0xf303606bf97f2c60,0xdb00000000864000,0x58085de5a1511000,0x581043ef00,0xf2c007960b020f,0x2e008880796f2d00,0x11052469fec8586e,0xffe1bc0f86f03e1b,0xbf986f03debb07a4,0x10048f00109,0x8002700008020000,0xefd08801003cb0,0x796277eeff40,0x801e5bcb77e013bf,0x7fb5ee1bca186ef6,0x61bc0d86f0361bc0,0xd7a2f44770521485,0x21484f1452268522,0x4b421084213c5210,0x92148421088220a0,0x211090ec82228822,0xb502f4fb74f6750,0x2df2bcd0aa00e4c1,0x9613bd109de89e28,0x84a311de8bc27822,0x13bd13c51088641e,0x477a2f0b0278a211,0x4477a2796277a27,0x7a4786277a452032,0x3bd13c723bd13cb7,0xcaf35f2c5d7aef65,0xf293b0a600488842,0x20a4414844128849,0x850210ca41e4210,0x442088221104221e,0x1908420882210984,0x20d43ed44df41397,0x3d54051166108501,0x4842109de9082148,0x4210882248501084,0xf144410a12108848,0x56490a1241647124,0x27932412492103c9,0x2e9f6e9eceb9aa3,0xc379ac649837e421,0x1e1921d908852034,0x1110ac8f048f0c8f,0xc844110443c3260,0x8f0c8f0d0fbc8f0d,0xfbc8f0dce43c326,0x1ce43c32610f0d0f,0xcffc097ef37dfba,0x17cef75fb84f201]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x42100410,0x401003cb048f243,0x492c100000004200,0x23d10b000020080,0x44660040100011,0x2884043204264786,0x808527fb27fb67f,0xf67b3681efe5fcb1,0x83cf0493084123a4,0x578690e108421647,0xe8ee5846b083c383,0xc34630b2294472c3,0xc3c3fd826f65ecbd,0x97fef65ecbdf7bec,0x60bb00000001603c,0x9b088000000002c0,0x821e98000001e582,0xc085a008880002c0,0x85920a00220a4478,0xaf1642f9fff9ecfa,0x9c377f3e7b3a60d,0x402008020045a079,0x6091e8d124000000,0x23f47a8ec0f26c2,0x20000001e18108bc,0x1e5811088800,0x2002786882aff5fa,0xbfd9beffdfabf581,0xf04e0ac156307a44,0x2108429084495842,0x1084243d32124280,0x842121f210921404,0x24584490a1247282,0x124246faae6f15ff,0xbc57b2f1609c1593,0x3a649ec8d18a5285,0xa280a02909e28a04,0x79629084210858c2,0x3521092b08421104,0x4d08422110e90447,0x10441699a90ba7ff,0xa7b2f0e09bf97f32,0x60ce6b4fa519a317,0xa68bde9e9e9e9f4b,0xc37a6fbd0dbd3d3d,0x3d3ef422f4f4f4de,0x1bd37d2f4df4bd99,0xb395ecc0f826fe5,0xfcc1b641be0cc000,0x8011681e5811580,0x8a400110100400f,0x2c0f2c000010fbc0,0x801e58b04901e58,0x1e581e3bcb1608f0,0xc00400487eb1fe1b,0xbff86efe61bbf986,0xf04e1bbf97af41ff]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x2100421004100401,0x58101481004010,0x1e5bcb4ea,0x2100100000010000,0x40000424b6274,0x9927db27b32e48a1,0xe1e6b1833d084210,0x82737969c7528421,0x7970d40193f083c,0xb79696752796f2f5,0xc3c58dacb12f6e5,0xbc292830a5e6b18f,0x6d82c82108421605,0x148882484210842,0x78a283c58024111f,0x488421405278a9bc,0x884ae4111df92c28,0x11e5a1368a10209f,0x4c857d3285f4c0f7,0xaf03df4c0f81b035,0xe2b07de52949e2a6,0xb4d3a4cfa94a4f16,0x5a94a00c0178b8d3,0xc34aba93c349bac6,0x9e2b1f6c1b7b306c,0x9fbd179ac63dbe0a,0xf913291319084221,0x30a5f4110974896c,0x8f0c8f0de5a5923c,0xb23c3425723cb43c,0xb23c3211044110f0,0xdf7a55261dfbbf43,0xc3261dfbbf43c323,0xcf43c343c364097e,0xef8dfba537a2f75f,0xbb09140944532527,0xb9cefddf81e581df,0x89dfc84083bf001d,0xf884efddfa4d709d,0xfbbf73bf77e49385,0x211dfb9cefd8fb6,0x1af21a93d86af461,0xabd186af44740100,0x40100400f2c10268,0x1004200000100004,0x2000000009a00000,0x48f108002004293,0xd993d9b3d9b3d9b4,0x137f2fe64c176040,0x100401005808b452,0x1480004200040001,0x810000000134000,0x4562908002004,0x293d993d9b3ffb3d,0x9b4137f2fe654180]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x2,0x13c51084210ac641,0x2428084210bc2220,0x92140421784f1488,0x2485678aa444223c,0x341242796678be77,0xb1fddec4977b1a5f,0x9c7977ac631e2b06,0xfc4278a210844b0a,0x441104210844b0a4,0x411042112c29110a,0x3c8225a51b45277e,0xefc96158cf17cfa5,0xfebe98c6fa623bd7,0x92afa58c88af1583,0x6a0000000420a040,0x158500401084010,0x4010828d04010840,0x10580f2545a89142,0x4000000013420000,0x4ca210004800829,0x3d9b3d9b3ffb3d9b,0x41382b2664c1e514,0x8501405213c51408,0xf2c5224a42108421,0x3c12109214842108,0x8226842110898c82,0x225120882d40fd3f,0xdd73503e07bcd632,0x4c19010a40140429,0x84277f324449005,0xa021093e88027,0x9621020010858102,0x10842226b00849,0x8440224f1130013c,0x71008a1c8c270852,0x48f458c1c8160501,0x604212855064c0bc,0x28614089e0884211,0x1dfa7b23bd13cbc2,0x7516058827314058,0x23c3160422089878,0x69a44f1c8efd2f91,0xde89e593027969fd,0xe6bd763d7e3d728e,0xc6110905220a4210,0x8829924248428008,0xefd3ea7b21082210,0x9c4044000226084,0x4267110841104426,0x8862188e20a2bd1,0x79a860c00a029084,0x21084ef48410a421,0xa42208509084211,0x4490a0211089749,0x21408e2484f2649e,0x4924277d334f675c,0xd51e1bcd6324c193]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x50148,0x42908421104410a5,0x89e290a5089e292,0x25e89e29084278a2,0x20892d084425b320,0x88efc961205a90ba,0x7dba7dba88ef5e4a,0xb222c98362005810,0x401605800000440,0x4010058160000011,0x1003cb13c52481e,0x3cb05bc278a4532,0xb04123d1ffd12,0x7d4f521bc95f5294,0x199b5951daca86de,0xb29f53b6b7adeb3c,0x5b66f2de5bc5536f,0x2de5e14aa9378aa3,0xe04c7f81312691a6,0x4c796318c15c10a,0x4280a42108441104,0x280a421084411042,0x942008a4897a278a,0x421108a6492911df,0x92c240b5217518f4,0xcd4477af25591164,0xc190002c00000000,0x2c08088000000002,0xc080880058007960,0xb021689e2202d613,0xc5209df8a4896a27,0xfa42fa31fa23fa4a,0xc3788be7dac60d08,0xf2400040100000,0x138000401000000,0x13bf0400f2c00001,0xe589df8b0efe40b5,0x85877e277efb6bdc,0x37af30de23c378b7,0xdea7c37baac7a23,0x7d6b297b5bd6f59e,0x2dad6f5bd678b6f6,0x14afacf164f0edac,0x3ed90b13631c4d88,0xec88ac642d79a258,0x2148421405210882,0x2484210a02908441,0x104280a421108a4c,0x824785223bf24ac8,0x15b4ff75187511f4,0xc7af25591164c175]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x8000000016b02,0xc078e212b9002000,0x2c08000200000b0,0x20000800b0200008,0x4adc8f0c1013a4fb,0x64f665c9524cc3cd,0x63060d0812048129,0xcad402f208856680,0x2084101042080841,0x8442b1709e7908e,0x402c67fa68c26a3b,0xf7aa6621829a4210,0x842214abd1623c32,0xa1786423c321104,0x412089120422088b,0x11122410e4588f0d,0x12261e1aad739d87,0x3cf631fbbf97efc7,0xef47cef55fbb1e1b,0x74c0000000001e3,0xbc9556293c513c52,0x6000b000000a4080,0x8000000290202000,0x29020222a913c18,0x491041ce78afb5e2,0xbd978bc78b4c3cd7,0x8ac63072210843d0,0xd4a10842d089f294,0x216b2a394acf264a,0x5e4f15e2c6f8c71b,0xec4c6f88f1b6a8b2,0x22b1826200400004,0x2000085200000040,0x10844f0004200010,0x420a9c005422100,0x2b081602a51484f,0x1442b485b463b447,0xb4c1b3ed644578ac,0x1a110a4210842112,0x5610842109042485,0x944f1084253e421,0x24280844f124490a,0x62124278af1642b,0xc58c6f1623bc5982,0xc88ba649f68ce8a0,0x290a0290a5089e29,0x23c2908521085211,0x449584210882208,0x422114e9044712c2,0x40b4cd573d461d44,0x778725591164c17f]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x2100401000000,0x78e2102008001000,0x1001084010401,0x79300410241e1c0,0x1040000580200002,0x145713a4fb64f664,0xc97254c3cd6306cc,0x401040b108bb480,0xb108bac0a72e9010,0x8211084108442104,0x27110f0c42821c44,0x110f0c445a2e03cf,0x110887ea8e2288a3,0xbf79a8a0cf917391,0x7292c491e4b1171a,0x1e5a970adf5ba8f1,0x16d908b648441104,0x42d722d521104411,0xf0c915dce43c322,0xd3739cf3d60abb22,0xb743c342a963fd3f,0xf1f69421af758c20,0xf000000420080200,0x3c7108008020080,0x80080200000,0x20020f265382048,0x3c380208000212d1,0x13a4fb64f665c932,0x54c3cd6306780401,0x40108b3c0e202c,0x222cd21044110441,0x11c4112441108443,0xc3139c426084921f,0xea230a2887c2efd8,0x860ad816581c0708,0xf2d4e91e0539648,0x1ca109dfa8427384,0xe739ce73cf70a042,0x39cf3dce731febbf,0xe3bfa3bf58eefde6,0xbbf60be02c0b02c0,0xb02c0b03c058a477,0xaf95618016000000,0x5810100000001604,0x400016082c08088,0x279e0821de7b3ee7,0xa8c63e579a315084,0x2108595fbbd25f24,0x61057b085a128421,0x684a1679eaee4f05,0xe1bcf63ed63d9927,0xc927463248bcd141]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x13c184011484f0,0x6113c521404f05cf,0x2d523c8f064213bd,0x1085813bd2089810,0x8427822782411042,0x7822782472df2088,0xb3dcb248f05f2c91,0x13c1709e4bc37dac,0x7faf0e30bc3a3c38,0xf6c63c1612ce17fb,0xbd782bf5debc177a,0xbed7cbe59230b70e,0xf579bc1c3c3c3c35,0xdeef5e0bc1786f05,0xf2bc17caba56ebe5,0x782ad5e0aab8bb20,0x58f662ef2946318c,0x1d3003c000000002,0xc08208000000002c,0x808800001e05810,0xf44f110000580f2f,0xcbdc5e20bc478a47,0x8af15e3c8578f18d,0xe3c4786f255e3b1e,0x3b34c1c810842110,0x4a221e1908421088,0x3297a91162088221,0x442104a02bf1108,0x4c21887ea8e228e7,0xaa86098920491204,0x912045dae82a47a1,0xe1bc521178908822,0x98410844110f0c8,0x8221c878645b6823,0x9ce58a4572878687,0x86fb5f6b1febed7d,0xb4a3ed7aac63183b,0x4290a4280a4280a4,0x2809e2bbd5e64f11,0x7888421204490a02,0x1084414892140422,0x116c92428114477b,0x657a2821e18adae6,0x99a7f6f95e6b1836,0x8280a42108421630,0xbbc8414242148421,0x882108422089214,0x25004422116b9242,0x811df924281242b6,0x9f6e99ae6a8f5de6,0xb19260c902100401,0x3c210200,0x802008020f260082,0x478608001000010,0x80000002000021,0x2d512a4fb64c93d9,0x97254782f358c193]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x18,0x6acb4a26b4acb092,0x32184188c602a083,0x2940520c80000001,0x8ca616a59293d09a,0x8d5a8aba983a82f8,0x6fb984b94e5394c1,0xdca7494fc5dfaa01,0xb9dfbbf539dfba4e,0xfe0e739ce73a4e83,0x9ce73cf749cf3dcf,0x2de1b9cf3de7b9e5,0xbcb58f16de8c0d7c,0xf045f39557cef35f,0x3bd17cef44874008,0x800001585004,0x10844f040108305,0x401084c70580f2d,0x81b0114240000000,0x10400000b9c42000,0x5614102b3d9b3edb,0x463b52d30591164c,0x1ce1405214052140,0x522785224a421484,0x2108822485210842,0x20882108845ca411,0x16592c240b516f4f,0xf75cd4478b6f358c,0x9305f85014850148,0x501489e148929085,0x2108422088210842,0x2089214842212479,0x44712c240b4fb74,0xf674fb75775e1c7b,0x6445930610501485,0x1485013c12788bb,0x4929085210a42110,0x4410a42108822084,0x2211759242911c4b,0x902d3edd3d9d735,0x4786f86949506204,0xef44277a21094623,0xbdb49113c113c113,0xc113bd13c113bd23,0xe532f5109e288441,0x1302f0844111de89,0xe3914b848ef44f1d,0x4abc4f1df2bcd7ae,0xf65f2f1f2d18c1fa]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x1084210888,0x66a410846111e088,0x42208827826318cb,0x6551bc3666f0d2cb,0xc363b00c6dbc30f6,0x24e2710441088223,0xc1208901c8242a14,0x25741bb431b77e48,0x50cc501e435c8421,0x8f0c8cbd0a65a82,0x219591e0908f0c8f,0xc8f0d044110f0c9,0x823c323c34110443,0xc3261cf3dcf3dce7,0x3cf73cf43c37870b,0x6947eefe5fb9b77c,0xe365fbd07c194b27,0x7870ede7b25646fb,0xd90b1f7caf0de1b1,0xd636f0df7bc37def,0xdf7bc37def0df7b,0xc379ef3de7bcf7df,0x1b636d234a537f28,0x4da91f1af4a5183,0xa22108423080262a,0x21004030802f118c,0x9167910c90d990af,0xa833918786d00000,0x3ca1000000,0x18a88c00180,0x262e259a242e2362,0x22ba223aa0ca2040,0xc554600,0x1e48000009c00000,0xa0000f254a7e2253,0xc9626c47085706bf,0x56f046de7863139,0x108421084261ee51,0x25689e2792216042,0x1088efc921404210,0x9c22485010b0e73c,0xf249e1c2d1408ec6,0x98786e79ef2d8fb,0x5ebc0f7af02debd1,0xebbe17cec7aec1f4]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x31808320ca02,0xc83200033800318,0x86535752e977e8a5,0x472d4d4d4655423c,0x3b8842108f0c8d55,0xa6a682224478242,0x3c323c323c341104,0x4489023c323c3411,0x44489043ef73cf4,0x59f791e1930f0dce,0x73c173cf45ad4a3f,0x77f2fdce4bf7a3e7,0x1d2fde8f5e844221,0x194cfc421084f044,0x21351218d0148013,0x4f22e72265234d21,0xc7232970e7208710,0x1108422088210942,0x234b22e5226321c5,0x232724e39482142c,0x8421094610902108,0x8d248b8c889c870c,0x8cbd438c820c2b0c,0x27e22309e0894632,0x9f899465190e418c,0x6318ca68ea5be985,0x12a8e0a992a892a8,0x40887b9a2a0cd0d0,0x6419a0a0ccfd4641,0x90643397219a99c6,0x718c6333d676b856,0xea5f44680cdfb2d6,0x462343f8a4084210,0x84a3090667221080,0x2233722db222121b,0xd232150e1208b0cb]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x16002c00,0x104058007920000,0x446ce0020000080f,0x244866af15b4bc55,0xe6f15b1e139bc52c,0xe2740b89d8000000,0x40408886ce210802,0x7922111b2917891b,0x913890b29878904,0xd8704a5293c577ad,0x8f4d8752949e2cb5,0x285b28030b5e2bc1,0xd3c3667a93c379fa,0x783a7dfc8c706e5b,0xc1be49383a2640ab,0xdb60be0000000000,0x3c91080080000008,0x2000041407,0x13a4a9e49be47664,0xd7f04ac4b8131170,0x9c0100020000214,0x71014422a5226d2,0x1d72163235d77e4a,0x4825435850108421,0x858210921404290,0x8421420411252108,0x4220892d42d14042,0x21198925a85a2811,0xdf925643c315b4fb,0x7503f5cd1617aef3,0x58c78ac1be000000,0x184810842111ad91,0x76911690e790cba8,0x7690498588842100,0x50110c2208024080,0x235922eb222b21c,0xd235550eb20910cf]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x20e36108421,0x66fedd5deca598f0,0x8369842d0941c5c2,0x1684a0e26cd5d9dc,0x9e0b8770af3640bc,0xd826f360ebe17c2f,0x5612b8360c580000,0x78428001000,0x1000000040000,0x42782a5497bc920c,0x8f4c8bbbc1702f0c,0x5a88e08421084213,0xbd211e0c892f0852,0x1084220892140421,0x882248501088478,0x6496a168a0e711e0,0xda008a087876d334,0xf675cd51e1bcd7ee,0xcd306e4084210000,0x4194641908311,0x48420cdfccdc4cbd,0x5dfa3f31e7317330,0xb10ee019e498c650,0xc0421c8518c6318,0xc63194df54dbd3ea,0x3d51e55171513550,0xaf0f44315439bda0,0xcde506419e9a1cf2,0x5464190e4367338c,0xe7e26319e998cf4c,0xcce5bbb756e6db53,0xda3b41e78ccf96f1,0x662b45f884210847,0x28ca6e6420898208,0x82210442104a5109,0x843ed44154461451,0xcf550c0fa2108421,0x10a6e2dbdb6a2de2,0x11e0d8846ca42208,0x8241122408441116,0x22244821c8b119ba,0x2446d6e73b0e8ae8,0xb598fb58ff506c61,0xa5099bd56318c1d0]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x84210a501084,0xef48414202148429,0x8441124280a4210,0x88224850108846b2,0x28488e23c11410f0,0xc56d3edd3d9d7354,0x786f869495067450,0x1084210a1013bd22,0x9be89e3c04277a21,0xa028104490a0f05,0xd8884280a0411242,0x83c175e2809e091c,0xd1c9213c92319730,0xb1420e79ee75af0d,0xf6a877faf0e08bc3,0x30af0de68c7056f0,0x584a20f00003200f,0x1c0000002437b002,0xc003c91380010046,0x68aef5cebbd5ff87,0x56ef4f9bbd306314,0x1489b03c0000c803,0xc7000000090de400,0xb000200002308cd0,0xddeb9b77abf70925,0xdeba977a60461827,0x12b318c8329067a6,0x20198aa040100c66,0x82201bca732a5f6a,0x1523a8f8a8bfa860,0xa9d3882a01e0201e,0x108420c6411067,0x4a672e65f2a0d229,0x8f798be985f86801,0xe3800f1c00028c00,0x3c900040003c0078,0x467a6e8dd0800200,0x94cfde0b8dc28178,0x2e7de09eb7825ec5,0xc82115713bd839d1,0x404ef60e6c501404,0xef54e64ce5c4f044,0x2108443377179dec,0x6b109e28844111de,0x89e5bbd72a211044,0x77a278eef5c9914c,0xf48ef44f1d4e454e,0x3df2c5d4feff5f2c,0x117ca5e45b81f258]) = true := by decide +kernel
theorem c216 : R 216 6 (p64 [0xb08400000,0x84d4400800020,0x2008d260b2777,0x251b23f6ef47e8cf,0x6222e0120ce8c40,0x84d440610,0x8020080269e63118,0x191dc914590fc90c,0x6a87d90668870000,0x91a7a6e84,0x76e64001e,0x4000040119e0b,0x176aecde0a89782,0x7dde098b7e23e451,0x442948421084277a,0xf05cf90849584290,0x8429088224ac2108,0x441125a85a280844,0x234d24b50b450238,0x8f06d2445043c3b4,0x115b4fb74f675cd,0x51e1bcd6324c1ee1,0x42021084210b0420,0xa1010a421084410a,0x1010842208921404,0x2211a59242811869,0x24281242b6a2dea0,0x7eb9a3124dde6b19,0x260c688429404210,0x84ef484142021484,0x2108822485010842,0x2085090844242b24,0x850238921409215b,0x4fb74f67502f461d,0xe1bcd1960be4c19f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))) (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (cs c104))))) (appendSafe (appendSafe (appendSafe (cs c112) (appendSafe (cs c120) (cs c128))) (appendSafe (appendSafe (cs c136) (cs c144)) (appendSafe (cs c152) (cs c160)))) (appendSafe (appendSafe (cs c168) (appendSafe (cs c176) (cs c184))) (appendSafe (appendSafe (cs c192) (cs c200)) (appendSafe (cs c208) (cs c216))))))
end Cp9u3d2
namespace Cp9u3d1
def R := chunk book p9u3d1 p9u3d2 222 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d1 i n := chunkSafe Cp9u3d2.safe ok
theorem c0 : R 0 8 (p64 [0x94a4,0x76e43665238a7046,0xbe86ae869c900c8e,0xdc8edca47165a968,0xedc8f5c8edc8ed9c,0x549b23b7a43723b6,0x7171a3ae347476e4,0x7aceb9e7d1db91eb,0xd1db38a8a4679ed4,0xe67653988562a734,0x1080126419a32ced,0x8c948231c628c318,0x22fd169db3b62f4e,0xda1b3b686ced8bb4,0x9a9050d8b916e86c,0xed8b516686ceda1b,0x49bc4c7c3ffce211,0x43a07d0b8b160e8c,0xa52948edc8579c53,0x822b742af42a6480,0x6523b723b723b671,0x65a968edc8f5c8ed,0xc8ed9c596a5a3b72,0x3d671526e120e90d,0x9d714e75cf39c348,0x323d67dc529c5453,0x4a2733b29cf8c54f,0xd284a428c509db1,0x3e9044e89b13225c,0x4aa2d3b676c49891,0x3b686ceda1b3b693,0x4eda1b3b686ced88,0xf11aa4ced88b49a2,0x26891c439d910bc0,0xda78694a3072f020,0xf070707070904e08,0x813861fce187d382,0xa9cf99c155383e67,0xcc3d9c13d675cf99,0xc34827ccf5e3183d,0x783d675f070cede0,0xf5e0f5e1209c33ce,0x1e4e19dbc2533ae1,0xdcf38753ce1ccf98,0x710de7b4e8a0f62a,0x8458a86d3a2744b1,0x358693d619cf586,0x50c61842fa910ba7,0xacf585b3d67ad149,0xeb5267acf59eb452,0x7aced9eb4521642b,0x9db482154299cd52,0xa735099cd43a784f,0x9d544a74583d214,0x4279d709a75c259e,0x709211cfb8450861,0x41f83d3860eceb9,0xd707275ceb8373ae,0x7dd149d73d67dced,0x9d73d675ceb9f73a,0xe7dd149d73d67dce,0xd9d73d67dcf39f74,0x5275c1a8330627dc,0xed82f05a75c159e7,0x5279c139e704a79,0xc11b18c3f20840fd,0x28744ea99301d036,0x7ac0c9eb02e94c0a,0x81302203cf59eb01,0xa7acf580b3d676cf,0x59eb3d68a4f59db3,0xd68a5299db01201c,0x2803624561f9002,0x85e943a28958c1cb]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x4210850118,0x316046048a2fe410,0x8581405016058208,0x8214050160582088,0x271c971cf21c371c,0xf21c5386e713d23a,0x75c709d717275cbe,0x9d714e79c2c9d706,0xa3da5ecbce103e0b,0xb9cf2ea5cce1971c,0x60b7e305b7070f18,0xc1c3c1c3c1cf39e7,0x3ce793b2363dc6f8,0xd116e5acb48790ae,0xcc188c308421084,0x21167728921165c1,0x6310b021084437e4,0x90a021084e112428,0x858738e79242861,0xbb1826e45ceb8d,0xd3ae2d4eb88f3ae1,0xdcf38293ae584745,0xc57dca729d052077,0x28aeb946fd480dc6,0xfcdfc15037ea71bf,0x739d0741ce739d07,0x1cf739ce39eec609,0xa9151ea36cf38b33,0xce234f395b3ce1d4,0xf38271d691599157,0x924f9155924f9153,0x38a7ace095129e53,0x7452ca4947948a2c,0xa47165a968a1c8a0,0xca47165a968edc89,0xf9c5c689e93bd1db,0x913926e4d4e1a412,0x664c644bc9692b38,0xa4a5876467f2940d,0xe7358c27849e93c9,0x3a4f49e49527a6f4,0x9e48c90a4f49ebd5,0x27a6f49ed9c8faf5,0x3d69bc8e91b6ce46,0x48b9153b644c8890,0xf21a7b5429ed4c74,0x48e7b54ab122b183,0xaf22172213294a47,0x1483905d103d1019,0xff91db91db3d63f,0x647ae476ce28fb91,0xebd21b91db948e2c,0xb52d1db4363e647a,0xce29f3d1d71efa3b,0x723d675c7ae8edc9,0x29e8ed9c5452c3da,0x9cf89cc439d139ac,0x613f1eb1e67ac789,0xeb1de3b4758e91ce,0x394f59eb3d67ad0d,0x9eb43638cf59eb3d,0x68a4708df3b676c6,0xe8db4367ad0da4d3,0xb2a14ec9ff3b2765,0x7a133f27e58c1e3]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x1004010040160,0x4052040000420000,0x1e1080080000008,0x2000021207,0x12a46c6455643ce4,0x366427ce086709a0,0x645f010040100401,0x601c7148460c0000,0x108001e10800800,0x1000040040000080,0x846044a91af91,0x5390f190c990af38,0x21942581719201c7,0x82a7040071e08041,0x40071d473cc81c,0x724000000038e72,0x44632e00780001cb,0x7840000071c071c,0x4001c701c7128ba8,0x8b3a8ae9c135a704,0xa79071de704639c1,0x13a7044084902a48,0xe72cd5f8e39a9f1c,0x7f1a734a71cd19c9,0x38fe38fe37a664ca,0x9cbf18f38e72f072,0xce39c7c1c737a5fc,0xb99a133e544a6905,0x1da35c628ad13611,0xc098e50842108421,0x1bd21c1908521084,0x2208921404210882,0x2485010884386490,0xa12402e712423932,0x33ba297a1d7a187a,0x13270c319f708ba3,0x3635c280a0280a02,0x808c1a8e59903884,0x210844319932e654,0x870642118d108822,0x8e5884411302228,0x981171528c999129,0x251c818e91aa3045,0x58970fe184218411,0xe984210842de31f2,0x31b081c781c38421,0x684a0806c71e582d,0xf8406514939db316,0x76c7e9db126aa42d,0x83901a29e0800000,0x3960b0202200,0x1600010808000000,0xb0216402200000b,0x2163122216d11bf,0x148861ce292538a3,0xece28bd38a244f98,0x7b38a6141b80b1d1]) = true := by decide +kernel
theorem c24 : R 24 2 (p64 [0x210,0xe39c9346,0x2100100001000800,0x8021040208021037,0x60b00e39c74d6290,0x8e49b936e0000020,0x2117b13a45664,0x42e46d64336428f0,0x1ac2881d1ef04010,0x401005810148100,0x42000000001c9108,0x80000008000000,0x2000021179115f91,0xb39157910990cb90,0xa11061a42781b188]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24)))
end Cp9u3d1
namespace Cp9u3d0
def R := chunk book p9u3d0 p9u3d1 26 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p9u3d0 i n := chunkSafe Cp9u3d1.safe ok
theorem c0 : R 0 1 (p64 [0x330,0xc4630bc630b4cb0a,0xc2909c2518c6308c,0x6318c2118c5318c6,0x318ca118c5318ca1,0x32c5307c1d06c190,0x5c1504c1103c0d02,0xc0901c0500c011c2]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p9u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp9u3d0
theorem close9u3 : ¬Possible full target (MorningSuffix.rootState 9 3) := Cp9u3d0.safe 0 _ (by decide +kernel)
namespace Cp10u2d8
def R := chunk book p10u2d8 (fun _ => none) 0 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d8 i n := chunkSafe noNext ok
theorem c0 : R 0 1 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d8 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d8
namespace Cp10u2d7
def R := chunk book p10u2d7 p10u2d8 1 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d7 i n := chunkSafe Cp10u2d8.safe ok
theorem c0 : R 0 7 (p64 [0x1002b5600,0xf135601ed580500,0x2014348803c6900a]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d7
namespace Cp10u2d6
def R := chunk book p10u2d6 p10u2d7 7 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d6 i n := chunkSafe Cp10u2d7.safe ok
theorem c0 : R 0 8 (p64 [0x4110801400100020,0x7803a807a075200,0xa000800f410401e3,0xa9003c84218c401e]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x18e6c2044d02d29,0xf8c609a046800c85,0x45c08c0329c06004,0xc05a42900101945c,0x101410e201e4005]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0xc41d4050c820e,0xa801e21082118804,0x642108800408c800,0xa410052080144005]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x1842018064c6014,0xc601e00e201e0005,0x28100008003c4,0x1d403c842104601e]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x10,0x200805812442017,0x40258165380c0398,0xb409100e0320215,0x8b80f10a0080a00,0x7100f0180280000a]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x10,0x41007800d2140648,0x500a034c96102268,0x1681a4200a016398,0x9ac2040b4a7e09ac,0x601190a420068023]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x1,0x200284600a410801,0xe030052084100a00,0x14820803c0000a]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x84211806403a80,0x7a075200a007500f,0x40ea401410840218,0x78c8b807a2e400f]) = true := by decide +kernel
theorem c64 : R 64 7 (p64 [0x7540079083a80a1,0x9041d50802320000,0xc884210840381,0x42075200a107500f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (appendSafe (cs c56) (cs c64)))))
end Cp10u2d6
namespace Cp10u2d5
def R := chunk book p10u2d5 p10u2d6 71 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d5 i n := chunkSafe Cp10u2d6.safe ok
theorem c0 : R 0 8 (p64 [0x4210a4214840,0x169803420f520140,0x68200a108422884,0x510806484210a520,0x152108041421062,0x20014290803c108c,0x211100080006e842,0x10a0208a02108041]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x2c090204,0x181900c00200701,0x4860370108420099,0x114431097210169,0x84110a419484200,0x142108d02f9086d1,0x1044688a42088220,0xc8314a84681f4000,0x11084011a1083208,0x8401421082208821,0x1045294a4210805f]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x421044110441,0x10441294a502d000,0x420004200b40842,0x82190846908046,0x210800104321084,0x2080003c4021014,0x7881060230000,0xb00007000f500811,0x8004800501ea4032]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0xd00000020000201,0x18822cd8c616b403,0x2021600145200294,0x8321753180a00ba8,0x8078811a84440140,0x3c789e2a0294a02d]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x8419063208802,0xd0080d108c010846,0x10208000000c0023,0x18c0460000,0xc002d000001,0x8c0100406980605,0x1000010802300c0,0x6e0000080200802d]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x450a410078,0x8203d8c404b5a01b,0x9084119057a18a5f,0x505aa280b45981e0,0x214a22940782108,0x461111523094ba98,0x433417d084190440,0x1190843088829d0c,0x516280051405f000]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x98907880f1ea24,0x1e203c451084200f,0x29488a94a5294ba8,0x1e11442108402312,0x4201431ea2400c8,0xf000c831811037]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x842114401104201b,0xa84200f11e223088,0x46a51ea78a8ca50,0x148041121601e411,0x807a80f117530268,0x28140975120f1023]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x7527e318,0x66b00c81f074c631,0x8c0c95ea2d54c531,0x466839a01b411080,0x20804191a4210e28,0x32036049d4a06417,0x54104842108a210,0x84032213442108a2,0x10842020908e2910,0x4410152108404b42,0x10a4210a4210803c]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x108419040,0x9005a2208420191,0x1042100c88821084,0x3c2110421084202,0xd411024204802807,0xc1b3cd01619ac03c]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x1087150,0x8320413902542014,0x11404a401e00000,0x8030168000029,0x11a821037421084,0x288a4016a1082214,0x452100648438a841,0x9020850822908055]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x1084,0x20c811904401b95e,0x6310803c82bd0641,0x8c82200dd0831906,0x32088401bb2e6310,0x87a81420cf199063,0x2087aa01050cbbc6,0x6418c82200f0c651,0x940aa10840526046]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x2108220c822,0xb42f318843d40a,0x106320c1699043d5,0x82421084019405,0xe16a0c83208803c3,0x1886521084056603,0xc42088320804016a,0x8c8320c631806037]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x4210641,0x9064100c901998c4,0x21ea05a8420c8200,0xf2033420c8201418,0xc632908420310372,0x13442108a2108403,0xc00100000803016a,0x108420c832088037]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x28c8020c6318c6,0x37420c831904401,0x6800000001a99440,0x28105082cd08015e,0x400350190441101,0x4832852031421015,0xa101726414a63194,0x63181742101482d1,0x8c62100643331884,0x1e0010601006028]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x21046,0x406a86297d41e68a,0x2a8842310af2508,0xc518e42d41550842,0xc82011a8004200c,0xb81428c832111400,0xc6318cf182821044,0x1904401429480cd0,0x8885e064a320c844,0x433318c1698c6055]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x51906,0x42226318c6319e30,0x50216673b3946016,0x90459b18ce500b50,0x84190401e4210641,0x100462108c0215e4,0x2d48c518e4a02d10,0x84103a82cd0c62fa,0x8e2280b44208c641,0x5e8629882d514055]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x111445,0x4a52880529750464,0x2106410079084190,0x44011a108320803c,0x8420c822008d0841,0x90401e4210641100,0x468419063208802d]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x29083d4c,0x61180b4422084210,0x80a0481084201e52,0x10601452106308c0,0x4600063d50028a52,0x22a5294052975041]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x108419044011,0xa880210065443080,0x42011a9085d40644,0x811e224011890212,0x6548321753180a,0x14832013318c6032]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x211803cf1100,0x7a0a611e203c7899,0x40282100c0280300,0x518015084190401e]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x2008028,0x201101430800001,0x6301e003c320c43,0x18078f500a108882,0xec02100001790040,0x2a88444132010802,0xb08000200805f000]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x2160100a,0x216000f12ea1da0a,0x4605d4393c408c0,0x1d86e7881180f100,0xa0800000390dcc0,0x640000000000002d]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x4a5194223,0xc4a3194629414084,0x3c4c78811a9423d5,0x4a528a5528104478,0x9146294422000f08,0xa120840280a14421,0x101f800a03202941,0xe800a02842c02014]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x1,0xb00a00975115050,0x16800002ea00086,0x3c410400008a000,0x82001e2082031e20,0x2820000200862098,0xdcc25007884600f]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x4018402840,0x8a09876002d218f,0x5014029021872046,0x20410dc08c8a11,0x100501180000010b,0x1014000002162023]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x109a210805108,0x4310972101680600,0xa108060141280284,0x2400780482a16042,0xc00647aa228100f0,0x9113c40611e20037]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x145270009f5,0x8e45032c402aa10,0x27812727d00f0008,0x41105d904d609644,0x2105da10154004f6,0x58000000000047,0x5c17d0248104417,0x6801008f2008438a,0xd2248047402a050,0x2108461188d79184,0xe298433417c42209,0x4100a417664690,0x842105d839808421,0x80210c425c8404b]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0xba000ae2d81,0x40b2207c5138d880,0x99ac04b203a93f18,0xc335806e2c904421,0x42a89027a0e3631,0x80a0cd07d14c424,0x9f8c630cd03c2105,0x915c9fe318668208,0xaa2998c6309a57a8,0xb5519aa62980dc20,0x210044c88c288,0x9e014f60d804907d]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x8035064,0x18041845f4210805,0xa008842108046042,0x88010c84200dc08,0x411002191a421080,0x4602101080c81042,0x1006502ea0884208,0x8401164210805a16,0x45d52501619ac03c]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0x42180,0x2188348ce0780421,0xa21908401930c05,0x214a5114a5291a42,0x140b40213442108a,0x210c425c84055000,0x80000c06e00,0x4019010,0x84110a2190842010,0x400010c419463032]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0x264400001400,0xf00000000000008,0x8c140400014a301,0x193e000148029006,0x4000000000000191,0xa502300400008000,0xc0644f880040148,0x2d0000000008028]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0x18000210620ce31,0x81e086d0080348c2,0x60373006b420c419,0xc5f03c0210842886,0x421006e210148400,0xa02d120481b46b4,0xc6318c6318a506,0x4021044008642108,0x3c0214042084028]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x84200432,0x10803202108510c8,0x4200c80842004321,0x8401b8108428864,0x2100640421002190,0x84200dd480000500,0x84200821908401b8,0x8000080348ca6037]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0x942300a01,0x4800f129465088f1,0x28c0328c5282a886,0xf328447894a200ca,0x314a0b4210846118,0x8d79184e29843341,0x7c08420043210803,0x200dac1bd871b00c,0x8821ad8c61c74032]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0x1c,0x507a808046a5010c,0xb80f2806418a540e,0x601c406018cf1832,0x2108410023a10148,0x1e21084088822108,0x4210804b02027014,0x40081280c884600f]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x421,0x83208802d021044,0x1044200c8004000,0x200000324210832,0x880284208832088,0x401680c7a80a20f5,0x1006473018f501e]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0x28081f47,0xb005e064a4180603,0x503c8ee031846305,0xa606942104410045,0x21084210840560be,0x421b444688f410c8,0x411041d4c82ed084,0x6901188411064110,0x202d021044010442,0xc908220c822100,0x5a0000002000002d]) = true := by decide +kernel
theorem c304 : R 304 8 (p64 [0x210,0x84208a2290842108,0x40620b4421b45da3,0x4441148411041fcc,0x82ed0842021c0842,0x10a410884200f108,0x420c8221005a0000,0x7d00065000f50023,0x7b00c603d48064,0xf2000c203d400,0x7801dc02f9ea402d]) = true := by decide +kernel
theorem c312 : R 312 8 (p64 [0x421085990802bc04,0x10e020882210a26,0x91441fc8420ea168,0x4210842190822082,0x210a2582d1880140,0x1028003480f50,0x23008300ce83d48,0x6480220520c0198,0xdc040980401ea0,0x5a8205083208802d]) = true := by decide +kernel
theorem c320 : R 320 8 (p64 [0x210da012220,0x1004010e60a021ad,0x110207102d009110,0x40a3e81699114106,0x3d8140048882051e,0x40b4c88a0831dc0a,0x3000000004000,0xd4c605a000000,0x8732000f000601,0x3200188f2644608c]) = true := by decide +kernel
theorem c328 : R 328 8 (p64 [0x21083008,0x8028021080008840,0x169806300c2da108,0x301e0000308af116,0xa2a098a31c155084,0x208821102ba0c8d2,0x108d2100d2210853,0x21664a118c2ac9c0,0x55108c6215e4a118,0xa610b5050108c421,0xc9423146390f3050]) = true := by decide +kernel
theorem c336 : R 336 8 (p64 [0xf501e22c06,0x10f502802106411,0x46a0210028a320,0xc84448b318c4498c,0x6302d21044810640,0x10803751900418c6,0x3180003c30084014]) = true := by decide +kernel
theorem c344 : R 344 8 (p64 [0x48108,0x4201e40842100c89,0x21080654a11eaa5,0x29452a940824688f,0x55294a2954052812,0xd112086f10800234,0xf0c25007984a00f]) = true := by decide +kernel
theorem c352 : R 352 8 (p64 [0xf100040,0x50001e2041808c00,0x3c4000080a007881,0x601e3c4028f1020,0x50f100a3c408014]) = true := by decide +kernel
theorem c360 : R 360 8 (p64 [0x51e,0x263c4079422200a0,0x1e50886009005016,0x8942100025114064,0x240042100f000000,0xf10004064011e20,0x41808c0801e2001e]) = true := by decide +kernel
theorem c368 : R 368 1 0x1087898f1023 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (appendSafe (cs c96) (cs c104))) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))) (appendSafe (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))) (appendSafe (cs c160) (appendSafe (cs c168) (cs c176)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c184) (appendSafe (cs c192) (cs c200))) (appendSafe (cs c208) (appendSafe (cs c216) (cs c224)))) (appendSafe (appendSafe (cs c232) (appendSafe (cs c240) (cs c248))) (appendSafe (cs c256) (appendSafe (cs c264) (cs c272))))) (appendSafe (appendSafe (appendSafe (cs c280) (appendSafe (cs c288) (cs c296))) (appendSafe (cs c304) (appendSafe (cs c312) (cs c320)))) (appendSafe (appendSafe (cs c328) (appendSafe (cs c336) (cs c344))) (appendSafe (cs c352) (appendSafe (cs c360) (cs c368)))))))
end Cp10u2d5
namespace Cp10u2d4
def R := chunk book p10u2d4 p10u2d5 369 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d4 i n := chunkSafe Cp10u2d5.safe ok
theorem c0 : R 0 8 (p64 [0x6,0x10000118000019,0x4000000108020080,0x828400400a20460,0x80000020cbe40,0x4210040303a0,0x100020000000419,0x7c8000108021001e,0x318c1246318c8321,0xc63210671946318c,0xbe4c6318c6002130,0x84297ca0cbe50641,0x97ca1c6331741906,0x6214861e65194c5c,0xc632f95f265f260f,0x9318c8328c841800,0xa0ce318c6318c607,0x4100425088cb4483,0x11084000882070]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x21148220c01,0xc8220031088405c2,0x108441802a0800d0,0x4211c4430b2208b9,0xd4a41173a98ba904,0x4218586c8842132d,0x3084810842202618,0xc6420ca32106439c,0x6318c605f018c642,0xc031908439ca318,0xc63197c98cbe4c63,0x4e8802040c24084,0x21104204b3190641,0x948320c8738c0318,0xc6078c4318208421,0x842008423080210,0x8021184610046082]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x842108,0x2210c250e4208642,0xc03d083210e4009,0x421080ad21084418,0x7a088210882208c,0x2d045cea5208b9d4,0xa41108616186ddc4,0x2109c66be8439c09,0x350e72805a1cc5,0x39ca739c6719ce72,0x4b9ce704f08421,0x84440092084b9d7,0x3884611173884270,0x8825ce6318c17c64,0x1104110442019190,0x6418ca41906339c6,0x318c63181a4c6320,0xca41803990690663,0x38c015c6318c608a]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x10,0x8820884208842090,0x4410822101a44241,0x8088802108420084,0x2008441080200419,0x90632146418c8721,0xc6718c6318c6303c,0x18c60015428c8319,0xe419c6318c8418c,0x6304418c83190a32,0xc6471060166318c,0x6318c0fc63000aa0,0xca320c643906718c,0x6321063180998c13,0xa5194a339ce728c,0x631808a8ca5294a5,0x294110631906321c,0x64190e438ce318c6,0xe6318c6300109d]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x210822089212,0x822484491044408,0x40e641108832f920,0x88bac841117588c4,0x11175880210827c8,0x4111065f24111759,0x445d62310445d62,0x22e7308414a63190,0x6419c6519c6032e3,0x18c01cc633e1318c,0x65f263057210a5f2,0x8320cbe5065f2871,0x8c8320ca3298baf9,0x2e6531732f932f9,0x3197c997caf910b1,0x2eb1084641175884,0xb8c421110c3c0c81,0x720842308825de43,0x520bc412ef0f42,0x84451882220c064,0x88208441100188c6,0x2108b9c27842108c,0x82084b8c421110c3,0xd7c8172084270882,0x5de43104bbc820ce]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x800,0x270001e,0x10250001e0000002,0xed0080ddc41ac000,0xbb4007c00f0000,0x1d003c00000000,0x8c40840005800,0x1000687101f32802,0x204001600430000,0x20804600017ba1,0x487394070003a873,0x94a40177a9c05dee,0x539c67194e62ee72,0xda9ce5398bb94e,0xdd05800b0000410,0x160017780001100d,0x82cbbc0040000101,0x77890024348405de,0x202044401b1,0x8421004bbc4208a]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x10852f94,0x197ca3464197ca34,0xa3198ba1959900bc,0xcc5d0cad4c5cccac,0xc65317531732f932,0xf932f932f9146119,0x6320464190e439c,0x6718c632f9318c63,0x18c65f214e2318c0,0x5a8119064390a33,0x8c63197c9908318c,0x6318cbe42dc46300,0x16a0c2320c872146,0x718c632f93210631,0x8c60566318148638,0x8c6418c2520ce538,0xc63197c9908318c6,0x3317093121084208,0x812e740904321065,0xf284194861e87200,0xda1084210861e1ae,0x641846720cbe4823,0x2e71188232eb718c,0x3c8232eb310c430,0x830c44311065f242,0x88b9c4420884066]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x401025f6271,0x6260a2e09c59980e,0xe211100bc4010840,0x1084010840208400,0x790000000000f084,0x40000004004000,0xa400004265a250,0x5a98021100010900,0x40042232d2094206,0xf040000400000016,0x8856000000008000,0x1797580005442,0x5d64306883c00780,0x19005da0000001,0x2015801600040078,0x25ce01180986618,0xc041940420c0a500,0x84601802318099,0x8224c6320c832046,0x420c8738c6738c63,0x197c98cc5cc63011,0x318c662e632f90e6]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x8421084b9c8420,0x8429084421042110,0x44111c412100cc2c,0x44d65acb842109c2,0x211ce65a0ba21080,0x6001405064288bcd,0x8c5ffca2f70496b2,0xd65c20180e7088e7,0x381882e880bdc054,0xc63194241946120c,0xcad0d94403080631,0x8c608e6cad15ce73,0x84e70944739ce05c]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x3,0x28c03000a5014a50,0x14a5280a503c0006,0x51806072a06ea529,0x4a5294a06b5e6007,0x2a521c0400008665,0xe6602a083281ba80,0xa41900d400000c60,0x8531940541065280,0xa41900018c0018c0,0xe663290652948320,0xc637812dafb5f6be,0xe701ce7031739c48,0x11c0da26b2d65c27,0x84e1108e732d05d]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x1e108008000000,0x8008000020000109,0x968941606100c610,0x401014a65a25014,0xa065718403000a02,0x8700c6303b028000,0x2944502880c63000,0xa500c05284204b01,0x8c6529501080c908,0x420844188a300884,0x21067a665eee5fe6,0xe19fa997b85798c6,0x520ca320ccad0201,0xbc201bc6118c6083]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x210,0x8010c8420cbeccc7,0x3053331350cc0804,0x2106410cc0ccc730,0x53309350cc06c000,0xc0014300066ee002,0x4018c66ee00000a5,0x8408e0318c00294,0x29421023080000,0xa00000000007842,0x20000004000000,0x8000084cb44a0ab]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x10260e272e260a,0x2e0a8672e0ee2631,0x8c268bed80686631,0x8e368bed80688421,0x85210407a832fb3,0x318c14cc24d43302,0x2d00f48c1d8c6309,0xa3011100f48c6318,0xc268c1c1110607aa,0x3290c3cca632f731,0xcc738d751cbdc230,0x80204c1c4c,0x13051331150cc076]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x8025000,0x2108401049108401,0x471094201140129,0x414e000000400084,0x822898260b82a19,0x80e8002008020410,0xc4c13051337150cc,0x711082288420862,0x10946118025de210,0x410440103f30806,0x305c810840086421,0x65f66639829b86a,0x1980f40000000108,0x4137b1305c1304c8,0x50c07542006203d6,0xec633946026a106,0x2318c6331a307043]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x881144,0x211401088400881,0x354001202510813a,0x4000440862010802,0x42228002404a21,0x20c42108c230802,0x8221004030802f0,0x3788413442108461,0x40fc4200842018,0x4017822442508823,0x8025de210040308,0x630378000001004,0x983898260a2e0a8,0x6603808021000210,0x21284010802503,0x2080200042008258,0x42508021004a06f]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x6b2d65c40180e71,0x1ce739c0c4188825,0xee144080c6328ca6,0x2e641946320ccad0,0xd94ce318c6318c13,0xc291b2b45739c473,0x88a739ce702ba828,0xa8ca328c13d46719,0x95a9ce329ca5294a,0x5298ba94b9d4a62e,0xa0d3108401049108,0x401004a100502281,0xa842008238842008,0x421004a100501081,0xd000128400084010,0x142010422008a06e]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x18c0319005,0x18c8332b419c6318,0xc63182a842084210,0x8443055208425ce2,0x138441084a1104a5,0x1173894a0b742108,0x511480a6832fb331,0xcc14c01cd4330219,0x8420c82197d998e,0x60a69066a1980e28,0x420c440532210832,0xfb331cc14c014d43,0x3022c00300044053,0x4c1304c6c400c,0x5432fb0863080420,0x88cb482210445108,0xb66318c8518c841,0x9c6318c6318c6069]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x5290465ec6,0x31c6d17b82483d0b,0xaa511416d0a52144,0xae80b2c0dcc731c,0xc73097502c484211,0x4220572110da50c4,0x3097310c850c0860,0x8000022057009,0x8260984898264286,0xd21166318c8518c8,0x419c6318c6318c65,0xd60e800000030000,0x4a5f200000202,0x81bc04000c410084,0x1008221044008840,0x6e42106410cc0ccc,0x73053309350cc06c]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x21085208041981,0x998e60a66126a198,0xec411197928475a,0x461266064602f299,0x7b71028461098386,0x304f405d429040c2,0xc63556134602ca01,0xe9183b18c6134602,0x22108310880b6a33,0x3331cc6ccc24d43,0x3020430800060e60,0xb2e3390e705f05e2,0x202d8000132f1304,0xc6c4c24543303078]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x25,0x84465e466646124,0xd6e6064603721c8,0x220c841101ad0421,0x173a100cca534552,0x94a6b2c0dcc74e77,0x309706973020c4a1,0x84465e461246103,0x3b9819180da42108,0x86b21a504410840c,0xe872088221c82208,0xe739c8066d8430c0,0x6100801103290446,0x5a4108042119683d,0xa10832086606663a,0x2a99849a86603621,0x842904220cc0ccc,0x73053309350cc07b]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x739b2b59721,0xca719ce90ee70100,0x719ce7383c84a884,0x210841ec8d7c3c90,0x4212e71404411042,0x1104461627381891,0x7389c20e300001dd,0x4dddb891bb822890,0xa0eac6aad1e8c602,0x2090d1439b1aaf28,0xc602208421180a51,0x18191846124a3984,0x6038003a87323838,0x9837b59706d05b42,0x10a420883303331c,0xd54cc24cc84cc07c]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x10842288422181a,0x188102e62190a180,0xec8421082210c250,0xe420887d26420c20,0x50872004a1084203,0xf85f1084220c2050,0x4410844110461645,0xcec2d4a41173a948,0x52185b0b0cf10842,0x108880fe41097788,0xc222e76162110441,0x2e73188b9c461064,0xa108520884198199,0x8e60a66126a1980e,0xce11082210422114,0x4207d05142106220,0x8660666398d99849,0xa866038908d64845,0x108410084207b057]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x6000,0x832006018c23097,0xc41184a98c631,0x8c2018c612617842,0x1084209121084220,0x45a18868ec6aa864,0x28604b10845108a2,0x2181a188612e6219,0xa180ec4210823c8,0x4221bda188e31886,0x428603b108422884,0x43034309431cc432,0x14301c448a847a94,0xa529423444b03730,0x9731cc7321730261,0x811604018180c84,0x19bda102250442f7,0x4208810e84390215,0x8421020c3908421,0x8a228815d0da50c,0x43097310c850c086]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x844,0x80420884208826c,0x822088406a421062,0x208660666398d998,0x49a866038a108520,0x88420cc0ccc73053,0xf350cc07b31906,0x321c6418c8332b32,0x106718c6318c6318,0xc6309d0ac1084210,0x88613a41084b9c42,0x2088212ed110445c,0x625288b9c4a10669,0x881108221044136,0x4110c42104c83808,0x42232f2309232123,0x10c0c8c063029423,0x40000002132f1309,0x1304c1321730308c]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x84214452,0xc2a4cc730533473,0x50cc0714210a2290,0x65f666398299849a,0x866038a94a5294a5,0x294a5202da853b03,0x733b731cc25d4730,0x294c65f663018180,0xc01520518ca5f661,0x4e641995a02c99c6,0x14a6318c28cc6318,0xc28441042000826e,0xe052c1d8c178ca30,0xbc0000183b9ce33,0x84f82190c2210441,0x108222884232d05b]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x18,0xc431064a0ca320c8,0x3390e418cc318c63,0x18c12467f6fec065,0xd3518ca85265190,0x61a28338c33cc631,0x8c617218033465a0,0xcc192641863a0c31,0x5464190640a37204,0x399c67186198c60d,0x5318ca520ca60ea3,0x2106419c6303298c,0xa328ca60e8519066,0x56641850a0ce305f,0x318c63182a4cc0d8,0x198ca1826518ca60,0xea320c2fd0617a61,0x7663185c98c60c61,0x6e2d506166834d34,0x198c1cc2c4579906,0x41902b44fa04199a,0x2985598c6319860f,0xc4210a2294833033,0x31cc3309350cc070]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0xc3cc78,0x98ca1de651946419,0x95a0c38cc364c630,0xc7318c61da182a03,0x302803ac0e529cc,0x1d42254e50d7318c,0x61d2a50e75294315,0x4a52942c43bc0032,0x80060ebdd4a15e09,0x2633033018198c05,0xda6518c05da65190,0x61ca61be63186898,0xc63185f86d018180,0xc1d4a1ca8419c2f,0x4165c81ba8606870,0xe33398a3386ba9ce,0x7204399c6739c810,0xa6719c1926606c0c,0xc01c20518ca80265,0x19061be8318c33cc,0x6318c2ec2ec6eb18,0x1986da0c830d9418,0x6ba8c8320c814ae4,0xd5338ce318c60ca]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x840c8a202440ff,0x2208a5208820fd52,0x846a94840e9606c6,0x31e88116134a075b,0x183b19ca300a4c63,0x190a318c8320ce31,0x8c631819003e479a,0x94e4186ea1b2b866,0x8b706a3287b99463,0x287899464197ba1b,0x28dd30fb318c32cc,0x6318c2d4318c3e47,0xb814632877994641,0x995a0ce30db3187a,0x98c63185985d8000,0x600000000000,0x4450c900000201,0x412401d600000000,0x54997caed001b48,0x280384000014,0x325fda94a50c10e5]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x842,0x1088220882204a43,0x34310c731b43094,0x50250c6529084208,0xa981b98a62984aa,0x8a603d98ca421081,0xfea1d6e636a629a3,0xaa8a603e18c611e8,0x421040d4c1d8bfd4,0xc571545302050842,0x8842105330333097,0x31b330d43301f108,0x4288420fd3303351,0xcc6ccc33093301f1,0x84188a410841504,0x20fd3303331cc6cc,0xc330935028108420,0x8a2290a420cbeccc,0x733b3309350cc08a]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x8420869085a0,0xcc1ccc6305370d43,0x301dd042c8c1d8c6,0x728c03e421064114,0x66066639866126a1,0x980d68420c821981,0x998e60a668e6a198,0xd88420c82197d99,0xc5b8b60a66126a19,0xc583f18ca3297da0,0xca320ccad0671884,0x98c620e6318c3b42,0x94842110422181a1,0x88612e6368a2180e,0x24210882090c0d0c,0x451cc6d0c250c071]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0x108419043307331,0x8c14dc350cc06642,0x1064114660666398,0x66126a1980d68420,0xc821981998e60a66,0x8e6a1980d8631946,0x510f4194641995a1,0xb299c622a6318c44,0xcc63188885d18c42,0x3491e6c6aace5180,0x9c8420c8234930f1,0x3318c370d43301ad,0x8320861de663182,0x99a39a866033a106,0x411a4a0c43cce2dc,0x5b05370d4338b083]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0x319003180a320c6,0x43906718c6318c63,0x18c10e63108a1f2c,0x6aac68f460272108,0x3208d24c3dccc630,0xcd1cd43301c48421,0x1442110da50c4347,0x7310c850c076318c,0x2aa320c6439067,0x18c6318c6303ca10,0x8320866066639866,0x126a1980cc8420c8,0x21981998e60a6612,0x6a1980d86300c802,0x8c8332b419c62326,0x30f5318c63117095]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0xc6,0x329084202da981b9,0x8da98a612aa29810,0x242108a210842218,0x1a188612e6aa8642,0x86043294d254a529,0x4d9581b98e242e9c,0xee612e6044108451,0x8a22181a188612e,0x62190a180ecd25a4,0xa94a5365606e6388,0xfb98e612e603f210,0x8320865f66639829,0x9a39a86603621083,0x20865f66639829b8,0x6a1980cc6018c802,0x8c8332b438c3ecc6,0x311d318c6311b095]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x421084b9c4e,0x108425c421104410,0x84212a21083bb031,0x104172e038ca328c,0xc0c000104a256a52,0x94a5080a5289384f,0x9738842108861f6,0x410844b4420eec0c,0x44108441104a5294,0x17ce038ca328cfec,0xa12895a9405294a,0x528405294cb428c4,0x2108422187a90421,0x97109bb8882132d,0x1297c88825294a0b,0xe310ca3188250632,0x94a5114a5094a9a,0x2a084729c6519466,0x66512951275294a,0x532d5294a5294a50,0x54a892a8ca328c3b,0x5466ee6126a6bedd,0xcca246a5294a52a6,0x9a94b9d4a9a2a0eb]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0x1ca019,0x46018399944e544c,0xd4a52944c54a5294,0xa5294a65a172226e,0x211395290e42038a,0x14cc4dd8b9844d4,0x4a31944ccca328c8,0xe28318c6318280c,0xddd9688ca5cea319,0x44c4ca328c80de83,0x18c6318c14a66eec,0xb4c6512f328c6531,0x751946406d418c63,0x18c60a5000821089,0x2814980c0c0600d3,0x28c65307328c833,0x2b419c61f663187a,0x98c63187686a01c6,0xcc0c041129043]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0x8419045198,0x1998e619849a8660,0x332848232f213b23,0x8c25cc0c8c06342,0xc821869998e60a6,0x68e6a1980ce84208,0x82294442108332f3,0x2f7753b338d33f53,0x2f70a16319ca3076,0x14800600084dccd,0x640613776ee0bc00,0xca300cd640626e,0xa0caa5294a65aa52,0x94a5080a5299685f,0x3800328c03075028,0x4a26a05294cb54a5,0x294a1014a512f0b3]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x42232f2309250,0x8c6d0c0c8c05e210,0x4865e8a2181998da,0x184a180c60110828,0x99789848982,0x6362a21818411081,0x6c844090865e8606,0x86298da184a28104,0x220fd009978a8260,0x98d8984a18183708,0x42138421084e1104,0x2109b11080d46208,0x4420884108825094,0xa0a1088cbc84f48,0xeb48c25cc0c8c069]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0xe1,0x82010441088221,0x81f416d08418882,0x1981998e63666126,0xa1980e2413592094,0x4208042103d82939,0xcd95acb90e538ce7,0x48770808038c6708,0xce707909f318c642,0x8c6420ce118c6318,0xc23188bac1f8820a,0x202a630946531732,0xa319066568119c,0x2318c6118c609e15,0x842106410cc0ccc,0x73053309350cc071]) = true := by decide +kernel
theorem c304 : R 304 8 (p64 [0x42106410cc1cce5,0xdcbb05370d433970,0x7842108220882208,0xa4210a4210832f33,0x51cf44dc350d40ac,0xc0000000,0x1005080012,0x9410e631808320ca,0x20c8320c0338003,0x188607d319004190,0x65010641900019c6,0x18c4303e98ca418,0x865307520c8320ce,0x318c661886304418,0xca41906529064190,0x668a6318de218c0f,0xc8420c8208cc0ccc,0x73053309350cc071]) = true := by decide +kernel
theorem c312 : R 312 8 (p64 [0x18c612a08,0x32f9109050c06118,0x4630381450143738,0x8e7380e039c0a420,0x842308401084000,0x84051142203718c6,0x329065190665686c,0xa201bc6100de318c,0x6304c21083208a33,0x3331cc3309350cc,0x6b42106410cf8cc,0xc73053347350cc06,0xc42106410cf8ccc7,0x305370d4330198c6,0x128ca60e8028c833,0x2b408ce3141118c6,0x27e6308c631110be]) = true := by decide +kernel
theorem c320 : R 320 8 (p64 [0x21084e1084,0x2114f108400004d6,0x44229610026b2229,0xe5240aca694b292e,0x2000272e7711ce06,0x2272e7738220465c,0xe6318ca320464097,0x7a0a3a8ce318c631,0x8c6318cbe42e0401,0x9c0008451c025de,0x210842108a283d88,0x4028e50c094000a2,0x2a6318ca0290a00,0xcbbd065f2828a00,0x1800100c6304f0a9]) = true := by decide +kernel
theorem c328 : R 328 8 (p64 [0x2318c6408,0xc642146718c6318c,0x6318cbe420c00000,0x3c2100100000,0x200000004000042,0x65a2505580000000,0x78420020000002,0x20000080000426,0x5a250581840318a8,0x880a100405294cb4,0x4a02940f40100020,0x842108422000544,0x16c0052f3614f633,0x128ec04a10842109,0x7390841085210882,0x2084220882238824,0x201985888426b221,0x84200044114d057]) = true := by decide +kernel
theorem c336 : R 336 8 (p64 [0x108401,0x802808421104014,0x400641184010802,0x80802100505080a1,0x804503e88421004,0x832f91005e10802f,0x84230802f044084,0x82842120cbe4401,0x784200bc210802f1,0x840318285084208a,0x220c842108420299,0x97d998e60a60326a,0x198152421b444688,0x8229082208622eb4,0x1908d2f98d2c6317,0x5febe40baf9a06d0,0x10840086421065f6,0x66398299f09a8660,0x4000000000007842,0x20000002000000,0x8000084cb44a0ab]) = true := by decide +kernel
theorem c344 : R 344 8 (p64 [0x2109,0x7588cbac4410a425,0x2e3410465d62208c,0x661f00d8c61fc62e,0xc61ec843ac46318c,0x8118c8428ce318c6,0x5f26318c6318c65f,0x213a0000000001e1,0x800800000080000,0x200002132d1282,0xac0000000003c210,0x100000010010002,0x20000109968941,0x6a61004410040008,0x2232d10140c0231,0x8c6408c812ef428c,0xe318c6318c63197c,0x84718c6021400197,0x7a0cbe5000080010,0xc60aa1140118448,0x20cbe44210042051]) = true := by decide +kernel
theorem c352 : R 352 8 (p64 [0x10000100,0x1400000a0000a0,0xdc404000055c2740,0x8631aab31a2f7601,0xf88421084b9c8420,0x8429084411042110,0x44111c412100cc2c,0x44200048332b0004,0x2008401404010050,0x8c2018c0018c16,0xa0000800088bac04,0x1155130548c4d544,0xc850c09100000000,0x445d60010822a626,0xb8260990a1811e2,0x1155008454c00119,0x21110c3c025ee21,0x8025de200977a04,0x42034c842104451,0x82210815d0da50c,0x44eb7310c850c09a]) = true := by decide +kernel
theorem c360 : R 360 8 (p64 [0xc1cad8000,0x2f3309c6721ce0b,0x2c5039194565c040,0x5c82110260ec6,0x319ca02128c64104,0x56579b18bff94053,0x31888d20c8311759,0x94bcdcc53555315c,0x5502288421086220,0x88219081290bed0c,0x431cc6d1c4502608,0x436888d110432104,0x4107e990c3d08421,0x7caf36318baff5f3,0xc5f340da60ebcd4e,0x5de05017981405de,0x29065f264317ba,0x8ca5298ba90c3d4a,0x53175294c5d4a114]) = true := by decide +kernel
theorem c368 : R 368 8 (p64 [0x421002290,0x84197d998e60a6e1,0xa86603d28ab90061,0x6302f41283b8b62,0xffe38b7160962a0e,0x62b2e10100001f00,0x50109c56d7780420,0x4000000408280000,0x8454c8012ed00976,0x861015d0e32ba672,0x8c04082f81ca0085,0x21440ba56d8c6abc,0xa301750842080229,0x842108405b32fb3,0x31cf44dc350cc09e]) = true := by decide +kernel
theorem c376 : R 376 8 (p64 [0x108401084200a04,0x1005010016802100,0x4010802808028284,0x208402281e00000,0x58440000000001,0x100000020420418,0x84210046100457c4,0x21005e30802f03a0,0x810128421184012e,0xf1084017840178c2,0x18c124000100220,0x45844c1305133715,0xcc0711020210200,0x100b080025184610,0x4bbc48100457c40,0x12ef308063068810,0x8400864210832fb3,0x31cc14dc350cc07f]) = true := by decide +kernel
theorem c384 : R 384 8 (p64 [0x84c4d8cd598d18bd,0xc1140a5180042946,0x321458d79b98e5fe,0xee3a8e6047908e11,0x842108e70890710,0x8cb4194100000000,0x1e1080080000800,0x8000000100001083,0x289416a000000000,0x1e10800800000080,0x200002132d1,0x282acc2008820004,0x1004465a2028180,0x8420043210832fb,0x331d154dc350cc07,0xa000004010812fb1,0x304c145c150cc070]) = true := by decide +kernel
theorem c392 : R 392 8 (p64 [0x82908,0x421359409c604bf9,0x84110842f210221,0xa42109739084108,0x48110421105220a4,0x47104841770b1708,0x44411021208232eb,0x120841484e711080,0x8821084417d2f682,0x2085e4842ee87208,0x8221c82ea4411c5c,0xc8e732d0d4111c22,0x8441084e4085041,0x8cb41a8006265c4,0xb7b7112940216d05,0xa03452d6c5ffca31,0x807e0008c5acb1b8,0xb49676b260165065]) = true := by decide +kernel
theorem c400 : R 400 8 (p64 [0xc068a031a,0xc6abc306c6027881,0x108101004635ac8,0x84614025de210046,0x2c4011896b220359,0x30e1ac0031363356,0x626057bb012c0a51,0x9405da0518c65185,0x5e6e63a4ebb8e2fe,0xe604db8841208220,0x9c412108403305b2,0x11c0008842000420,0x116021c44204465a,0x20400e09c10a4210,0xa427359208421181,0x108421088d64822f,0xa13e25ce212e7118,0x36ca410973884223,0x8bf904b9c425ce41,0x10441104e717b0e5]) = true := by decide +kernel
theorem c408 : R 408 8 (p64 [0x6740080000,0x32e000000f000031,0x21bc459c26ccd900,0xa31870da2016504a,0x10000100cc98cb98,0x52c6e502c8108400,0x43210834bd331d2,0x74dc332133021484,0x7000221080010804,0x5808709002204465,0xa2001c1422908421,0x973908410852108,0x8220842408822388,0x2420ca85b21c8211,0x64208832a603900,0x24104232d07f0000,0x131300040108023,0x2601080232201371,0x1008dc400718f0c4]) = true := by decide +kernel
theorem c416 : R 416 8 (p64 [0x100000001930ee25,0x8b884a000000000,0x400001916e,0xe2116f07b518f6ee,0x2016d030120cfb1a,0xab9da31807e67c8e,0x180d65c06821480,0x10000100500084b,0x8c02000500ea0200,0x336150800a0ea8,0xce98d0e602d60102,0xd000004000041d30,0x10000066400003c,0xc587111690af]) = true := by decide +kernel
theorem c424 : R 424 8 (p64 [0x2109b2,0x884211a9108469c4,0x2000468c1dcd4a85,0x21dac884e03a1080,0x53dc6501489ce34e,0xa721c25cea3384bb,0xdce02900538ca739,0xc67298b85c10a680,0x82207b5004400048,0x935f067210a69a50,0x35f028452daf880d,0x7c1a9ce3466840d1,0x5ca001cbbdce62ee,0x7080013973804073,0x9c1e4300401083db,0x5f112027298b8842,0x100445ce52442096]) = true := by decide +kernel
theorem c432 : R 432 8 (p64 [0x1c20088200040100,0x82207d101d783590,0x26be03420085404,0x108d5804bbc421,0x842108d68430280,0xb97352e5f8e5dcb8,0x2601084008432108,0x32fb331cf44dc350,0xcc07f30146009a28,0x14a800356bcd869d,0x9c60220800001798,0x42018ce739ca05b]) = true := by decide +kernel
theorem c440 : R 440 8 (p64 [0x90ded0841b3,0x200bcc00420cbbd,0x2120825de841106,0xc54861e8720d7a10,0x84210861e2242421,0x8411025ce812082,0x5de6420cbe50a430,0xf7200da108421086,0x1e1b0641846720cb,0xe48232e7308cb9c8,0x232e7718c6102411,0x973988631834c443,0x11065f24210445ce,0x2210822101c10840,0x88700085de4430f,0x418c01010bbc085d,0xe202101fc2d00000,0x90224044430f1084,0x400977881c008420,0x43210834fd331cc,0x14dc350cc07a1210,0x8121460210832f33,0x31cc14dc330d4084]) = true := by decide +kernel
theorem c448 : R 448 8 (p64 [0x4392438e715,0xc3c88228882208b,0x8d0a386822e337ab,0xcd95f18c656c656c,0x843cc4bac4238221,0x8883662b2eb12eb,0x1404232056808441,0x15520976aeb72a43,0x8b20bc631b911e1,0x8e08040800026f6,0xbcc4012ef1084012,0xef118df9bd008dd8,0x8910186dc39816b0,0x2c000104058005de,0x443620b01160,0x202ef12043863,0x82d672a005ac0020,0x80b000bbc0000886,0xbc16058004000040,0x1778902143850837,0x28418c441b71010b,0xbc8861e8008085de,0x81010810616a0210,0x84210002108622eb,0x21106cd0c4337635,0x543214302bc04200,0x452886d48442f34,0x311c7310c850c08a]) = true := by decide +kernel
theorem c456 : R 456 8 (p64 [0x40,0x108a110da808a222,0x1a188e398864286,0x45100421d121084,0x220e9a18873ac6aa,0x86428604621074d0,0x83110839e82217ba,0x4045902022c8121,0x80a301084000862,0x2eb2110da50c471c,0xc43214302280001d,0x100000020e69c912,0x22382266e26aa260,0x990b1815a041cb11,0xe06f7c63190b180a,0x8001d138a73d79f1,0x8c642c05539a72d4,0x838aa4100a529045,0x2e34294234dfb697,0x71cc731cc85cc0d0]) = true := by decide +kernel
theorem c464 : R 464 8 (p64 [0x318c04280032ef41,0x97ca040008c03004,0x3184e84c8000118,0x44820cbe44210044,0x1030020000000002,0xc210200000002000,0x4080002109b1,0x182d488100440004,0x240048080220991,0xc0f20528e18000,0x1099789848990898,0x2639818410200000,0x2c2102000400,0x4800000004080002,0x10971182d4100020,0xb084080200,0x20020000040040,0x40001084a88c1926,0x408083100201a061,0xc61262300c6079]) = true := by decide +kernel
theorem c472 : R 472 8 (p64 [0x8420043,0x210832fb331cc14d,0xc350cc07a101bb80,0xab8001000640a100,0x4f80f88000000203,0x9ca339408c610044,0x1000200040111968,0x80a06502108010c8,0x420cbeccc73d1370,0xd43301e846320c64,0x8c83204bbcc8428,0xcbe5c6318c65f263,0x18c6318c632f90d6]) = true := by decide +kernel
theorem c480 : R 480 8 (p64 [0x11,0xa0098cbcd799807d,0x4003194bbcc7ccc8,0x11f1428c6318f198,0xc6318c65f21de808,0x283dec5e663da832,0xcbe50e3d6a320c8,0x720f499c67317318,0xcbe4c65f2614a200,0x3188621dd418064,0x190e4390a3198631,0x986318c65f263182,0xec468526339d73a0,0x328f380c652ef308,0xc811e5428ce31e33,0x18c6318c632f90ee,0x403f41e13be8330e,0xe99065f2872ef519,0x643906c4ce3398b,0x98ed98c764c65f26,0x14621603307318c8,0x420ca01908419ca3,0x18c6330c6304918c,0xc1cc6328ca5ce83a,0xe832ef419c6518c6,0x318c63185085a220,0xca14be5065f28320,0xcbe5739d53190641,0x9885218799465317,0x318cbe4c65f260ff]) = true := by decide +kernel
theorem c488 : R 488 8 (p64 [0x177804451dd00,0x5de020000505b,0x80ff800000146800,0xda40000177a807d,0x40002ef028eec150,0x2ef00a91294a62e1,0xf425e6001800600c,0xe42106402e3aa0d8,0x2040020404201ff0,0x4bed7988424084,0x11f7109465f2200,0x8fe88025de29c406,0x1d710d3f60328400,0xa5181084260e2,0x404204040100c21,0x8023e22008f2984,0x3182a0405e60000,0xfc88085214672817,0xe41ef42f34394e,0x7314e01f7539c836,0x267194e62ee720d7,0x99c65398ba94e0f2]) = true := by decide +kernel
theorem c496 : R 496 8 (p64 [0x21,0xa02fb676ce518c0,0x48000885579b3b67,0x28c04402107ed8c6,0xabca300f80842000,0x219084197d998e61,0xb86a1980f22318c6,0x408c64190a338c84,0xcc6318c6318cbe42,0x4c4040e010808518,0xf7a108a0f71e1503,0x988c114c65205300,0xc652ef308c812ef4,0x20d4167bcc824c63,0x18ef98c6318c65f2,0x1f42304331903a05,0xc652ef308c812,0xef428ce31ed318c8,0xcc6318c632f90e9]) = true := by decide +kernel
theorem c504 : R 504 8 (p64 [0x2330731,0x8c032900119025de,0x8356a338c874c631,0x8c86cc6318c632f9,0xdd02108010c8420,0xcbeccc7305330935,0xcc080021080114a,0x421065e6663986e1,0xa86603c810840086,0x421065e666398299,0x9b9a86604018cbec,0xc63290642a832ef4,0x159338c864c63190,0xb98c6318cbe43140,0x4210002108622eb2,0x110bed0c471cced1,0x4430250042100021,0x4a2217da188a399,0xda388603f8000000,0x80000c8d2847fc4c,0xec4c1337151cc08f]) = true := by decide +kernel
theorem c512 : R 512 8 (p64 [0x4311,0x4a40ec6aac66f460,0x2c01084200444688,0x50841902998c6199,0xb9a8660480084200,0x43117590886d286,0x219bb98864286048,0x8c63001688c8321,0xc8519c6318cbe4c6,0x318c63197c854010,0x840086421065f666,0x3986e1a86603a08c,0x601900119025de85,0x19c643e63190198c,0x6318c65f215c0421,0x22948420cbcccc,0x730dc350cc079021,0x8010c8420cbcccc,0x73053337350cc080]) = true := by decide +kernel
theorem c520 : R 520 8 (p64 [0x29,0x460280bb546528c6,0x422bcdcc722b7355,0x771cc0a04194a22b,0x48328c64294436a8,0x3d79b98e6397fbb8,0xea05480840008a51,0x11390885e686238e,0x62190a1811404466,0x280bb4ca528c835,0x79b98e452e63b8e6,0x4b20c8848ad20c6,0x4294444ea416bcdc,0xc731cc771d409f02,0x108010c8420cbecc,0xc73053337350cc08,0x11806320023204b,0xbd0a7190498c6322,0x5318c6318cbe42b8,0x4632006300464190,0xe428ce318c65f263,0x18c6318c632f90b6]) = true := by decide +kernel
theorem c528 : R 528 8 (p64 [0x64,0x1189b1932598d17b,0x8250140626c45ec6,0x62bdd809465208c4,0xd8c6331a2f704900,0x6500c00394a029,0x4a5014a501420294,0x10e0626e021c8520,0xcca1409003049331,0x331948b4c0420cca,0x146318c6318c6095,0x182398ca3280602,0x1065d0a318c6318c,0x6318238042100021,0x8622eb21112f50c,0x471cd550c850c09a]) = true := by decide +kernel
theorem c536 : R 536 8 (p64 [0x21080010823,0x110bed0c451cc6d1,0xc4301fc46318c811,0x8464090a338c6318,0xc6318c65f211a000,0x284000000000,0x830000010000182,0x1c00119420000052,0x8c08204210843800,0x10651906420c45,0x210807d021082200,0x30008328c832106,0x2290842020908421,0x6420de318c83210,0x6411484039800c4d,0x88c5d6b315eec04b]) = true := by decide +kernel
theorem c544 : R 544 8 (p64 [0x400080,0x64190b8842008421,0x3281080114a4210,0x65e6663986e1a866,0x3a0108010c8420c,0x79ccc73053337350,0xcc07b1198398c05e,0x60300f3800632977,0x984640977a146719,0x498c63203318c63,0x18cbe44084000002,0x184832091084200,0x84206a0004000806,0x120c80c421004210,0x840de63184a820cb,0xe44240042302b008,0x4200042188442fb4,0x311c731b4510c07f]) = true := by decide +kernel
theorem c552 : R 552 8 (p64 [0x842106f2108319,0x40415294e718db8,0x806308c647263237,0x100405285884a800,0x30af01f3198398c,0x621108d502466601,0x80630ad07c2ba646,0x6a4085581a800204,0x100c832131084,0x10840d485446318,0x2910000008064,0x190c884200842060]) = true := by decide +kernel
theorem c560 : R 560 8 (p64 [0xe00950329,0x8b99460014a0094a,0x5004a50c110824cc,0x6318c42214201977,0x98c810040100c617,0xe112bcd4a0290201,0x90200bd04d32f331,0x94a4284031f14197,0xca04030802018c2e,0xc268c65194a42840,0x31e54197ca040308,0x6100c61721328f5,0x4a02902021228809,0xc5b82f1948ecca5,0x214201977a0cbe50,0x9044047e20080630,0xb50ab323d4766529,0xa100cbbd065f281,0x403080630b30a0]) = true := by decide +kernel
theorem c568 : R 568 8 (p64 [0xf001eb00,0x640176800000048,0x3b6005800100c011,0x92b85918c83090a4,0x18ec89064aa80080,0x6f18c01184632530,0xa3728c2329289944,0x2a0a5294e754a10,0x1492c4209411a063,0x17980c04a20018c,0xa5de6118c8179067,0x192798c649a6318c,0x632f90ec5e6a5390,0x81000e03832f3318,0xc64194641927a040,0x378c2319248429a5,0x1ca3328c6320ca32,0xc9350201bc6308c,0x648e134604450180,0x92c0a3194c1cca32,0xccad067192498c6,0x48e6318c6332b0d9]) = true := by decide +kernel
theorem c576 : R 576 8 (p64 [0x1,0xef03c007bc001900,0x5da000000300f280,0x160004007806008c,0x3443401ef03d6000,0xc802ed0000000907,0x8c00b0006003c030,0x4619e1820000097,0xc005da00017680f0,0x8000b000200000b0,0x4ce24ca019a1a,0x80f2ed000c975005,0xda000000120ef801,0x600131893083c030,0x461961a80b0000b,0x16000443ba0000,0x800b01000004,0x81206485b192fa5d,0x328c8329065f2201,0x81fa040318403186,0x38806f05a201e020,0xcc02108320c64110,0x805f02ed00176d80,0x518005de0008000,0x7800f08cbe52da59,0x2ed0280250c50e4]) = true := by decide +kernel
theorem c584 : R 584 8 (p64 [0x3c,0x13aaf30017680,0x5da03de0002c00,0x1800002c00013c89,0x3b8dd0e407bc0019,0x5da000000120f6,0x8016000c00004611,0x86d856993a98c832,0x71520cbe44030414,0x1840100c61b2201b,0xc15484e6c403c002,0x10bcd08327132088,0x7102ed5da05da00,0x14600177800e000,0x1e003c232f94de9b,0x4001004a1ae1be0b,0x59ca82d600104058,0x5de0000443d20b,0x1160000802ef120,0x6a86918c63090e30,0x9064d680084201bc,0x2308c64d211c0800,0x3ce2f4000,0x8000001010000001,0x5a0000d31094a0c5]) = true := by decide +kernel
theorem c592 : R 592 8 (p64 [0x633073180bcc060,0x283000c652ef4197,0x989064191c9bf318,0xce326f318c6325b3,0x18c3a4c631986323,0x7141430742f352f9,0x5debcd0bb4cbe577,0xa8142ed32ef42f95,0x18c83213f99884fa,0xa31bd318cbe54c5d,0x7ca6d318cbe4cbe5,0x7ca5932f932f91a4,0x2edf3cb00176aed,0x2ed0000a3017681,0x768006ec0010000f,0xa323900040128,0x7388480000000bb4,0x17680005da00,0xb000600000b0,0x200e50c74ea9ed,0x4a501061010200e3,0x2eb80002f34f66,0x310807c080000000,0x3ea2f2e3002000,0x2b40001c,0x2212941780f781e5,0xda0f00003200bb40,0x601f1002c00,0x18000080230df0d1]) = true := by decide +kernel
theorem c600 : R 600 8 (p64 [0xc00000,0x1420010a02819,0x1ce008c00275328b,0x5120125f1e6006e7,0x194bbc025045328c,0xa1d428049d544029,0x49754a1e2002a0a5,0x294a0d47194bbc02,0x5043300c40294012,0x94a50ef001505294,0xa505698c65290a10,0xcbbd065f2810040,0x100c61da11460400,0x3194a320c8318c6,0x318c0c86318ca519,0x6427b3271318c63,0x181ac00800000101,0x200040005dea0,0xd408976ae7000001,0x5a0000eb109ce0e2]) = true := by decide +kernel
theorem c608 : R 608 8 (p64 [0x42,0x40420404a2db288,0x4844025de26ca200,0x8401279100499db2,0xa450db1180051224,0x1ee136530109dd32,0xa430740084251e25,0xed944241a012ef6,0xca2008024f220093,0x1b654821862328d5,0xa2416e6ca60213b,0xa6147e0e00f781e0,0x6401768000000,0x4841200580030000,0x100461f6178212e7,0x1005012070084214,0x42208801780212e,0xb00810200000087c,0x811e873097388421,0x88640a2f2e31097,0x5884a3c8a345e808,0x4450976ae32287b9,0x4bb54a4762140f0,0x1eb000640176800,0x484060058001,0x1e0180230f50c1]) = true := by decide +kernel
theorem c616 : R 616 8 (p64 [0x210841294451,0x885f68a218e6768,0x6128604290842104,0x452a642088111879,0xc743074310c62ff4,0x71140af21b442234,0x44108421047150a5,0xd0bcd0c62ff47114,0xa42111a22086520,0x88229332187a10c3,0xd085f2bcd8c62ec5,0xf3c5f340d0210da2,0x2086420882291321,0x87a10842f9502c63,0x175febe59baf9a06,0x8908421082321042,0x2144510885e68a22,0x8e6368e228144210,0x94a894a4c4452225,0x288252882528e1a7,0xf6074a318c6360bd,0x8486b080bdc0001f]) = true := by decide +kernel
theorem c624 : R 624 8 (p64 [0x1,0x842080a20802410,0x84210542fb4710c7,0x31b4510c0a321084,0x100841107e814421,0x885f68a218e6368,0xe218146421144109,0x4ca181a2886398da,0x1886120f82908424,0x484410848230f209,0x42094c909a5e7ae,0x318cad7fea819021,0x8489089210843f4,0x8420904209045c7a,0x5e7aa318cad7feb8,0x19084208801088d1,0xcb420819983998c7,0xa26e1a86604d2108,0x2008a52148421082,0x265e6663986e1a8,0x6604c21082008a42,0x10842103fcca0ccc,0x73d13337350cc09f]) = true := by decide +kernel
theorem c632 : R 632 8 (p64 [0x631948328c,0x8329f40806f18463,0x181bc1e003c0000c,0x802ed00000009086,0x400b000600002008,0xc4242f0c63290651,0x90653a8100de3184,0x63181d01e003c000,0xc802ed000000090,0x85c00b0002003c03,0x4620e182630108,0x32940420c8000001,0xc0c8631948028c,0x8332b418c6051108,0x42108441104a2303,0x23094231cc6c8c24,0x2294a538ca39e202,0x97698c632975294d,0x880a5daa1294a0aa]) = true := by decide +kernel
theorem c640 : R 640 8 (p64 [0x855f,0xe403c002108418c8,0x22016d00f0106f01,0x8420c64110805a5,0x52a53902021b2b80,0x86652a732906519,0x65ee86caab4caac,0x40378c2318c14065,0x52a9cca5468328c8,0x332b40806f18ca94,0xc2318c14063194a8,0xcc8328c8332b418c,0x6318ccac1ecc0318,0xc04014641950994f,0x98c653a6318c6656,0x12aa52a142040029]) = true := by decide +kernel
theorem c648 : R 648 8 (p64 [0x20081307,0x1304c145c150cc07,0x31154b1aab1ced1,0x807e83208d250654,0xe66318673a6a1980,0xd88419044195199e,0xabd55fe666e689a6,0x7aa108a5390255e8,0x6ca0001f18c6520c,0xa320ccad0d95579b,0xc201bc6118c608f3,0x18ca4194641995a0,0x40378c6f18463181,0xf80abc003188402e]) = true := by decide +kernel
theorem c656 : R 656 8 (p64 [0x1e003c0000c802,0xed00000009086c00,0xb0002003c0300462,0x7e1826318ca0290a,0x100cbbd065f2835a,0x201840100c631110,0xa9301a48145b159b,0x55e31809e8692451,0x2c62ffe518088603,0x49028762b16718c0,0x49434922856319ca,0x300f808410d03076,0x76ce518c04e400c4,0x216c1d8c6728c048]) = true := by decide +kernel
theorem c664 : R 664 8 (p64 [0x63180,0x8508065de832f940,0x800100403188d845,0x18c6121461210200,0x82018c230000dc0,0x692002236920128f,0x1304ad44c1337630,0x20d00442d248a358,0xc6337a30150c6121,0x4612102000863184,0x60001901e003c000,0xc802ed000000090,0x87c00b0002000020,0x8c4642f0c63010a,0x100cbbd065f28100,0x4000806311708a07,0x800f00003200bb40,0x2421d002c00,0x18000080231410bc]) = true := by decide +kernel
theorem c672 : R 672 8 (p64 [0x38,0xc2018ca101420080,0xa51271280a503a18,0x4031840518405080,0xa532d1280a503a00,0x494055455cc2246,0x4a25ce212e712b3,0x6ca4109738842239,0x15904b9c425ce411,0x50208827395c875,0x95a8958b652084b,0x9c42111c8a4825ce,0x212e723856810441,0x39cadc3548021142,0x2227011444403431,0x1c7310c850c08a07,0x800f00003200bb40,0x24225002c00,0x80000802311d0bc]) = true := by decide +kernel
theorem c680 : R 680 8 (p64 [0x8000000000f08400,0x4000040040020004,0x400002112b1282,0xfc0000000003c210,0x100000010010010,0x84af44a0a630,0x8422004024084200,0x441088cb442503cb,0x8c683a2000405ce3,0x28ca341d10150528,0x4252bb52940e0e32,0x8ca34a3101505294,0xa1094ed54a503d00,0x328c0300041295,0xd8004129daa94a52,0x94a1014a52e30b77,0x1840219420129038]) = true := by decide +kernel
theorem c688 : R 688 8 (p64 [0x1e0000000800002,0x1678000f0966,0x800ddc4178000000,0x1e11800f000b2,0xc00f09648176800b,0xb40a00002532d104,0xd507138c65080a08,0xe633a20294a1014a,0x5131101505284054,0x2b4c20196398405,0x8addc110c2018cb0,0xcc202c1508020294,0xcb44a029410ae308,0x6319b1014202840,0x5289789405281fc1,0x20000000b0840,0x8001001200000100,0x10100004225a2305,0xf90c211080108402,0x40441088afc4a06f]) = true := by decide +kernel
theorem c696 : R 696 8 (p64 [0x1313000026,0xb22008020096a884,0x20096591ac800e58,0x617e2626d6446500,0xcb4d64a96082d380,0x65080683a2013900,0x39002c0800029083,0x140000002000000,0xc4c0007800000005,0x400002d5002,0x784b4c000009b,0x8979882020000000,0x3c210010000100,0x10000001e1080010,0x89a894174e319420,0x28249a0ea8401014,0xa5133101505281b8,0x80a80571968b1730,0x20001948418c6057]) = true := by decide +kernel
theorem c704 : R 704 8 (p64 [0x421084,0x25ce421042148425,0xc6420a1010882208,0x8e209085b6182050,0x140001426096c898,0x266e25eee603b38c,0x6018cf880a8294a5,0xaea1294a52940f46,0x518063294a5294a5,0x294a5c60c0421082,0x2094a1108865e87e,0xa85eeea6e871a85e,0xe13842108421b444,0x11041290f4d0bdd0,0xbddcbfd1c43f50a5,0x13130004013,0x5910040108025aa0,0x1080259e46b20039,0x63864898989ac88c,0xa01969acd52c505f]) = true := by decide +kernel
theorem c712 : R 712 5 (p64 [0x94c80,0x265e26122a09826,0x3646060f0210fd10,0x88465e4a11819186,0x63646120f0214842,0x1484e6b241084246,0x22108401088d6482,0x5c2148212d9139ac,0x9042109178842100,0x2111ac904b7c26c,0x42108425ce421042,0x1484220882808441,0x10447104842dd0b6]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (appendSafe (cs c112) (cs c120)))) (appendSafe (appendSafe (cs c128) (appendSafe (cs c136) (cs c144))) (appendSafe (cs c152) (appendSafe (cs c160) (cs c168)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c176) (cs c184)) (appendSafe (cs c192) (appendSafe (cs c200) (cs c208)))) (appendSafe (appendSafe (cs c216) (appendSafe (cs c224) (cs c232))) (appendSafe (cs c240) (appendSafe (cs c248) (cs c256))))) (appendSafe (appendSafe (appendSafe (cs c264) (appendSafe (cs c272) (cs c280))) (appendSafe (cs c288) (appendSafe (cs c296) (cs c304)))) (appendSafe (appendSafe (cs c312) (appendSafe (cs c320) (cs c328))) (appendSafe (cs c336) (appendSafe (cs c344) (cs c352))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c360) (cs c368)) (appendSafe (cs c376) (appendSafe (cs c384) (cs c392)))) (appendSafe (appendSafe (cs c400) (appendSafe (cs c408) (cs c416))) (appendSafe (cs c424) (appendSafe (cs c432) (cs c440))))) (appendSafe (appendSafe (appendSafe (cs c448) (cs c456)) (appendSafe (cs c464) (appendSafe (cs c472) (cs c480)))) (appendSafe (appendSafe (cs c488) (appendSafe (cs c496) (cs c504))) (appendSafe (cs c512) (appendSafe (cs c520) (cs c528)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c536) (cs c544)) (appendSafe (cs c552) (appendSafe (cs c560) (cs c568)))) (appendSafe (appendSafe (cs c576) (appendSafe (cs c584) (cs c592))) (appendSafe (cs c600) (appendSafe (cs c608) (cs c616))))) (appendSafe (appendSafe (appendSafe (cs c624) (appendSafe (cs c632) (cs c640))) (appendSafe (cs c648) (appendSafe (cs c656) (cs c664)))) (appendSafe (appendSafe (cs c672) (appendSafe (cs c680) (cs c688))) (appendSafe (cs c696) (appendSafe (cs c704) (cs c712))))))))
end Cp10u2d4
namespace Cp10u2d3
def R := chunk book p10u2d3 p10u2d4 717 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d3 i n := chunkSafe Cp10u2d4.safe ok
theorem c0 : R 0 8 (p64 [0x167542139c210,0x80070a5184e9194e,0x519ca309c6528dc3,0x84a01ea509566c4,0xab36a5094a52944b,0x36a15a552844d4eb,0x3b7a418bc07d9db3,0xaeb3a0b3b6a40a85,0x9d53aced9db3aabc,0x20059db3a0b3b005,0x9d859db3b676ce82,0xced9d1085b000b5a,0x2c00000001a00,0x41ca00000019573c,0x8420000,0x202842b36005a552,0x8460002c00b52000,0x241e51816a400,0xb4a0f08d6b4,0x3805002d48000b5,0x20b52a00002c6058,0x55a5159b05a51280,0x18bb900405880239,0x4443040819401c88,0xb088821044111044,0x5a11104411000a84,0xa507c0842c0a0212,0x8c46598210842108,0x86b5b73c0292cfc8,0x421604220882b522,0x11044c5a12289812,0x8426442108422140,0xd0c259f41000909,0x6848441116849845,0xa1212d0910445a1b,0x9a8b9a4c39c8b424,0xc3ad6930eb5ae161]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x842,0x10982b3e2101b228,0xc90421605816042,0x2088216302c0b041,0x12d089d6b45873ad,0x6b9c23c000200802,0x1060000b4a210150,0x4200003c210,0x100020000800840,0x14800008101284,0x7c169400b4a005a5,0x7800f28c0b4e000,0x16941e003c23017,0x3c0b520b520008,0xb4b69416941694,0x5800b00b4a250131,0x7600040800408081,0x840540a108465,0x171084210042108,0x44c10422604a1083,0xc8421084202a260a,0xcf91404c8210b021,0xb02c104410b0280,0xb18208968442c42e,0xf8b0e75ad25a1160,0x968ed08b0e70b390,0x84210822108a2088,0x448221082208845,0x1088b8e2259b5104,0x4b36411144259b21,0x2cd88a0842148429,0x84210acdb882248,0x28084216042bd22,0x1084202245088c00,0xad48842008421284,0x2508021004a15310,0x85815e910842022e,0x51182b4e2c0b0210,0x844b3a4c0ad48b02,0xc0b02c3ad68b0216,0x1ceb5a4c0ad491d8,0x26056a49875ad17c]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0xa25a,0xd2289684c4c32e52,0x9d6b54a4609312cf,0xb9465394a35c1359,0xd32815a94a564552,0xae0a94a5294a5295,0x6bd4a62942e96741,0xd9940e4d70546503,0x73281a998a066e55,0xc1373b51946062a6,0x1b50d9db82605eab,0x3aab3aa659d052a0,0x46ab82a042ab82a6,0x280ca98a00637842,0x10968484b8242394,0x443044b3e4210ca0,0x6242104420882211,0x42200f908220884,0x200111925c126452,0x108441817a088612,0xcf92d092d0aad692,0xd0a2d0dcd05a4b42,0x8b437348441104b4,0x28b424c5a104ea52,0x2d0930a522d09308,0xb428b4237e4422ce,0xa088221042208845,0x9db3a835cd222d09,0x90822304a09676ce,0xa08845a121308408,0x90982b3e210b02c8,0xa21101582920858c,0xb02c59dc6a2c12d,0x8b02c0b1804e211,0x4410b02c12d08b0,0x4b422c59db3b676c,0xe8c01084202525a1,0x264542811a088210,0x84b424b428220882,0x61ceb5a8b9a4c22e,0x6bad6a2e692d0931,0x685ce41108b422c4,0x84210650213200f9,0xae6a322990841906,0xb9a835cd45a1b9a0,0x74c8b42e7191685d,0x6b5c6b9aeb5a641a,0xe69ae69ae6dcd175]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x21,0x845191e21084220,0xd6b6e784745c3220,0x8422088262d08414,0x1308522d092d0a09,0x84290445a1b42277,0x294a568ecd845d04,0x3083a94a5895cd96,0xa577ed1d9fd5a103,0xba95dfb5b6b752d5,0xa3c9622821105220,0xa425109210a04210,0xc41108420884e110,0x4410842088054822,0x1039c84212d09098,0x64449110a2208446,0x9112cf908221882,0x2104410892220882,0x104281044208ba94,0x611946528ce51846,0x5194a359d3084ab3,0xaab3a2559b12acda,0x95c52b4ca94a259b,0x50ad2a14a5314a02,0x6a50ac1084229c0c,0xc822108411096848,0x4b4242101fa14abc,0x281101e91168444c,0x1088220841104420,0x9210968484c8a422,0x882110c112cf908,0x4238822108221104,0x41082208840df210,0x84b424261972888c,0x122259f210843104,0x4210822101291044,0x1082201b20884100]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x1082259,0xd110442084420884,0x1124224916750411,0x982484109c42484,0x2822ce8884103000,0x2f80100020000200,0x4000b3b8bc00b4a,0x57000000,0x2d7801e10000078,0xb52005a91,0x56201e2ee00,0xba0f02d48016a416,0x9c000b61641eb52c,0x5a705a9002d482d,0x38002b3a15416a6d,0x482d282d48b00b52,0xb520b53e0a60008,0xb520b522c02d48,0xace8291e11020204,0x408004080810008,0x18bc4210ace8570a,0xa21084215af11002,0xb522108288042208,0x44c0842138842108,0x42de0a720a30bbf7,0x7e10b4b0b430842d,0x4c250bbf6b4b2c02,0x7c5e10ec212d6908,0x472888d08966c880,0x9e42108655cf2089,0x66c84208966c4422,0x882259b1294445c7,0x112cda08010842a6,0x409a42114645a125,0xa3404b212d090844,0x1ad684908e8b8e4b,0x4768776a08422888,0xb8e4c5a108a82610,0xa0428b8e4b376874,0xca09855a926098c0,0xdf20844394621941,0x250641104411010c,0x882200fa088d3245,0x290a4211685080eb]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x108521484210acd,0x908490a0290a4210,0x8441124280a4290a,0xd18a44d0a4211098,0x24921408e2485024,0x8561481085214842,0x10acd908490a0290,0xa42108441124280a,0x4290ad18a44d0a42,0x1109824921408e24,0x8502485614842142,0x2108822102110482,0x2106410da1224436,0x84891088c1242230,0x4a084711c8220924,0xac824902b09e884,0x290a42108566c842,0x4850148521084220,0x89214052148568c5,0x22685210884c1249,0xa047124281242b0,0xa40ad18ad18ad188,0x42320968c5615a3b,0x47c15a3160421110,0x194968c56159b15a,0x3306315a325a3b8e,0x21105825a315a9b4,0x614c8605e4b462f1,0x2d18ad48ea105820,0xa42108823109210a,0x427088306521082,0x2114422030908811,0x3041102890841104,0x4213025484210650,0x63320309b48bd264,0x210641912b9a6d22,0x573705991684ce32,0x2d0dcd05a6d22573,0x705991685ceb5aeb,0x42eb3e641b46b9a6,0xd1ae6da31c110852,0x1484210b04212428,0xa42908421104490,0xa0290a42b462c134,0x2908482609248502,0x59d2605024856148]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x30acd8,0x8c2b36815a3118c4,0xb368178c64194642,0x8c83191c4182c98c,0x6318c63183e8566c,0x42b3700ee2b46212,0x8c2b3e2159b15a31,0x8860d24b362f0b0,0x2b46211044b362b5,0x22b362b3640962b3,0x62f5a32281a92cd8,0xad2d9b0ea4b36a0e,0x63aa2b3e2159f159,0xb109ca259f15a516,0x581088226056a45,0x67c566c42b36455c,0xf0e21bc967c56945,0x67c567c968458238,0x1992cf8ad39302b5,0x2368210a42908421,0x59b2124490a0290a,0x42108441124280a4,0x290ad18a44d0a421,0x10968492141ce248,0x502485614d108441,0x2902140843283390,0x82210422110a222d,0x904421044213019,0xe2318c8319021185,0x66d02b462318966d,0x2f29c657106ddaa,0x3194653106d43675,0xe359d318c6b5a63,0x18c6318d6b459c4a,0xc294653946128ca1,0x1946bd26b3a67282,0xba94a57a152b8a55,0xcf5294a5294a5295,0x6bd4a6294ab9e27a,0x60226b3a1b4ca0d6,0x6e28cab9e6506933,0x2cee1ca0ce6e28ca,0x61b50d9de1832aac,0xeaacedad532ce855,0x5715add573c24847,0x571573d40c54c501,0x7531401ee78051f5]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x3fa8,0xc005a70000013ae7,0x800002ad38000b4e,0xa55cfc8790f175f1,0xcc643c5b3b5ac12e,0x108421485210ad19,0x8490a0210a42908,0x44203f2485014852,0x108822485015a314,0x89a1488a24850248,0x5614811084328389,0x441084414882908,0x8407e25109210a04,0x2104411088211170,0xc44b3e41101e904a,0x51044259f212cf8b,0x2884210acf8acd88,0x4435b1b9e1bc967c,0x569442159f159b10,0x83ea8c4b3e2b4a2b,0x3e2b36211044b3e2,0xb4e2b3e2b3e4b862,0xb3e4512cf8ad392c,0xf8ad38e8084290a4,0x2108566c84248501,0x4852108422089214,0x5214850b3fa9452,0x204f148509084426,0x924850907b23892,0x15a7930924079193,0x159b15a310946259,0xb178567c42b362b4,0x62110c1b4966c5e1,0x60568c42c12ce92c,0xd8ad48acd8acd902,0x68acd9140ec966c5,0x694966c402c6a856,0x6c42128c4b3760ee,0x2f0acf88566c568c,0x422183592cd8bc2c,0xad18844112cd8ad,0x48acd8acd92d0ab8,0x2f5a32281c92cd8a,0xd292cd8ad48d9a94,0x65194a3394632ae7,0x904a022a370c4128,0x2da94a51156844ab,0x36a5037209566d4a,0x52944b36a15a913f]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x630156418ca50148,0x32000bfa0018cab5,0x6a632dbab8a106aa,0x2981997f6feb80e8,0x39ce70142c5372ec,0xe887b3b7aecef2ce,0x881b3b6aeceb036d,0xc215ca729ca106e5,0x3a4ab5f6755785d6,0x7440d9d53aceba56,0x760eb5ae739ce749,0xd075ad739d6b5d6b,0x6d6bad0b9d6b6d6b,0xad6dad19a1098cbd,0x770696beddb0128c,0x6519567d0655cf51,0x948321c8318c655b,0xb531975d57055455,0xaf53036042138420,0x842b3e210af2914,0x4112f392f592e092,0x84659db764606788,0x420083f88c230896,0xcc990c96f49c2643,0x530990c284005000,0x3f88c03,0x61643164315d3,0x170590c56cd4c0ce]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x7004051b0,0xbdab65ebe52d7b18,0xc6a018c0632f5f2,0x96bed5b014c185f0,0xbb8000000e73842d,0x4f8e6cedebb3bcb3,0xa236cedafb3b6bec,0xedaf0e6100000010,0x6116c65b7e52d7b0,0x1880071844b80805,0xab632dbf296bd80d,0xa602844810c632db,0xf296bed782f004e0,0x8001000010af288,0xa21184bd64e1284,0x659db5e4605c0000,0x6319c10b4b56c043]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x5ab65b7e3296bd80,0x9200319c65d9b5f6,0xad8088845e3400d0,0x220c8700c4400080,0x100420d6accc371,0x8c35d935af33036f,0x148b14e2973aced9,0xd0084a0085675c2b,0x3b67443d9db3b676,0xced9d249c2810967,0x5ceb3b67449897a8,0x603197af94b5f6a,0xd809c010146c2f6a,0xd97af94b5ec602f0,0x30be17701c0001ce,0x7085a9f1cd9dbd76,0x77967448d9db5f67,0x6d7d9db5e1cc0000,0x169c4200200,0x210000008000,0x1057944e95cb95eb,0x972423f16ad8c105]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x33ae7815041,0x9573d40520c80000,0x6018ca13ea632dba,0xaf7aa8ab5ea606e8,0x7842800,0x1000000100000004,0x42b3ea54992b,0x6f2e4a967ed5da16,0x8218c655cf3290a,0x520c831942755a37,0x46db75717570555a,0xf568d0c752806538,0x2800c6028c630a3,0xa53b45d9db6e,0xeb5eee3b56bad7ba,0xd7874800065ab633,0x94b5ec043403c040,0x3c002108418c8220,0xc284d6accc65b737,0xd43302c956aed5a,0x94e13ea7284eb3e6,0x55ab5384ea9c2719,0x4655e13084a136a1,0x3221294a12e25294,0xa5298a15a5529425,0x4580c6b4e6319504,0x194e329087204498,0xc6318c655ab53197,0x5d5c55156bd4c0e6]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x8418,0x51a00a820c270040,0x655cb55afb3b,0x6dd5c55156bd56bc,0x351c01294a028427,0xbb109ce139ce738,0x9270a04239ce7055,0xb816a54a5015bc54,0xe172e16ee739ce16,0xae739ce73a04239c,0xc7385286c0000030,0x59b19ca5ab602438,0x59b94e5394285ca5,0x5cfb4fbc55f3dd8a,0x778a9c22dd2de30c,0x122c5ce739ce749d,0xc122bdce73b04ba,0x4ec6aeb66e7635c1,0x2e15b8246940205a,0x953816a54e501421,0x5ab53855b854884e,0x739ce14e2739ce73,0x9ceb5ae1410e739c,0xe70a512a7014a400,0x8bfa045ab660d67,0x296bd80ee655cf02,0xa0832940520c8bfa,0x4000031956ad4c6,0x315c55156bd4c0d1]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0xc31c,0x62b861b94671af1a,0x84e65e7b3acb3acb,0x3b916ced2cedafb3,0xac0da10842118401,0xc11080201896fc8,0xc25bd25e92514c23,0x2b800000000001e,0x5080000000000030,0x446000c01304c15f,0x315e915056fd4c0e,0xa0000000000182a3,0x169c000004e000,0x50000b4ea55cf1,0x2ad3b2e5e2f6e2f4,0xe298b7f6b5824e0f,0x1e00006402d380,0x4817e005a70,0x40000403185ed9,0xbd3766d98b7b66f9,0x66e8c60910000000,0x40320c2fc4210042,0x11184612f992f492,0x8ab664605c084210,0x84430bd20842b3e2,0x11044108441104a5,0x294cbcf686ebda1b,0x8368696b6ddda160,0x8a0108020c800000,0x1095fb554b3b9955,0xc55af55af55af0ab]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0xc,0x70d31a2e0280003,0x8d78d4a739c30dce,0xb9ec659d659d659d,0xbd36769676d7d9d6,0x838842008678842,0x30844b7e4c9e4b7a,0x4e128ac9e4c9e14c,0x1400000000067,0x800230000018593c,0x593c56dc5c15bf15,0x1593c34c00000001,0x9e0028c005a70000,0xb4e270000b4e050,0x14ab4ea55cfc9f93,0xf17b717a716ff14b,0x5b93c4d14410cd63,0x1970696cd8c04e31,0x8c6328c6320c3250,0x31cce318cab66a63,0x2deaae0aa8a62981,0x8621084a1290617a,0x655cf12866a8ca32,0x90619265190314c6,0x3298a632f9aae0aa,0x8ab66a608b3865a8,0xca328c325573cce3,0x5e3539c653861a94,0xa52ae7a94ab9ea55,0xcf65e765d7b5b916,0xd6d2d6db3b5ac14b]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x1ba000db00003,0x3cc80fe0b4e00000,0x3206b8003540010,0xd3000c0318648d9b,0x7ec632de811e528c,0x609f0000000c0418,0x3fa0c35cca40d131,0x8c63298a632f9aaf,0x4aa8ab66a606c084,0x2108481004354404,0x802b204015a7263,0x32309c2309764cc2,0x3034400000000001,0x6308000000000003,0x5448401001304c17,0x4c15d9163333039,0x6a990,0x600000009d7,0x8c00b4e635e311ad,0x3b2e5e2f4e198bb3,0x8c67785823a63286,0x9a06382dfb18ce51,0x8c05d31943450063,0x18cbd34b7ec05830,0x34c68a062,0x998c63394b7ec07c]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x10000000,0xa00000000c010,0xe315cb15b715e915,0x56fd4c0c3002000,0x33d46000,0x600a82a0ad,0xb8b82a0adfaa8196,0x1900,0x90040adf8,0x98260adb8b82a198,0x1802108423084010,0xc20086092df9184,0xb7a4bd24a2984605,0x700000000a000000,0x65804c1304c15e,0x915056fd8c0a3002,0xd380000014000000,0x18021c22b962bda,0x2bd22a0adfa9817e,0x67a8c00,0xc01505415,0xed15e915056fd540,0xbd002d38000b4e00,0x146000060000000,0x6118437c4c15ed,0x15e915056bd4c0ec]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x421084610,0x437442308020184,0x17883bc8c2309c2,0x514c23030042308c,0x20086d8840100c20,0xbc41da4612de92f,0x7928a611817a420e,0xf21083b484239445,0x10441b2226084110,0x441d64110441d2a2,0x8966c82528841ce,0x2202318c2428ce31,0x8c6318c617eab66a,0x659db7aabd2aa298,0xa605f0842108c200,0x8728840100c200bc,0x4b7e4612de9384a2,0x984605e03c007800,0x1900b4a00000012,0x6b8016000400004,0x1185ed9bb5766d9,0x8b6f66f966e8c608,0xe000000040320c35,0xc421004211184612,0xe99384a2ad991816,0x4004000000000080,0x19a01304c1,0x305c15056fd8c0b1]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x21,0x98c65c11fb4b76c,0x491084650842108,0x421110ab86411184,0xba64b8246128eb76,0x4605e98c655c3419,0x4655cf51948321c8,0xbfa631956ed4c65d,0x755c150fb5514c0e,0x31084e10af188421,0x842b3e210af2914,0x4112f3930692e091,0x84a59db7646074df,0xdbfae13af2b9ce12,0x9d8a6f3d9d1ff676,0xf5d9db836747cd9d,0xb7767581c4e1fae5,0x394e50fb729d8255,0x6beceaaf0bace8f9,0xb3aa759d75adb3b8,0x75ad739ce73ad0bb,0xeb5b6b5ceb5b6b5,0xd6b5ceb5b6b5d6b6,0xd68f71ad20084110,0x7188042088220844,0x2388224882210822,0x3884910920c40100,0x4710441be2010842,0x88220f521082208,0x83cc8471044b3e41,0x21c2239c420f1104]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x84210,0x84431042120c4244,0x22308c25d3264525,0x156cc8c0b3108421,0x88620e4110510ac,0xf884e112cf8842b3,0xe4110567d4a55cf5,0x319686ebda103b68,0x696b6d9da160a288,0x567c421284810884,0xc979c975c970494,0x55bb230284c6418c,0xa320ce420c6318ca,0xb76a659db7aa202a,0xb82aa29817242108,0x4221440504460925,0x9f212d0908822088,0xb424c12d0910445a,0x1b9a4262d0b9c8b4,0x24c39c8b42eb5a8b,0x4368459c82632ebd,0xc1a5b3a30110c631,0x8ca320c8338c6319,0x56cd5465bd55c155,0x1545502a04210942,0x520c2f4cab9e2529,0x48320c65515465d7,0x55c155156cd540d2]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x4,0x21084221445d0446,0x9259f212d090882,0x2088b424c12d0da1,0x22088b9a4262d0b9,0xc4c5a17391685d6b,0x51686d0e0b16d318,0x46518c8321c8318c,0x65115532cedbd564,0x55515a854c0b4108,0x42b3e21088830bd2,0x84211102110844c,0x8c25d3264525156b,0xc8c0d8319178d062,0x1946520ce420c631,0x8889956ed4cb3b75,0xd443d57055453037,0x8421084221888904,0x2159f10882208425,0x8825294a65e7b43,0x7b6d0dc1b434b5b6,0xeed0b04508421084,0x42887a088c124b9e,0x425a1212ce910445,0xa12608475a9bc644,0x1098b42e722d0930,0xe73b16a516851686,0xd090d172318c6429,0x6216641884a0c67,0x188398c655b3532c,0xedbd50215514c530,0x3784212848310b10,0x80220a22308c25d3,0x201f25156cc8c0aa]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x1c2109c623f8,0x5d0818e4ad8c65c1,0xa5af6041929439c4,0x9d0e24aa739c475c,0x8339c8236640891d,0xbbb3acb3acb3acb3,0xb706ced2ceb04340,0x2420001c0001c47,0xc8e8000011900982,0x6098260ae08a96be,0xdd86788421084441,0x1b2088c8acf88423,0x8967c421384631a,0xf1998cb43706d0b2,0xd0dd9bc3886d0b04,0x9446120420089425,0x9b3c80949455bb2,0x5020042108422188,0x2109022509425d32,0x64525156ec9409e3,0x190641948320c833,0x8c6318cab76aa59d,0xb7aa046aa2a8aa05,0xe98c831946419c84,0x18c655bb532cedbd,0x511755c15514c0af]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x906,0x26621084211106bc,0x6410844bce4612e9,0x92e0928ab7646062,0x8567c42108967c4,0x24084426a4612eb9,0x2e0928ab66460582,0x1178d08421084133,0x4190641906410d6c,0xccc35afb3bc34d70,0x4d4330364c63190e,0x319062628408c631,0x897aadda99676dea,0xae0aa8a629819221,0x842110c41084831,0x31108022308c25f3,0x25c125156ec8c0bd,0x108421088625e410,0x8567c4220882b4e2,0x12844b3e25294a65,0xe7b4375ed0dc1b43,0x4b5b6eed0b04a842,0x120c494021084210,0x844b48835e320044,0x84462308c25d325c,0x125156ec8c0f2108,0x42709422308c2309,0x70494c536ec8c080]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x3845,0x24a389c514ce739c,0xe338a099ce276671,0x43b77675967706d9,0xdb83676967596758,0x21c215cf10842111,0xc617a41084470848,0x2308c260d25c1252,0xd7dbb23034c8e208,0x84108841109c9048,0xbce8b828622ecd9d,0xb768621816a47104,0x4108841109f9048b,0xce8bd68b828bb367,0x6dda188605b08421,0x844314120842b3e,0x2110441084a112cf,0x894a529979ed0deb,0xb43706d0dd9b5b6e,0xed0b04948e208862,0x104427e4122f3a2f,0x5a2e0a09ed9db768,0x6218162210842113,0xb93b20842272211,0x1c4108447104e739,0xccbcecbd7826e0e0,0x926f826ddb182282,0x138021084210842b,0xcae5388c25eb25c1,0x2508cb3b6bc8c0b9]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x842,0x10844315720842b3,0xe211044159f10942,0x259f1294a532f3da,0x1baf686e0da1a5ad,0xb776858254210848,0x3153108421084225,0xa441af190422308c,0x25d325c125156ec8,0xc0dd109c25088554,0x979c975c970494c5,0x36ec8c0881089688,0x57f44250844a12f3,0x90a8933292e0e11b,0x7646056dfd439d80,0x6fea1c54d4e539c8,0x738d846ddd9d659d,0x29f676e9d9db8367,0x6967581f44210842,0x151462929e822304,0x92d79096849686d4,0x910441098b524220,0x88222d0931676ce8,0xff262d0d9db3a8b4,0x3676d6a2d0da129a,0x3382114510842108,0x44b9e0210979c8c2,0x5c125096ed0c2302,0xbc8e709ca3617296,0xcbd770696bd8c06e]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x20c4,0x1108221044122f3a,0x2e0a188bb2ab7686,0x218134845e312057,0x8c46420d78d08720,0xc84110e22108420c,0x5bccc35c1630d764,0xd6bccc101216d238,0xb591044169210b39,0x1c59548220858504,0x415f239c8711b2c7,0x6ed8c2bb7058cbb3,0x7658c13010842108,0xc8108882c2210802,0x232461184b824612,0xec9b109181862108,0x42111057c8210acf,0x984211044159f318,0xc665e7b4256ed0b2,0xd0dd9bc36eed0b04,0x2c97049914842110,0x62ba822184b5e4b4,0x24b42ab5a4b428b4,0x3734ad92d0908822,0x968498b4209d4a4,0x5a12614a45a155e1,0x45a145a1b425646c,0x421084221882109,0x211184612f992e0,0x928ab764605198c6,0x419c6419ce318c63,0x15731956ed4cb3b6,0xf55705545314c0c3]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x8421,0x442105f50e41106,0x420c5ed082210842,0xd6eccc3179b3ac3,0x2f350cc0f110842,0x108862f64108567c,0x4220882b3e2159f2,0x882b3ea5294cbcf,0x687fada105b68696,0xb6ddda1609a9084b,0x424c8a422145e504,0x460925af25a1b424,0xb4242208825a1262,0xd092d092d0a2e692,0xd0a2e692d0931685,0xce45a1261ce45a17,0x5ad45a145a1b425d,0xc75442108882ce23,0x8421088445c3208,0x44612e09184612ec,0x9add91819a211842,0x259f1084410885d4,0x979c99148c25d935,0xbb2302ac42738b28,0x844108422e64322e,0x190022e24bce4b82,0x461184bb3676dd91,0x81ca210844110421,0x9421088c2309704,0x8c25d9b5f6ec8c0a,0x9108423204211042,0x1089764976497048,0xc25d935bb25d90b0]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x31a,0xe798ca329c65210e,0x411f318c6318cabc,0xea632ebab22aa8ab,0x5ea606ea064a1c64,0x50631e8320c6350e,0x316a320c8720b099,0xc6711d318c42cc62,0x6d9b18cb7a0c6e0d,0x28c609a084210844,0x110421284461184b,0xa64b824a629b7646,0x520842139c630ec,0xbaf70594b5ec0637,0x39c830ae329c8219,0xc67183b776759676,0xded9db8367596769,0x67581a6210848317,0xd1084210acf88444,0x1af1904221184612,0xe992e0928ab76460,0x71084a108967c424,0x88604979c975c99,0x149455bb23028442,0xb3e2108421104410,0x84410885fc979c99,0x148c250d6ec8c0be]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x318ca418c8338c,0x631956ed4cb3b6f5,0x5705545314c0a442,0x1ca32108420c8320,0x8a41a86b766a3ade,0x9ae09a86a0569b93,0x6f6eedd9ad9a8da9,0xb33626b76ab666b7,0x6a35f6cedf9adda8,0xd69ab51946518c49,0xad79a9b5e60cc58d,0x5845448d4c34e694,0xd19a15294a531467,0xcce99b53146654c5,0x19732a64c8c4c632,0x906419c632adda99,0x676deaae0aa8a629,0x812a210842110c2f,0x482808567c422088,0x2108822094a55cf5,0x319686ebda1b8368,0x696b6ddda1608f08,0x42738c5884220042,0x10acf884225a4310,0x2242225e725f323,0x970494b3b6ec8c1,0x310842518424084,0x22509425d725c125,0x156ec94094421084,0x3946419065190642,0xc4720d6cccc332c,0xedf335c1350cc0cc]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x18c6418,0xeba8c8318d320c32,0x50624e6718c632ad,0x9a98cb7aab82aa29,0x8a60741e73ca831e,0x34190784c724de99,0x6419077cc2a0b49,0xafe98ee98c631afb,0x7ec632de837e528c,0x609621c76d0831d9,0x41908419063ae641,0xc754d6eccc65bd3,0x5c1350cc0cf318c6,0x328ca328ce321074,0xcc841d1321073d56,0xed4cb3b74d4c55c1,0x5514c0e871cd328e,0x5994651c9339c595,0xce7394638ea31c55,0x18e19c137ea52946,0xb6ddb2e9b180cee0,0xd28c609ab90e4194,0x652946f4c6529cc3,0x576edcc731d705d4,0x7302a4c632908320,0xce318c655bb532ce,0xdbd55c1531545302,0x9108720c83210841,0x908410c6ecd6eccc,0x75d3373b350cc0ae]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0x420fe9e7338e,0x6a8ce41ee739c82d,0x66719ce7210699ce,0x416671b9b7767596,0x7706d9d659db8367,0x69675828e63f6832,0xc7950639ae320c8,0x320c8b90824ce40e,0x6718c631b7b76c63,0x180eee0d28c60872,0xc81506420c80d08,0x42106410c804d6cc,0xcc75bd35c1350cc0,0xbf3208651906419c,0x8720c6318c631946,0xcd4cb3b6f540e547,0xfd54530348fe9fb4,0x19063c6831cb5190,0x6419063dc83f2671,0x9c6318c6d4d8b18c,0xb7a7deffd28c6087,0xa1c7d506420c7cd0,0x841106410c7c4d6e,0xccc75bd35c1350cc,0xbf3190631948320,0xc8338c6318f79956,0xcd5465bd55c15515,0x45503090e3da8418,0xf5a108419063c264,0x1300a0c7a4d6eccc,0x65bd35c1350cc0da]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0x4210842,0x2191d9042159f109,0xc22084222af1904a,0x5294c65a1baf686f,0xfda1a5adb5f68582,0x32675cf319573cca,0x328ca320a3a0c631,0x8c6522f531975d5c,0x55156bd4c0dd5237,0x51946518f7a8d73d,0xc6bc6a738ca7294a,0x5294a55cf52ae7b1,0x8cbaf6b796b696b6,0xdfdad6094a84a539,0xc228a63194a318c8,0xe54a5294a75e7b3b,0xfe5d6bdd915dab5d,0x6bdd6bc3d4427204,0x246ec44ac65c1a5a,0xf603198c65190671,0x8c6318cab76a659d,0xb7aab82aa298a605,0x2291aa33529c8c54,0xe529c8bd4e539465,0x5e1314332916a915,0xa94a52914a94a529,0x4a5314a522712775,0xe744ae5394eb776a,0x5488dcabceab9f69,0xcc3a8b7bb1494bb7,0x6ab66e256eb5a885,0xfa1d436e7388aba,0xddb9ceb42ec6a865,0xbbad9baddbad6bb,0x1abad9baddb996ed,0xd6b5c85509a1123c]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0x21084,0x4185ea08825c3212,0xe1a0882208822088,0x2294ab9ea632e6dd,0x7b9b706d6dbbb9b4,0xb9ac1241084e1084,0x220842159f10844b,0x486208979c97cc8c,0x25c1252cedbb2303,0x7900108441128461,0x3679399918ab7646,0x3d89ce5290e422f,0xeb908d5983597069,0x6bd8104655cf328c,0x655cf328ca322feb,0x906318c632919a98,0xc62ae0aa8ab5ea60,0x7108421384215e31,0x8881104210acf88,0x42482451af19044b,0xce4c1a4612e09296,0x76dd918224210842,0x110c8fc8210af188,0x48f486bc641084a5,0x104a5294cbcec65a,0xdb836b696b6dddad,0x608f19d73c4a3195,0x73cca328c8292831,0x8c631948c54c65d7,0x55ff55156bd4c0e3]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x18c83cc6318c84,0x5c33210934c84249,0x55e755bb75d35315,0x705545303550817a,0x6319064190abc683,0x20c832148b866319,0x46318ccbcf786ddd,0xade1b786e0de1a5e,0x1608f800831c3000,0x92c0002471,0x210924579c4c15d3,0x13057045455bb0df,0x1090638220084210,0x84225aa30840100c,0x62308c25f325c125,0x156cc8c0dc000000,0x120e7a3937e0,0xb4e048e6400,0x5c40010000100c6,0x65e7631974c1edc1,0xa52d7dbb13813882,0x2088220882209179,0xd17ad170514b3b6e,0xd0c4302a9083185e,0x990641906419170c,0xc8320d78d0a52ae7,0xa8c83198cbc375ed,0x6dbbbc3706f0d2f0,0xb04908425a1b1084,0x428dda084b3f6210,0xbf908822088b4244,0x8a4220882131ae09,0x739168498d5ce45a,0x1263545a14243162]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0xe4aae5394e525,0x3729d825573eceaa,0xf0bacee2cea9d675,0xd6b6cee1d67dce73,0x9ceb42ec3ad6d9f7,0x3ad0bad6d9f75ad7,0x3b16a5d685d6b6d6,0x8f71c1318c6428c6,0x41928a0ce31956ed,0x4cb3b6f557055453,0x14c0b41084210886,0x2084832511088c23,0x974c97049455bb2,0x302b842418e38842,0x109279108b864009,0x2592f392e092e991,0x84a2add9181aa210,0x842111074c8210ac,0xf884411042110441,0x18c6332f3da1b836,0x86e9da1a5e1b7768,0x582282120c714421,0x8493c88424d2004,0x91c979c9425d3230,0x970556ec8c0d5108,0x4240842128c21084,0x23189425097ac970,0x49455bb2502c8421,0x842220e89042108,0x4640845cc8220882,0x208c665e7a519994,0x1fdc1b5f6ed8c102]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0x6320,0xc83290641906700c,0x655ab552cedbd571,0x54551540ad319063,0x28c83390801bc611,0x8c031956ed4cb3b6,0xf5495d5a65545303,0x4884210844292ba0,0x88c124b3e425a121,0x10441116849824ad,0x910445cd2131685,0xce45a12624e722d0,0x9308b428b43ac162,0xea63194641906718,0xc632ad9aa9676dea,0xae0aa8aa2a814821,0x8421110617a2208,0x42220422509425d3,0x25c125156cc940bd,0x1080c63389569a6d,0x80866319570d0051,0x9573d46520c87200,0x630006f18c632b4d,0xa98cbaeae2929aa8,0xa607d0842708578c,0x2108567c4215e52,0x288225e7260d25c1,0x23094b3b6ec8c0df]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x421084,0x2219309042159f10,0x8822084220892129,0x4a532f3da1baf686,0xe0da1a5adb776858,0x2322120c97442108,0x42112d220d78c821,0x1184612e992e0928,0xab76460670840140,0x4410882508897c9b,0x2c975c9c25314dab,0x2302944080817f44,0xa10842250972c896,0xc99949cc236ac8c0,0xa6721cec037f50e4,0xbaa729ce400de738,0xce700d846d5d9d65,0x9d4b3677f2d9de59,0xda59d60889084210,0x896d18a52ca088c1,0x24b5e425a124ad49,0x10441098b5242208,0x8222d0931676ce88,0x745a12625676cea2,0xd092d6a2d0a2d0da,0x129a354030902108,0x942509b3c9c25156,0xac94075108421088,0x6208424089425097,0x4c9c25156ac94098]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0x2816ac0a026b009d,0x67ccab56a05b332b,0x4da9d6fd4e119465,0x195784c212b08aac,0xea934884a5294a4c,0xea53142b4a85294c,0x52932a94a4c635c0,0x30902108422,0x509425d32709455a,0xb25024cc63190641,0x9c641908338ce718,0xc6318c655b3552ce,0xdbd57154551540da,0x2042208421,0x844bb24bb24e118,0x4bb26b564bb215e2,0x1084014044408821,0x440080225d925d,0x92708c25d935ab25,0xd90cd42004411087,0x88220004110003,0x9c8220d6acd764dc,0xb3ac35d935d935d9,0xec1084210886208,0x424080461184ba64,0xb824a2add9181466,0x3190651906700c63,0x26131956ed4cb3b6,0xf55705545314c0b9]) = true := by decide +kernel
theorem c304 : R 304 8 (p64 [0x100f0,0x100f0108420c6413,0xa1064f26b56663,0x2db9b86a19817a63,0x20ca41906419c631,0xc655b3552cedbd5,0x5c1551545502cd0e,0x4ee84193aa006f21,0x64e684200641937,0x9904000c9c4da6cc,0xc65bd370d43303f0,0xc6418c8326f520c8,0x320d7f4c6218cab7,0xeaa32deab8aa2a8a,0xa063a940328ca700,0xa71806518c64da0,0x294453ad5d9dba6,0xea3b8ea3a8ea0700,0x1000000842106419,0x452108350d6acd4,0x75d3370d43502c4c,0x632906320ce318c6,0x55bb532cedbd55c1,0x5514c53029108328,0xc801bc8119084010,0x601904000d435ab3,0x51d74cdc350d40ca]) = true := by decide +kernel
theorem c312 : R 312 8 (p64 [0x20,0xc9b400b000000000,0xc6118541,0x50574c5c1505455a,0xb0df00000003c000,0x896002c000002000,0x8000294245c3,0xb46cb476ded1f2cf,0xdabb474b9ac11c40,0x842208942309b3c9,0xccc8c55bb2301d88,0x42110617a8220842,0x5c34110441104411,0x4529573d4c65cdb,0xaf736e0dadb77736,0x973582322108c200,0x842159f10844b486,0x208979c974c8c25c,0x1251d6ec8c0c9009,0x4e5000a7280a109d,0x8a400209c9ec4273,0x800209d8d5c2b3ee,0x75ab73ad6b8569c0,0xeb66e769b3388eb4,0x2e763573840739d8,0xd4648c0419065010,0x641900719c0018c4,0x32ad5aa96758ae2a,0x8aa2a818a6020c83,0x2808320c8000ce01,0x8c621949ad54b3b6,0xf557bd54551540d1]) = true := by decide +kernel
theorem c320 : R 320 8 (p64 [0x10,0x84212942c288ef9a,0x615a732944a88431,0x942d9d2094a2080a,0x5294a508045293f8,0x8288421084212872,0x28520ad38b021430,0x2b3a2c1242c08581,0x882248581088220,0x89686ce8a10b3b67,0x53e8a23941b94e53,0x94a05d655a77293f,0xd9d55e1759d4fb67,0x54eb59d83acebad6,0xb9ce759d0739d6b5,0xce93ad3dad73ad6d,0xad1eeec5ad741d6b,0x5d6b46e4c6319064,0x3906519c6318c632,0xad9a99676deab8aa,0x298a605ba10ab628,0x35b141906b628718,0xc832148b8e651957,0x3cc635b135cfb7ec,0x65adb6f73f973e97,0x3d82540f001e003c,0xc805a5000000,0x9035c00b0002000,0x2008c946cddbfb3,0x6cc5b7b37cb37463,0x4ac021090000000,0x308421088611044a,0x1284ba64e128ab56,0x4a05d88401204210,0x80280844b4861104,0x2000000189425097,0x4c9c25156ac940df]) = true := by decide +kernel
theorem c328 : R 328 8 (p64 [0x2,0xfe814a898c51acbd,0x2a16d5b019400000,0x2d3884004000,0x4000000100002,0xaf289d2b972bdb2,0xe4949e2d5b1820a2,0x1084212911094791,0x46904216052b5221,0x88215a580842110,0x44c0aced9d10e4c0,0xa44b436749815a32,0x59d5162b86320c05,0x20d6c44035a74080,0x2018c201bcab7ea6,0x59db7aae2a8a6298,0x1b82320d6c442008,0x422308c2709277f2,0x5156fc8c09500000,0x2080005a710,0x4260982b6e2e0a8,0x2b7e460568842108,0x441089200a021084,0x108401080012550,0x880011418600acd,0x88566c42b37012ad,0x698966c5e80acf88,0x42108865124b362f,0x59bc92215a310943,0x9044b362b522b362,0x208966c56948a4a6,0x2b4b66d4c52811c3]) = true := by decide +kernel
theorem c336 : R 336 8 (p64 [0xa0830d711000008,0x220844a1284ba64,0xe128ab664a056800,0x403204211284,0xa12e99384a2ad992,0x811c630106501064,0xc617a232a,0xd9aa9676deab8aa2,0xa8aa061084210842,0x159b228569602159,0xb1094b8844112428,0x59f53a2b3e210882,0x24850b3ea6c50111,0xd824569ecf92dfb8,0x5083ad0b94c8c800,0xd69cc6320c6500c0,0x421c852aa318c631,0xad898c655ab53197,0xb557a54a25545304,0x40270042bc60008,0x4000042bca050904,0x612db93846129676,0xd791819a00400005,0xfd000000004252e2,0xb9625222cca2e0ad,0x5b18160000000038,0x14a8000b4e00,0x17f456ac4c128f,0x16fb1704a1d8c0d9]) = true := by decide +kernel
theorem c344 : R 344 8 (p64 [0x7800f000,0x320169c00000024,0x2a3002c000800008,0xc230bdb376eecdb3,0x16decde99b374630,0x4880000802019065,0x462108021088c230,0x974c9a649455b323,0x2e000003c000002,0x47800002c000800f,0x5280010046bc,0x766d966edbd9fb57,0x66f966e978582422,0x10842108566c8414,0x2c21484210882248,0x5092a11084245842,0x8484221081924281,0x1c490ad3a2d61350,0x18c831806419c842,0x8c6318c655b3532c,0xedbd529f57154530,0x308566c42b362109,0x46259b1785810842,0x110ca7c966c5e10a,0xd18844112cd8ad48,0x84ab5371c42b4b66,0xc8a2024b362b4aab,0x536a462042212421,0x104a21242240ca53,0xe421044c10441110,0x2210841114426036,0x631806420ce518,0xc6318c655b3552ce,0xdbd57154551540b2]) = true := by decide +kernel
theorem c352 : R 352 8 (p64 [0x840120d6c4,0x40178421005e1004,0x61005e25ab2308c2,0x4d2514c23035480,0xb560202c0011ca20,0x2c2259b219573c82,0x259b11304208966c,0x822608221044556a,0x208966c8252884b3,0x6422a9162318c641,0x90e419467195398c,0x6318c42cc632a355,0xb3532cedbd504955,0x14c5303c90855b14,0x1ad8a0c835b1438c,0x64190a45c7328cab,0x9f6c55298d6c4d6c,0x4d6c6e7db3632d6d,0xb7b9e11ee7d2e7b0,0x5701e003c0078000,0x1900b4e000000120,0x6b80160004000046,0x11884d9bb6766d98,0xb6f66f76d9ba3182,0x620f001e00006402,0xd2800000048b8ea9,0xd5280169c0030000,0xf081e11883d9be43,0x66d98b6f66c22d9b,0xa318290200000128,0xc241953888210042,0x84011053188c23,0x974c810c9455b32,0x303ac00000003201,0x694000000245c7b6,0x2a9400b4e0038000,0x5a7100466330cc5b,0x7c041c52f0f21122]) = true := by decide +kernel
theorem c360 : R 360 8 (p64 [0xc6418c03010e421,0x46318d6c4c631956,0xcd4cb3b7b54ad55c,0x5514c0d731906029,0x6b62201ad3a0400,0x8063111100de55b,0x3532cedbd5715453,0x14c0ec008c835b11,0x8021088c2309c24,0x9c25156cc8c09400,0x2080005a,0x71004260982b6e2e,0xa82b66460568acd,0x88566e0210946259,0xb17a02b3e2108422,0x195a92cd8bd66f24,0x88568c42208966c5,0x6a4422085696cd91,0x443c966c5694966d,0x4acc674421084412,0x884908569cca56a4,0x2104411040410442,0x10821008422b10da,0x210842110a5668b1,0x2d3a08ac484b4242,0x59d222c482084238,0x88912082410e4489,0x413168486bb0e83,0x9d6b4548000114eb,0x5a4112cf88040008,0x2259f20892200022,0x104455e023882259,0xf209ce202c2259f1,0x1ce2124422ad156]) = true := by decide +kernel
theorem c368 : R 368 8 (p64 [0x566c42b362109462,0x59b178567c421084,0x432bd259b17842b4,0x6211044b362b522b,0x3766c44b42215a5b,0x364525715a5b364b,0x362b523322110521,0x8825109210a0652,0xbd21082208822108,0x8b42221082210442,0x1301d00800100000,0x8020005cb15a580,0x100001004000202,0x2142cfe830,0x40100008a8840b02,0xd58a1073852c5010,0xa501084280acd909,0x72c5080852108422,0x8921404210a0411,0x2428484221089924,0x2811c49585045a11,0x5856006318063210,0xe428c6318c632ae5,0xa99676deabd0aa8a,0xd42a60618050120c,0x35c4400800100821,0x8972c8c25d325e9,0x25156bc8c0c33180,0x8328083200000040,0x31956ad4cb3b6f55,0xc5515a854c0b8108,0x4210842b36420a10,0x10a4210844112428,0x495d884280882142,0x4ae4422130492428,0x11c28409242b7140]) = true := by decide +kernel
theorem c376 : R 376 8 (p64 [0x2008001190211,0x10b0444108020088,0xca10461184fb2461,0x2ec9b109181b80b0,0x1600008202d3801,0xe0000225cfb8eafc,0x169c000200003802,0x4319866398662ecd,0xafd7624003190641,0x80832106728c6318,0xc635b132adfaa967,0x6deab8aa2a8aa06b,0x403204210,0x894250974c9c2515,0x6ac9409310046108,0x8100022509426cf,0x2709455ab250238c,0x6021065010832000,0xc4018c2f48655,0xab552cedbd571545,0x51540d6108421084,0x2b36420a1010a421,0x8441124280a4210,0x8821424211098245,0x911c490a0490ac2,0x3e031906300c8339,0x8518d6c4c6318d6,0xc4c655b3532cedbd,0x52bd56b75514c0ed]) = true := by decide +kernel
theorem c384 : R 384 8 (p64 [0x1a2a7294835b13,0x214b654652948b8e,0xa5294a53ae5b18e6,0x3bc0baf4ba8eb5e1,0xe6b6d6caae7994b5,0xccab9e6519cb56f1,0xad333ad8dc3328ca,0x52ae7a956c54a55c,0xfb8eafd4a52968da,0xb632d6b2d6db7b5b,0xcb5b418d00000000,0x1c0000000001,0x69f0b89c259e260a,0xdb8b82a098c60688,0x100000000000f28,0x4000166800006170,0x98260adb8b82a0a,0xd7b181ac00004e59,0xa20319836f4d2d7b,0x180d000000000016,0x9c42002000000200,0x80001057944,0xe95cb95ed95e992c,0xbc69b63042c00bc6,0x2f18000320000,0x88b8e000000000,0x84204b244c1704c,0x15d915af3304000b,0x1c0058a00010405a,0x7002d38000112e7a,0xc157e0b4e0001169,0xc00009046d61ebbc,0x331cc3317658c13e]) = true := by decide +kernel
theorem c392 : R 392 8 (p64 [0x2,0x12e71020205ab008,0x1000056fed588566,0xc4272df5a2015af1,0x842112cd8056a44,0x2586220802b52200,0xad49231018b945dc,0x241970880000000,0x1089680c21004010,0x4484c62308c25d3,0x2709455b32303c1c,0xe301c8411f5089b9,0x6c632f4d2d7b01e0,0x69ae3439ca5b2872,0xe1539d69dc8339c8,0x582e3294a7388ead,0xfb67675967596759,0x6779676967582620,0x19000110b5,0x400000026098260a,0xe98b82a1ad985900,0x91ab62b,0x4c000000048e6400,0x1e000400004011ac,0xfdcb632cfdb7b3fc,0xb3f4b9f6ac4b4c65,0xd14318c65e9a5bf,0x602980004196c916,0xeb18cb6fca5ab063]) = true := by decide +kernel
theorem c400 : R 400 8 (p64 [0x3c,0x916941e0,0x19000580010,0x10046bc766d96,0x6ed5d9fb6f66f966,0xe9785824e0001ce0,0x200000000400007,0x942002f180400380,0x260982b6e2e0a82b,0x5f67581e82159f10,0x159db9772c001,0x842109678050112,0xcf80501096480022,0x8028000200a0011,0x2b102dfdab002cea,0xed1650000000000f,0xa5c773c00f000,0x169cce001628,0x8948973898260adb,0x8b82a31821600000,0xf000a72d7000000,0x2d3804e15ab1305,0x8344c17054b3ac0c,0xd5d6650d34089382,0xdfb18ce518c06870,0x2eb42d922e9b,0x56c65b7e5180e60f,0x1e00006402d280,0x2c245c75c2b4,0xc00b4e0008000080,0x23125b376aecdb31,0x6decdf2cdd18c13d]) = true := by decide +kernel
theorem c408 : R 408 8 (p64 [0x46318c8121,0xc6318c65e26318c6,0x5deab66a659db7aa,0xe2a8a629819a0040,0x2800000c00010,0x61185c1c4c1,0x5ed1705415af5303,0x2c169c00b4e002f5,0x6402d3800000,0x481ae005a70004e,0xb8e00180631315e7,0x6af0cc5bdc731463,0x4f01e003c0000c8,0x5a7000000090bc4,0xb000205a7000c0,0x11897d9bb5766d98,0xb7b66f966e8c6093,0x800000040309065e,0x2210802108446118,0x4be64e128ab66460,0x5e03c00780001900,0xb4e0000001217780,0x169c0013800100c6,0x17b66ed5d9b662de,0xd9be59ba31824401,0x100c832ef108,0x401084461184be64,0xe128ab6646059000,0x584200000,0x4225a00400010,0x1004696cb9525,0x6de5cb376ad8c0ff]) = true := by decide +kernel
theorem c416 : R 416 8 (p64 [0x28084210,0x842b36420a1010a4,0x210a022085093091,0x842208921424c1c,0x422109a9242811c2,0x8409243051450780,0xf00003201694000,0x24303002c0008,0x8023133b376a,0xecdb316decdf2cdd,0x18c11c0210842100,0xb4e8019064190452,0x10835cb330d6bece,0xf0d35e9350cc0d81,0x840118401301100,0x40100c200bc4b664,0x612de9384a298460,0x6080000000001040,0x18088001098260,0xae98b82a0ad99181,0x6400008e2089c1c4,0x20002210445fe00,0x1044b3e411240238,0x82259f2090e202c2,0x259f101ce2124422,0xfd14110802308025,0xea200840178c200b,0xc45f64612de92f79,0x28a611818e405804,0x2fb0008e5101611,0x2cd9144111798898,0x208841117c9044b3,0x641130a208966c82,0x52884b36422f714d]) = true := by decide +kernel
theorem c424 : R 424 8 (p64 [0x270040008,0x857944203884,0x612f5938462e4659,0xdb5e460618810000,0x100ca1088c2309,0x6dc9c25314dab230,0x26442019c0730fc2,0xe03098ab2f5f28cb,0x5ec08273808626e0,0x394e730d70002000,0xe713b7311b57675,0x9676dbd9de59da59,0xd659d60808000040,0x8003987b0d000000,0x98260adb8b82a09,0x96bed585a0802700,0x10800140421004,0x2272201884613846,0x12ec919676d79181,0xac21380210842139,0xce23097ac97048c2,0xc8cb3b6bc8c0a500,0x9066062000000080,0x6100421188c23097,0x4c9c25156cc8c0bc]) = true := by decide +kernel
theorem c432 : R 432 8 (p64 [0x10000100,0xec2e00000cac0,0x617161713,0x3113057b45c13231,0x5af6303f4169c00b,0x4e000197dfd05a70,0xb4e013994801,0x69c0010000101ce2,0x76cb6d5e198df78e,0x6190b18272204000,0x40c2ee656ca44,0x2100421118461306,0x938463f6bed59181,0xa800020000000b4e,0x2100000100080000,0x1020001044e44e95,0xcb9724c931dc5ab6,0x303fdc2100820080,0x22384043117b51c4,0x327b3b6bd0c43029,0x421085214842c10,0x8490a02148521484,0x2208921405214842,0x20892140568c5843,0x272609259d260504,0x609432515a94a52b,0x46c8d90e98fea529,0x31db478d6352b478,0xd4b52b42236d0cb6,0x2b1b6321e62009c0,0x100021000200844f,0xc405108c25eb2709,0x7648cb3b6bc8c0cd]) = true := by decide +kernel
theorem c440 : R 440 8 (p64 [0x1995b0fb96c,0xbdb7a696bd8c06f0,0x39ca702d3980a729,0xc67339519ce652a7,0x19ce61aceed5d9d6,0x59deab6779676967,0x59675823601404e3,0xd71084000900108,0x4461184c1a4e1296,0xbed59181700f001e,0x6402d3801e00,0x24339002c00080,0x18023141b376ae,0xcdb31836cdf2cddd,0x963049c000000201,0x9066722108021088,0xc23098349c25d957,0x752302e042108521,0x4842c108490a0214,0x8521484220892140,0x5214842208921405,0x68c5826898245091,0x2ce9242822d0a19b,0x8b1820000000002d,0x3884004000000400,0x200002089f89,0xd2b972bdb2e499ae,0x2d5b182142b46210,0x842c0ad18a444104,0x215a3159bb464110,0x4210ad18a568d9a9,0x44112ce9044d218,0xb8ad2bbe63333151]) = true := by decide +kernel
theorem c448 : R 448 8 (p64 [0x105210,0x8422112d8b149092,0x10a04b3ad6dac908,0x4110801080420946,0x908221044211a888,0x810842108d5d0d55,0xa9a2c48208d4484b,0x424b424411122410,0x4810882225737059,0x208222cea8b44890,0xb428262d094db3b8,0x242ced9d12634c20,0x40008084080ae580,0x210840134f10842,0x159f1004d3402108,0x4cc4a58804b56001,0x18a8056b3ad2c4ec,0x34900200001c0,0x1e000169ca489,0xc268a260b068af78,0xa8263181ba4500cc,0xbca38189880d0d98,0x379463180f000349,0x122feb47b56cc1bc,0xa3180c8080000208,0x80010002d28856,0x9400002d3880005a,0x7108a289d2b57264,0xb92a618c60850810,0x1084d14401343b56,0x214842133b00ad48,0x8401341108566c40,0x133f1084cb4a1880,0x4622015a9633d143]) = true := by decide +kernel
theorem c456 : R 456 8 (p64 [0x720ca56e5b1a,0xddebbd34b5ec06f0,0x390e7363520169d4,0xe05a75390a35b173,0x9c65294e6c36cece,0xb2ceb59b3acb3bcb,0x3b4b3ac120009c20,0x85795c2028,0x84c724bd64e1284b,0x5f676d792d786298,0xc83014835b1100d6,0x9d00100403184037,0x956cd4cb3b6f55c5,0x514c53038402320d,0x6c442008422308c2,0x5f32709455b32302,0x5050908421094890,0x896c921484210842,0xb3e4212429085210,0x8821420211044908,0x98a482221ab89388,0x5210852108425236,0x7714889200a02108,0x4d6c4015a9108021,0x21080210947e2,0x900898a444c00569,0x44d545645810b021,0x9afb5dc224c0bc2,0xc084210acf92ceb5,0x9259b15a9c73f10b,0x2c404410bd01088,0x2260569496752c8a,0xd4e0966eceb53196]) = true := by decide +kernel
theorem c464 : R 464 8 (p64 [0x2120c,0xd9c4000000108968,0xc2008422308c25d,0x32709455b3230330,0x421084210b0420a1,0x10a421084410a10,0x1084220892140422,0x112f8a1226a72485,0x2490dbc48000000,0x2c2100000000,0x2112d00200008000,0x80234ae5ca92b6f,0x2e59bb56c607f881,0x1004000ae580021,0x5000a0e1089200,0xa021080010050000,0x401400215abc5222,0x4804c520059d6da2,0x8c005a7000180400,0x1b4800d8c00009,0xb58ad589826be2df,0x62e3181a0da4ca01,0x817f416fd8d759ca,0x3180d00f001e0000,0x6402d28000002c24,0x367002c000800008,0x2325db376aecdb3,0x16decdf2cdd18c12,0x1102020404080040,0x8000215abb7f8444,0x2b362109b08056a4,0x4250844b36015a91,0x84200ad48802b53,0x84444c0308b65170]) = true := by decide +kernel
theorem c472 : R 472 8 (p64 [0x42108329bd,0x990de4da45e93210,0x8320c895cdc166d2,0x2573705a2d0dcd33,0x8c8b43734ad9b489,0x5cdc16645a173ad6,0xbad0bacf99c6d1ae,0x69ae6dcd1c821084,0x211066ee8b12d3a0,0x8dd4845111686e6a,0x2e69204220889121,0x686efa090b4377d0,0xa448904131684aca,0xb0482957845e8063,0x19060190e7194631,0x9b998c6318cdc556,0xad4cb3b6f55c5514,0xc5303701e003c000,0xc805a5000000090,0xdcc00b0002000020,0x8c986cddabb36cc,0x5b7b37cb37463047,0x2019066e6,0x2108021088c23097,0x4c9c2515ed48c0b2,0x806408421,0x1184612e99384a2a,0xd591812663010650,0x10833717000e2000,0x3185e90cab56a65,0x9db7aae298aa2981,0xb80002c040008337,0x1000000004c13057,0x4c5c1305455ab0ad]) = true := by decide +kernel
theorem c480 : R 480 8 (p64 [0x84210,0x4211ca4108,0x8228973c84462143,0x10c472ceb117650c,0xdb022d3a1178d08,0x30008011044388a4,0x5c742108420d72cc,0xc35e9630d764d6bc,0xcc0fc20d5211c191,0xce0488222e390969,0xc8eb4ea4110445c7,0x239c875cf582afd1,0x71d0585bfe21631b,0xef18cbb37658c160,0x42088021c445c710,0x1169d00401169c40,0x45a7420af8808b4e,0x6c426619bdd9d61a,0xec9986608e800240,0x888b8e210802b4e2,0x11184611bc9184bb,0x26c424605a000000,0x1040002d3880,0x2b084c13057a44c1,0x5d916212302f4568,0xc568c568c4211904,0xb462b0ad1da3e0ad,0x18b02108886fa4b4,0x62b5a3d422b362b4,0x666f62b462110581,0x5a9b4614c862ba4b,0x462f12d199bb8df9,0x5820a4210882310,0x9210ad3909c220cd,0xf48420896bc84510,0x886f241130220512,0x1082218842375137]) = true := by decide +kernel
theorem c488 : R 488 8 (p64 [0xb0,0x41016002d3800,0x111c08008000169,0xc4e73e2416bb476a,0xed1b2d1f30cb4776,0x58c11942104421ca,0x91171c4040d54010,0x2022d3a105a44045,0xa73633330dc630d7,0x64cc33040880b008,0xb0004211ce90882,0x39321084439b45ab,0x4311c63117650c0d,0x205800b000041000,0x400169c000088e64,0x102d389059ed1d,0xabb47cb46cc32d1d,0xd96304380e5c00b4,0xe0001cab93001c00,0x2d388169c00b4e2,0x75e3722e3c4e2cae,0x2ed5e39866198bb2,0xc60958ad1da371a2,0x80ad1c2d58a0280a,0xd19b19a2d58ad188,0x4e2c421110dfc56b,0x476bc42308968c56,0xb46e24422096192d,0x18ad4da370e43163,0x25a3178cc33851df,0xb08500,0x200000004080,0x2159f31a4c9724,0xc95d9b376aed0b03,0xe800120c2222e188,0x4015a71088c2708c,0x2309764d8848c0ae]) = true := by decide +kernel
theorem c496 : R 496 8 (p64 [0xa52108421,0x8568c8414242108,0x4810a121084220a4,0x2849d58844217524,0x8502289215a52490,0xea44c40000000002,0x210000010000000,0x211730004080912b,0x972e4aecc9968ed5,0xb181ea0109ce7222,0x80200040800422,0xe604088200ac2008,0xb899c46138461184,0xbb36771091822800,0x5800122e1de,0x371e000006000160,0x1d399c0058568c0,0x2359bb9766f8c659,0xb659bbb3786d589f,0x48308001000014,0x21080621184e11,0x84bb2462b1091816,0xc00000000016122f,0x183c080000058c80,0xb08178c00f08,0xd78c46bc766d966e,0xf7b306d9bbb366ed,0x7de160a90acd8850,0x10842840568c86b9,0x62f4042159b14142,0x259b142cdba51085,0x14082592490a166,0xdd18a02b364516f2,0x48569498cd56ac50,0x82af0a9d08e202c0,0xb0016411ce82c003,0x9700002238305816,0x1040004058e241,0x6db46e36d1b2d1de,0xf660db477658c143]) = true := by decide +kernel
theorem c504 : R 504 8 (p64 [0x18c8301c83,0x5b1100d69d003080,0x6f1806100de318bd,0x8806f2ad9a99676d,0xea831aa8a6298234,0x8c835b1108401,0x5a71084211184612,0xf99030928ab66460,0x5f00000000001040,0x5a7100021304c15,0xf315e915056cc8c0,0xb3159b10acd8ad18,0x84a312cd8bc2c085,0x66c568c42219d892,0xcd8bd66f248acdda,0x315a310882c0ad4d,0x9b159b159b25a115,0x9b15a5b364517925,0x9b15a5259b53af1f,0x10882910521104a,0x2124215a7210ca76,0x2421044b5e421044,0xc08842208445a120,0x884210445108475a,0x2764210842214ebd,0x1625a7411d690968,0x4844111224104810,0x8822257349045cd2,0x410e448904131684,0xbbbb04839d6b459c,0xb00000000225c3,0x5800b0000410004,0x102d289170ed,0x1b2d1dabb47cb3ec,0xb47766e6b04a0022,0x21cc880000002020,0x4015a51088c2309c,0x2309764d8848c0c2]) = true := by decide +kernel
theorem c512 : R 512 8 (p64 [0xe7390a702d399482,0x29467194eb9ea73b,0x7b576759676ded9d,0xe59d659da59d607d,0x801e0000000048bc,0x60f001e000064001,0x6000400004011af1,0xd9b659bb5767edbd,0x9be59ba5e1609600,0x4833b31000000040,0x308021088c230974,0xc9c25156cc8c0b71,0x85210842159b210,0x5090852108422085,0x908421104284842,0x210c09242811c490,0xad3924876a256294,0x8421084215a32105,0x808421204490a12,0x1084220a4490a127,0x56211085fc921408,0xa248502485613907,0x800f000032016940,0x5800121d980160,0x4000040118bed9,0xbb5766d98b6f66f9,0x66e8c60908002309,0x6bc621080410844,0x61184ba64e128ab6,0x6460540108420884,0x2d3a0082190835b,0x14208a45c742108b,0x8e8420d6cccc33b1,0xb3ac3065350cc11b]) = true := by decide +kernel
theorem c520 : R 520 8 (p64 [0x20180,0x833bf10840108446,0x1184ba64e128ab66,0x4605b80000004030,0x4186b884,0x20084231184612e9,0x9384a2ad99181b40,0x40000,0x42000002000020,0x20a54992f6f2e4b7,0xfd9fdff68581e001,0x80015cb00042000,0x4014000100501080,0x2800502084490050,0x8c38804b560059,0xd77a230a00806141,0x6fd96f78ca3180b0,0xeeed5b2dbf1,0x9460270810008100,0x8101020015bfb56,0x2109db8056a44210,0x56a44015a910882,0x112cd8056a4c1880,0xc77226c0038cab96,0xcbdb7a594b5ec059]) = true := by decide +kernel
theorem c528 : R 528 8 (p64 [0x169c00b4e003f100,0xfbdf682d382d38,0x169c4eb8769c00b,0x4e005a713ae7ae15,0xa600380e718b7b36,0xaf17cf0cc7314630,0x601f5a1c83280a51,0x94a518c65398f5ed,0x9b98e63b8ea39815,0xa0318c830108419c,0xa318c6318d6c4c63,0x2ad9a99676dea833,0xa98aa2981b88421c,0xfa50640108401082,0x1908419f39ad9998,0xeb7a6e1a86606100,0xc6320c041906728c,0x6318c635b132ad9a,0x99676deab8aa298a,0x6066210e51908421,0x8520c452908420d,0x435b3351d6f4dc35,0xd40bb30d9b676fc,0xd6adf2be3b576acd,0x6cd4f85efbdd35b3,0x55b335ab55cfb676,0xfcd6adedbd97aea3,0x28ca61ad7bd5b5ee,0xdccdfd4d854b7d68,0xa98f4de8bcf79aa5,0x2ae7a94c53cb792f,0x1d573d46254c53c5,0x5314f0ee7bc12981,0x18c612146718c631,0x8c633bf55b3532ce,0xdbd571545314c0b8]) = true := by decide +kernel
theorem c536 : R 536 8 (p64 [0x20,0x6da207c0d41906b6,0x2873f15190643910,0x2cce33ae798c6b62,0x635b1318f7c2f758,0xc65bd8137be94630,0x51408b4e843a03a0,0xc841ad8a00841100,0x2190841a029ad999,0x8eb7a6e1a8660738,0xc6418c041908339,0x46318c631ad89956,0xcd54b3b6f55c5515,0x455034408b4e843a,0x1a106802841ad8a,0x819e8420c83008,0xd8cc8421067fe6b5,0x66632de9b86a1982,0x426318c6419f7a0c,0xa338c6318c6318d3,0x18cff556cd4c65bd,0x571545314c0e1421,0x56c506b628321c63,0x20c8522e3994655c,0xf318d6c4c6b626b6,0x373edfb196b784dc,0xfeff73e973d82768,0x73fb420cfe506421,0x1fd08419f6916ca,0x10833f735ab33196,0xf4dc350cc0e903ed,0x7390e729400014e7,0x39ceb626721fa99c,0x87e667216ab9ce7b,0x76ceceb2cedf3b3a,0xcb3bcb3b4b3ac144]) = true := by decide +kernel
theorem c544 : R 544 8 (p64 [0x16,0x6b90065cb632f4d2,0xd7b0150063180833,0x946318c6318c655b,0x3532cedbd55e9551,0x4c5302e04a1bea55,0xcbb96a53a14a9ca5,0x3ad6a84a1194615a,0x9333b339509d5095,0x4a5294a846a5294a,0x5294a5314a55cf15,0xa4203fa108420000,0x8728c832106b6,0x245b68420d6cccc3,0x3197ccdc350cc0f0,0x21103d4e05a7538,0x169d4e721c099c65,0x396bb9c8842673a0,0xf99ce83aa539f2da,0xbb3acb3b836ceb2c,0xef2ced2ceb05a903,0x750681a8320d6c50,0xeb4ea320c87220d9,0x9d064ce82e631ad8,0x98d6c4c645f1dab6,0x318c0dbca518c13e,0x2180a10682a8321,0x6b6280210840086,0x421068266b66663a,0xde9b86a1981ce032,0x86019064390e428,0xc631ad898c631ad8,0x98c653df532cedbd,0x506b54115514c101]) = true := by decide +kernel
theorem c552 : R 552 8 (p64 [0xc630106419ca318,0xc6318c655b3532ce,0xdbd571545314c0b7,0x42008f20ca32106b,0x6280210840100228,0xc842106a1adf9a8e,0xba66e1a86a07488d,0x6fcc6b56605ab018,0x10ec0031956fcc21,0x8423194c40ad7aa,0x1ca8ca3194835af4,0x38d674d0dcc631a1,0xa98c6318c68662fc,0x395460,0x2d38000009c0000,0xa000169d4ab9e25,0x5a765cbc5edc5e9c,0x5316fed6b049c0e0,0x10e42910c5c885f,0x72d983597a696bd8,0x11a035a732ae7994,0x3010885ae442b31,0x8c6318c632ae5a98,0xc62af4aa8ab5ea60,0x7900d69cceb9e650,0xc0421c8518c6318,0xc631950a54c65ed5,0x63f55156bd4c0e70,0x1f6b8c841908b96,0xcbe6cbd34b5ec078]) = true := by decide +kernel
theorem c560 : R 560 8 (p64 [0x108,0x4212942b7e655ab5,0x3ad698569ddc1dca,0x7280eb6665449538,0xca30016748254470,0x14412a22814a511,0x4a5080a52a218be8,0x1084014000106719,0x6420c47390841ad,0x59986659d61b86a1,0x9819404210000100,0x4194641908311484,0x20d0eccc332cedd3,0x35ef350cc0d14210,0x8420c6320c841904,0x5210835bf330cc65,0xb7370d43302d8063,0x18c0000003394642,0x220990887e64216a,0x98c655b3532cedd3,0x5315c5514c0f6720,0x8b4ea720ca31940,0x528ca028c6329cc8,0x736adcc731dc751c,0xc0d0018c60010672,0x8c6318c631956cd4,0xcb3b6f55c5315453,0x2c908023c8720c8,0x41ad8a0084200801,0xc8420d0f4d6cccc,0x75d336ed350cc0e6]) = true := by decide +kernel
theorem c568 : R 568 8 (p64 [0xc022,0xc35c84110443108,0x862188ba68e2ad9a,0x288605e000000000,0x3ca10000000000,0x7288c001802609,0x82b6e2e0a82b7ea6,0x720040000403084,0x8344d10842400421,0x118461184e128ab5,0x6460600000100403,0x848344b10840408,0x422308c25d325ef2,0x5156bc8c0c7320c8,0x35b1119001184632,0x98a63384abbfaa8a,0xb7ea605480000000,0xe530000000003,0x8c2b7e260ade8b8,0x2a098a605e080e40,0x19c1d8ce52d7b013,0x4063180833946318,0xc6318c655b3532ce,0xdbd571545314c0b2]) = true := by decide +kernel
theorem c576 : R 576 8 (p64 [0xfb5084453b97,0x7cd9ca5ab6032000,0x3f80c030856c,0xc590c56f45c16431,0x64353028629e2972,0x9ca53ad9a8cab4e6,0x53f7510cabc265ba,0x412a28a882544f52,0x88a5294a544310e0,0x8081111104,0x4210802111846138,0x4ba64a1ad991816e,0x1000000104443f1,0x8421004461184a1,0x2e99386b66460590,0x10000000421035d0,0x64090432108330cc,0x35b355d3370d4330,0x3040001800021083,0xd722044220c8420,0xcc330d74d56ccdc3,0x50cc0c6108829084,0x41288490850210ca,0x87a4208841104411,0x8420882210980d8]) = true := by decide +kernel
theorem c584 : R 584 8 (p64 [0x1,0x400010443f3108,0x421004461184a12f,0x99386b6646059000,0x584200000,0x8225a00400010,0x8001004695cb9525,0x9965cb376ad8c0ff,0x272cd63306de,0x9a5af63017800000,0x2019067d2210802,0x1088c2308c270945,0x5b32302b04221242,0x1104a1120653e721,0x44c10441122a904,0x42108222884c0678,0x90210844a1184d9e,0x4e66462add9180ec,0x10000100c833fb1,0x842008422308c23,0x9c25156ac8c0b10,0x200806419fc88,0x42008422308c25d3,0x25ef25156ac8c0b8]) = true := by decide +kernel
theorem c592 : R 592 8 (p64 [0x24,0x5c89f5a56487b4be,0x90b20ed2c81b4f69,0x7d697d66e1abc7b5,0x3e713696d4e2d4da,0x58ff6963eda5b369,0x9ccd8ab82d280169,0x400b4be0781e55bf,0x302d3800005a5078,0xf08cf1400f02d2,0x82d48002002d282d,0x2800202980b4a252,0x6516b55abb56a53a,0x3da9ca53adfa8cab,0x56e5195784ca8f26,0x54775475209566d4,0xa5473209566d4a51,0x14a8e2a55e115855,0xabb56a53a37a9ca5,0x3adfb8cab56e2094,0xf54cab9e6546d310,0x4a8d6a8d241294a8,0xce412946554a52af,0x8a6c658c6654613,0x28ca65bf55bf345f,0x545d8b6a328cab36,0x6b5f166d7a8d0cde,0x1bc1772670aa6caa,0xc457b52a5caa52b0,0xab4aa52acdaad2a9,0x498ccb9931d30780,0xf00003201694000,0x243bf002c0008,0x80230bdb376a,0xecdb316decdf2cdd,0x18c11c0000000000,0xf085000200000020,0x800008567d,0x4a93256de5c952cf,0xdabb42c104000000,0x8081110fd442108,0x4015a71088c2309c,0x25f3250d6cc8c0cc]) = true := by decide +kernel
theorem c600 : R 600 8 (p64 [0x50,0xa0210844108966,0xc02b4e2040020400,0x15bfb562143900a,0xd7884015a7100569,0xcd5880c8b626c2b3,0x766ed58acdc2d58a,0xcd8acdc3528acd8a,0x2b36ab4e6b562b3,0xe210842509ea8856,0x8c42208966c52a6c,0xdca110882259b15a,0x5b3723c8a3524b36,0x2b4aabc2a8da3f82,0x14042b5620404080,0x2b7f6ac42b3e21,0xacf89e98052a442,0x15a310942108568c,0x4220844b36200ad4,0x9a71023bc6b17105,0xa9f024ffad583c0b,0x52000253ca505a5b,0x52c05a705a5b5325,0xc169c000005675e8,0x82d482d4f9c482d2,0x82d4d9d602d482d4,0x82d4f9c382d282d4,0x897c82d4800200ac,0xe9a5218159bb576a,0xc566e128c5014056,0x6d5ae4dea4567c42,0x1084433cf17acdca,0x110ad1884a108441,0x12cd8ad2d9b91a45,0x1a3259b15a554755,0x4691b093ecb57696,0x4efad2fa4dc99b4b,0x25ed3da5f5a5f59b,0x86ef36d4fa4ada5b,0x5324ed4da5b4b8b4,0xb66d349a114c05a5,0x2d2d81696d21c1,0xe0014605a7002d28,0x3c0b4a0f000233cb,0x5a907816a41e000,0x4005a5b4ac05a553,0x1694169416944aa,0xc16944a33e36e2b3,0x79572a8a02b3767e,0x488a02b36adc26ca,0xa2b3e210842219e4,0x8bd66e4788568c42,0x208966c56a6cdc8d,0x159b12844519d259,0xb15a5547354671c1]) = true := by decide +kernel
theorem c608 : R 608 8 (p64 [0x10,0xa0214c510052f6d5,0x88567c42159f13e5,0xad48842b462110,0x42259b00a4f8842b,0x46210a6792668056,0xa440148b37220323,0x28c68acdd9f9862b,0x36280acdaa5d9ad5,0x8acf8842108867c6,0x2f59bb5e215a310a,0x6592648a4fd9b98e,0x211044b362b4b66e,0x449146dc966c5695,0x4c54631c7159b98b,0x30c50140566d52e4,0xd2d4567c42108443,0x3e117acde4910ad1,0x8844112cd8ad4d9b,0x93a211142b4b66e6,0x9146d4966c56954,0xc54611b004000802,0x802000000f7c56,0x9600802008020000,0x40401004016059,0xf14856b3f21c1004,0x1605ab15a0001b3,0x109ce17484b18421,0x85a1dbddb37a0f5,0x2c218ce105f70b87,0x947085a5fd9f90f,0x956c9acd8cacfc7b,0x8de256a97b2ed4a7,0x4b95394654b37195,0x73c8250d932af098,0x8254a7549b2094a5,0x485528d7904ab36a,0x5294c52952dc55cc,0x2b36230acd884632,0x986b576acc654b53,0x28c654b351906b5e,0x834a53499318d20c,0xc6318c68be25a2b3,0xf0b56280acfc2588,0xa0280acfbadfaad5,0x884e2c42208967c5,0x6a6cfc9710acd885,0x66c8ab9f2be568ad,0x3d9f956211044b3e,0x2b4f67e4091c6b49,0x67c569dcc745d201]) = true := by decide +kernel
theorem c616 : R 616 8 (p64 [0x210ab6283,0x5b14190a3190644e,0xb51af198c6b628d6,0xa749ad8a35a9ce63,0x5cfb56c65adb6f73,0xd973f973e829489c,0xa874e341a70a0c83,0x5cf44db75a771906,0x44df739c899ceb62,0xebc6631ad89ae79a,0xd899369c137f2bed,0x9b18cd121c794a31,0x83213766ddcf9b3a,0xb6335f56c7573ef1,0xdcfbc76c66acd3b9,0xf78dc7db1bc76c6d,0x8cadb56c632db86f,0xe528280201806f40,0xcb7ec6728c602900,0x3268dab633946,0x241808319404186,0xb910600104000064,0x20cab66a659db7aa,0x62b8aa2981ac2b36,0x2159b1084a312cd8,0xbc2b3e2159bb3621,0x88687a2f59b10ad,0x18844112cd8ad488,0x4410ad2d9b228dd9,0x2cd8ad292cd8ad48,0xc718c0419404186b,0xa0c4320001000401,0x8c2f48655b3532ce,0xdbd5714c5514c0eb]) = true := by decide +kernel
theorem c624 : R 624 8 (p64 [0x8436888d1,0x10425c722d545b14,0x6916c49a45b1268c,0x8411049e6645c342,0x108b636aed8b18cb,0xc36ded8f2d8d0560,0x169400028c005a70,0x2d389c007800f08,0xd6c671cd90004012,0x8e6d9fb578659f65,0x9fe59fa3182520b4,0xa000146002d38002,0x1e003c235b19c,0x335c001284a39767,0xe58e2dbd9f659fbd,0xf67e8c6095294a32,0x9ca8806318d73c46,0x34e51014a392202a,0xd3badfb2dbb98ee3,0xa8e63981e4605a50,0x18169400318c6539,0x3421089b6654f155,0xab65b75315c5514c,0xd907800f0000320,0xb4e00080000800,0x5848d4ef9d2231c,0x7b376aecdf316dec,0xdb2cdd18c1180001,0xe003c03200000048,0x38a005a710000b09,0x1a9db39c40b376ae,0xcdd316decdb2cdf1,0x8c118318c6320000,0x831c5728c6422,0x7799089da635b131,0x8c631c355b3532ce,0xdd35315c5514c120]) = true := by decide +kernel
theorem c632 : R 632 8 (p64 [0x8078004228ed1,0xb41a8c990441a839,0xa5a998cb6e6bde6a,0x19818084210841a8,0xca0c8220d414d2cc,0xda3746db73717370,0x5368d0bd318ca418,0x60fe85d66318eb9,0x956cd590f21dbd57,0x1590d4c56430cc35,0x17a2a632a8999463,0x18ca4198a320d6bd,0x6a226a1e631a869,0x8c631a2f874d0ba1,0x265507328caa0b6c,0xcc665b354f19a2a3,0x28ca33f735afa076,0xbddd99cdab08a974,0xaacdd01b533fe7ea,0x94a52acdaad2cfb9,0xf2a51d5559b54f75,0x4b79ea3d40b00160,0x8202c00780000,0x8910400b00020000,0x2009074ed1dabb46,0xcb47cc5b7b474630,0x46c0005800b01040,0x5800f00001121f80,0x887440080802,0x5a3b5768d968e98,0xb6f68f8c608da108,0x42080479081ae641,0x906420d6c4885aa0,0x220e8b90842,0x10841cf35b3330cc,0xb3b74cdc350cc143]) = true := by decide +kernel
theorem c640 : R 640 8 (p64 [0x780,0xf0000320169c000,0x243fd002d3800,0x200002018c2f6cde,0x9bb36cc5bdb37cb3,0x746304880031884c,0x345ed5b306b3946,0x31a01e00108420c,0x641300a0d454d6ac,0xcc630dc350cc0a30,0x7800f00003201694,0x243fb002c0,0x5a713800100463b,0x766ed5d9b661966f,0x966e8c6090a01e00,0x108420c641106a26,0x6b566632db9af79a,0x86605203c0078000,0x1900b4a000000121,0xfc80160004000046,0x118ecd9bb5766d98,0xb6f66ef7d9ba3182,0x4400028e98c42601,0xa176ad98359ca301,0xcd00f000841a8da0,0xc641300a0d424d6a,0xccc630dc350cc0ae]) = true := by decide +kernel
theorem c648 : R 648 8 (p64 [0xacd88566c42b3,0x7012adf985e80acf,0x8842108867fe2f59,0xbc92215a3109b590,0x44b362b5366e988a,0xcd8882259b15a5b3,0x74bc8a4e22b4b66d,0x4c552d1cf5294040,0x808a574a4403ce09,0x7acc1ace518c08c3,0x18c832906b622018,0x6ea293d251004031,0x8f28806f2a5da98c,0x62b8aa298a607898,0xc83519520d6c4403,0xdb40806100c63c6,0x201bca972a632dea,0xaf7aa8a62981e463,0x20ca4180619e86d2,0x63193788cab7eac9,0xf93edeab8aa2b27a,0xb2786b18c641a91a,0xd6c502a426018c7,0x7cc0351f55bf5319,0x6f55c5514c530364,0xcaa42811dd05bf63,0x19ca3180ba631906,0x520d6c440351f408,0x2018c7bd56fd4c6,0x5bd571545314c0cd]) = true := by decide +kernel
theorem c656 : R 656 8 (p64 [0x56,0x6c42128c4b3760ee,0x2b3e2159b15a3108,0x868124b362f0b02b,0x46211044b362b522,0xb362b364b42abde4,0x51f7259b15a55305,0x6a46501e003c0000,0xc805a50000000910,0x1c00b00020000200,0x8c7d6cddabb36cc3,0x2cdf2cdd18c11631,0x90602906b62201ad,0x3a0400080631f310,0xde55b3532cedbd5,0x71545314c0ec159b,0x10acdc042128c2f4,0x567c42108443405,0x17acde4910ad1884,0x4112cd8ad4d9ba6a,0x211042b4b66e6091,0x47c4966c5694966d,0x54cc678c60210650,0x108320000000630b,0xd21956cd54b3b6f5,0x5c551545503301e0,0x3c0000c805a5000,0x9100c00b0016,0x9c4e000401193bd9,0xbb5766d98659be59,0xba3182420f001e00,0x6402d280000004,0x8802005800100001,0x18464eb66ed5d9b6,0x62dbd9bbdf66e8c6,0x9118c83014835b1,0x100d69d020080632,0x73100de55bf532ce,0xdbd571545314c0e7]) = true := by decide +kernel
theorem c664 : R 664 8 (p64 [0x319,0x602906b62201980,0xa002008063203100,0xde55b3532cedbd57,0x1545314c0ec159b8,0x8566c42128c2f40,0x567c421084434131,0x7acde4910ad18844,0x10ad4d9b98e21104,0x4b362b4b66ea0914,0x804966c5694966d5,0x4fc678c0418ca020,0xc0020c0f0006208c,0xab56a659db7aaa7a,0xae2a8a60638acd88,0x566c568e02128c4b,0x376159f10acd8ad1,0x88443411259b1785,0x815a310882259b15,0xa9159b159b25a115,0x9b259bb8e451ff25,0x9b15a553056a4724,0x51d002d28000b,0x4a081e0002c00080,0x2c0002d389c7f,0x453144c160d13057,0xbc5463047000f191,0x46c1694000000244,0xd002c0053b15390,0x46118fdd9b9876,0x6d8c659bbdf66e8c,0x608f82c005800020,0x80b00169c0000890,0x2c0040000102d389,0x7e6d1e33b46cb47,0x7bf0cb477658c123,0x3010650106001003,0x104654bf532cedbd,0x553755ef5514c0b4]) = true := by decide +kernel
theorem c672 : R 672 8 (p64 [0xb4a00,0x5a50000a300169c0,0x10000f001e11ad8,0xae15a6000802520f,0xb3f6af16decfb2cf,0xf2cfd18c13905800,0xb000041016002d38,0x1121082c0b000,0x80000205a712106d,0xa3b5768d968f98c1,0xb68eecb1826e0002,0xd380169c14af0082,0xd380169c00009d07,0xc169c00039c82c00,0xb4e2008133ed5e19,0x8a8f8df78e318288,0x439d4a40ef29ce7,0x41d703c00000e720,0xb721cfa04e99b6ae,0xceb2ceb2cedb7b3b,0xcb3b4b3ac1250580,0x2080b00169c000,0x8906c0040000b4e,0x2754312104da3b57,0x68d968f9865a3bb2,0xc608c8000a760a4f,0x804169c00b4e0000,0x4e8320039c81c00b,0x4e2708132ed5e198,0xa8b86638c608a011,0x4e69281de539ce82,0xe0001ce40ee45437,0x204e9936aeceb2ce,0xb2ceb2cef2ced2ce,0xb04441e003c0000c,0x805a500000009105,0x400b000200002008,0xc816cddbfb36cc5b,0x7b377becdd18c122]) = true := by decide +kernel
theorem c680 : R 680 8 (p64 [0x85df8421085ad2cc,0x79447842b1c20d3e,0xd5c2b0c210b4250b,0x5a7927b4363d4548,0x7e80008020080200,0x1694420401004,0x10000001001085d,0xf04010b0204b4208,0x200802169f41820,0x255e080002163513,0x85e4581084210a18,0x159b22b8e8ad2d9f,0x10acd8842caa2810,0x44b3e2859fabe2b3,0xe2159f141c214056,0x7c8e432490ad3937,0xbb2a8a107555754,0xd1b684210842d696,0x60ca22c20e961069,0xb09421576169f41c,0x2adc2d69e58d50b8,0xf314e20600000080,0x2d280169400b4a25,0x16941004000000,0x4004010000001001,0xeb020eb420b4e0f0,0x2d389d8d456fdc2b,0x1675c25394253ae5,0xaad5a9d565d55c82,0x759f739ce7555209,0xd67dce739c473aa9,0xb9ce739d6adceb86,0x279675d6754413a0,0xa75ad53956ad4413,0xaa8baa7b9c4139ce,0xa9ae7104e7213738,0x8eb7e2741ce75ab7,0x39ceb862a0ea96e5,0x394e54b7749569dc,0xa886ef54e85cdb5a,0x5a9d2a93072ed739,0xce749d0739ce749d,0x69dcec6a85508bb1,0x6fdd075bf70a518d]) = true := by decide +kernel
theorem c688 : R 688 8 (p64 [0xb4b5df4282,0xd2c2ba8200802d2a,0xab99ab882d380000,0x1696d388d09400,0xf00006820f280000,0x2d282d28800b4a0b,0x4a2522b10eb50991,0xa905a5adf5b41005,0xa5b4f77c1005a555,0x6b35e505a7000000,0x2d2da711a11801e,0xcfc1e1001694,0xb4a0b4aa002d28,0x2d28948a443a5425,0xc6e955a6b3a94eac,0xaa7294eb5ae32af2,0xb94e10156a4cab9e,0x667a61014a1014a1,0x14a44e25300ab4a,0xa5284a8a58842100,0x5000a041089200a0,0x210042e0e0108001,0x50000401400244,0xa2012d5800ca9622,0x42b370b56280acdc,0x2488a0280acdaadf,0x9ad58acf88421088,0x68922f59bc92215a,0x310882259b15a9b3,0x731c42208966c569,0x6cdcc12291192cd8,0xad2a98a96e3c8214,0x421604010ae5804,0x210acd8842140028,0x384210acd884215a,0xb00a041089200040,0x140024422012d580,0x1566a88b30210040,0x1085df0400000000,0xb52210200841d282,0x80216040968410,0x401083a30401004,0x1a7dab0404bfc100,0x100001090f88,0x558d20b021084214,0x302b36455cb15a5b,0x3e2159b10856ac50,0x7084214050208921,0x42cfd5f140567c8e,0x43a490ad3935cbbd,0x48a107557754f19f]) = true := by decide +kernel
theorem c696 : R 696 8 (p64 [0x20011b800c,0x63394b7ec602918c,0x419404186b88c80,0x80611956cd,0x4cb3b6f55c5514c5,0x3034440808408080,0x15cb00042159b10,0x8028085020844900,0x55dc42159b108560,0xc02808566c960402,0x8084200ab78048d4,0x4025ab002ced691a,0x6140421084284056,0x6c8ab962b4b010ac,0xd8855fc50159b257,0xd1577b3ec2442159,0xf159f208967c569e,0xcfd6d140567c8e46,0x6490ad39077bad58,0xa1075ad75671e816,0x4210842840566c8,0xa8522b4b010acd88,0x4268a281044b3e28,0x59faea210a02b3e4,0x70ad3d9f572280ac,0xf91c8c49215a720e,0xd709f1420eb5aeac,0xa397675c0529d6b4,0x8270df5014d0d441,0x3abdbab9b9c4139c,0xead6e739c8bc8275,0x9f739ce709d23adf,0x89d67dce73ad6b9c,0xe15a300a159f1285,0x67c42529d6b5ca71,0x94651ad59955e555,0xc54a52957954a529,0x4a5294a52af288b0,0x10002bb80100020,0x2bdd79002d380,0xb4e0002138000f,0x5a9003ca000,0xf00000341003c2,0x22d109b177]) = true := by decide +kernel
theorem c704 : R 704 8 (p64 [0x7846b9e007,0x800b1a00784e0000,0xb4a250016944ab9,0xe255cfb3ec632cfd,0xefb3f4b3f6bed6b0,0x5341e00006402d28,0x4889600580,0x100001184647766,0xe48d9b662dbd9bbd,0xf66e8c608998c641,0x94835b1100c39502,0x80631ef100de55,0xbf53196f55c5514c,0x530384c080006521,0xd24c632ac5a98cb,0x6eabdeaa2ad7a981,0x4a631906420c6319,0x56255a3746f09571,0x7570557c7568d0ad,0x56f1c12a53ac5a9c,0xa53ac4a8cab9ee53,0x94655e133473080a,0xb4aa5080ab4aa528,0x4a5294a629425663,0x18c8020c0439c831,0x8c6318c6318c8e4c,0x6b62630a355cb55a,0xfb3b7b557a55ab55,0x6bd56bc48d0855b1,0x41ad8a0c8518c832,0x2c39ad8a2c2a8d78,0xcc655cf468c635b1,0x35b135b135b1b9f7,0x2ed7dafb5be06e7d,0xe9b9fab6e7daf18e]) = true := by decide +kernel
theorem c712 : R 712 8 (p64 [0x16340ebfa000,0x10b400bfa000000,0x15fd157f130564c4,0xc17056bd8c0e9019,0xce042bbfa0420d5f,0x58c67296bd80ee00,0x169c42040,0x4124100200,0x8000080274ae5c,0xac8cb32cb98b56c6,0x85004e008100000,0x1092080c215e310,0x84a2308c25b72709,0x4b3b6bc8c0d70780,0x1900b4a0000001,0x22268016002d389c,0x802323fb376ae,0xcdb30cb37cb37463,0x4480000000002d3,0x884000004123d002,0x78420004013a5,0x72e563e4c97316ad,0x8c0fa009c0000021,0x23d01842bc625084,0x25118461184e1296,0x76d791818e000000,0x7000080000000400,0x1e000100001e10,0x8007384c160d1305,0x7bc5415afb3ac10d]) = true := by decide +kernel
theorem c720 : R 720 8 (p64 [0x9c20000000,0x8405108c25eb2709,0x4232cedaf2302781,0x40008020000000,0xb522102008401004,0x16a410148100021,0x7560002c0148000,0x200002124510b,0xb14a000000401000,0x20005a5108008020,0x800000080080200,0x400010016040520,0x4000b4e216351384,0xa80000000002d48a,0x4080898002c00000,0x2902080000000a40,0x8089000052040444,0x862b3e0839c24a01,0x2000000001089680,0xc21084231184612e,0x99384a2ad7918178,0x108404084000044,0xa1184d9e4e66462a,0xd991812800001000,0x1003afe80000431,0x17f40000002bf,0xa2b06260aca8b328,0xb82b5ec608100c21,0x3810bc17f40841ac,0xb196df94b5ec087]) = true := by decide +kernel
theorem c728 : R 728 8 (p64 [0x4,0x44eb000000599110,0x965c579c54130574,0xc4c15c135bb0bb00,0x2c000892d4e,0x900000f000200000,0x599410001780245,0x9bb9766f8c659bb6,0xf66e96c6d5898800,0x892d4e70,0x123800000880000,0x82001610040b377,0x2ecdd18cb376decd,0xf2d8dab1272135a5,0xa642211a41104210,0xda22088219082209,0x65cc8d210845b1b9,0x76c6d5b1973edbdb,0x1e5b1a098884444d,0xf10042108c810802,0x210461284612f99,0x2e09ad9918184000,0x444d5000003200,0x902a0a82,0xa0ae98b82a1ad586,0x300000000000893c,0xec3cd30000041000,0x104001d3880203,0x2f3d28c632e987db,0x836bedd88c010445,0x85402d2800002088,0x138d72cd6bcd6bec,0xedb7370d435af0cb]) = true := by decide +kernel
theorem c736 : R 736 6 (p64 [0x101080,0x2000080000002,0x124f00040122572e,0x5c95256ded1dab63,0x3fc021088000000,0x4084211102208942,0x509425d3270d6ac9,0x40b600000b000000,0x8800000000889341,0x6000022001010040,0xb4772ed1d2d1dabb,0x376ded1f18c11c00,0x84444ef100001080,0x4249e0408401,0x492d082309c230,0x974c9435b32303e8,0x222276880010896,0x880248e000000408,0x4010108230942309,0x74c9c35b32303c10,0x85c2042104021082,0x8849a6421,0x84210924cc35b33,0x31d74cdc350cc0fa]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (appendSafe (cs c96) (cs c104))) (appendSafe (cs c112) (appendSafe (cs c120) (cs c128)))) (appendSafe (appendSafe (cs c136) (appendSafe (cs c144) (cs c152))) (appendSafe (cs c160) (appendSafe (cs c168) (cs c176)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c184) (cs c192)) (appendSafe (cs c200) (appendSafe (cs c208) (cs c216)))) (appendSafe (appendSafe (cs c224) (appendSafe (cs c232) (cs c240))) (appendSafe (cs c248) (appendSafe (cs c256) (cs c264))))) (appendSafe (appendSafe (appendSafe (cs c272) (appendSafe (cs c280) (cs c288))) (appendSafe (cs c296) (appendSafe (cs c304) (cs c312)))) (appendSafe (appendSafe (cs c320) (appendSafe (cs c328) (cs c336))) (appendSafe (cs c344) (appendSafe (cs c352) (cs c360))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c368) (cs c376)) (appendSafe (cs c384) (appendSafe (cs c392) (cs c400)))) (appendSafe (appendSafe (cs c408) (appendSafe (cs c416) (cs c424))) (appendSafe (cs c432) (appendSafe (cs c440) (cs c448))))) (appendSafe (appendSafe (appendSafe (cs c456) (appendSafe (cs c464) (cs c472))) (appendSafe (cs c480) (appendSafe (cs c488) (cs c496)))) (appendSafe (appendSafe (cs c504) (appendSafe (cs c512) (cs c520))) (appendSafe (cs c528) (appendSafe (cs c536) (cs c544)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c552) (appendSafe (cs c560) (cs c568))) (appendSafe (cs c576) (appendSafe (cs c584) (cs c592)))) (appendSafe (appendSafe (cs c600) (appendSafe (cs c608) (cs c616))) (appendSafe (cs c624) (appendSafe (cs c632) (cs c640))))) (appendSafe (appendSafe (appendSafe (cs c648) (appendSafe (cs c656) (cs c664))) (appendSafe (cs c672) (appendSafe (cs c680) (cs c688)))) (appendSafe (appendSafe (cs c696) (appendSafe (cs c704) (cs c712))) (appendSafe (cs c720) (appendSafe (cs c728) (cs c736))))))))
end Cp10u2d3
namespace Cp10u2d2
def R := chunk book p10u2d2 p10u2d3 742 11
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d2 i n := chunkSafe Cp10u2d3.safe ok
theorem c0 : R 0 8 (p64 [0x20c,0x8308c2105fb830dc,0x21604d04b9024c17,0xed7ee0bf705fb647,0x5e182fdc97ae0bf7,0x5fb82fdafd823c2,0x1684a105fb82fdd9,0x8e60bf725eb82fdd,0x991e4c0604ac0601,0x641bad6b4bf208a0,0x86bc608207ebc6c5,0x7a61b5e3d6b4bcfa,0x669d2f1b15e97ad8,0xac0f578f4bd6bf2b,0xcebc6c0e042bc6c5,0x7a5eb62b6cb5e3d2,0xf5afbafbaf1b15af,0x3b28b03e99a5b157,0xe59757e597597499,0xc8422f3918ec9220,0x1d9179c80728701b,0xa0887c92608bce45,0xe72489222f39179d,0x44110bce4603249,0x79d7ac925e75eb22,0xf3af3f08bcebced9,0x6860722f3a181c8b,0xceb9f85cf5f742f3,0xe97ac8c0725fb430,0x3ae7afba17e581d0,0xbcec0ec2301af380,0xbae7ae7a179c8c06,0x85e742f39af81a81,0x9af3af9b1db3baf3,0x818afb817816b038,0x15be5b174d78579d,0x7cd79c0a579d79c0,0x9d79d81d79d81d8b,0xce04abce046bcebe,0x6c0eceebcebe6c0e,0x42bcebe6beebeec,0xec5e701f5f75f76,0x75e15e76303b181,0xc004a86108420c83,0x8c2003b65d901b9,0xcc20bf705fb82f,0xdc21684a105fb5fb,0x82fdc17eed092f5c,0x2cc7305fb92f5c17,0xeecbb6cc72603017,0x6035f71be2108bce,0x461b210840155cf7,0x23440135e7011430,0x9822f39179c84211,0xc8a8d12485e7230,0x19179c8bce45e722,0xf3ae7afb9179d1a6,0x762b24979d7ac84,0x5e75cf5cf5f74689,0x25e75eb42f39180d,0x73d79d79d0bce460,0x342f3ae7afba179f,0x4bd685e7d2f5986a,0xe7807ae7afbb986d,0x73dcb9f2731dae7b,0x803573dcb9ec72ef,0xb22f1cd26b9ec8ac,0x8b2749915cb9ec8a,0xb9ebeec8a016b9eb,0xeeb9ebeeb9f25f75,0xeb5cf92fbaf5ae7a,0xfbae7afbae7afbae,0x7afbae7c973d7dd7,0x3d73d73d73d7dd73,0xd7dd73d7dd73d7df,0x4bd6b9ebef25fb5c,0xf5e75e75cf5f75cf,0x5f75cf5f75cf5f73,0xbfb5ad6b5bc01200,0xfe65984575401400,0xed6639b5991ede63,0x9b2fdb03dad6f323,0xaeaaf5b2eaeab2ea,0xf3afdf991d7557ae,0xcbf6baabce002c06,0xca365fb5f75f71ec]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0xa429,0xa525eb14a4c3625,0xd512e8934403b24b,0x4c1424c22210a429,0xa52109734842485,0x1485210a4211044,0x90a0294b82909754,0x5226852108840392,0x4850900e91c490a0,0x490ac44c25d19328,0x8a425d192f589736,0x5c1484ba2e5f7531,0xd9174740ee25d793,0x88b0212e8897344,0x212e8e08a06322e8,0x8975c5c12e688426,0x312e690445d1102,0x6897444ba225d15d,0x161b12e8ae8f0808,0xa25d112e8897448e,0x2f22e889764802a,0xe00d22e8afaaf089,0x765745845d110049,0xaf30183aae6ae883,0x9ae6f17457341c41,0xbd7d41b57358ba20,0xd785d1e2e6b8fae8,0xae6afa832830afab,0x1735b4d80f8b9a0a,0xeba2c06bcec06bea,0xc60304b5d1e2e8b7,0x4af3821ae8f17d40,0xdc0b57d58ba2036b,0xeac60300729b2109,0xa268842117d50ba7,0xa468922689a21084,0x4111a2491a2489a2,0x688bf24d2178c9a4,0x6978d8ac92d2f590,0x884303a3449697ad,0x1a24973d73d1a263,0x40d28d1248d11755,0x1ad2f5917557558e,0x49489224880cf25e,0xb2725c2488076e60,0x3531da19a6117864,0xc2242138461b2110,0xa06506306142e9e9,0xc22f09384055211,0x441180d0c202493,0x846e9430d93885e7,0x4103f2710e42f39,0xad0c200cb9c85e,0x12310c4002af3801,0x9599084d599fc9a2,0x10845f542092b32f,0x9344d108422088d1,0x248d1244d13445f9,0x2690bc64d125a61b,0x211087cb46892468,0x92d02fa173d1a249,0x1a26340ba8d11755,0x1a302de81648765c,0x930dca5292eaae68,0x2be81574c9308c97,0xae4bd6ba2ca325eb,0x60705392f5e97ad8,0xae525d596a4bd7a5,0xeb92fdaf5823aeaa,0xe8e979c0a74bd725,0xfb5e7693d2f5c97e,0xf4bd6baac7246a29,0x84baa25d5108426,0x312ea8a44411754,0x5612ea897544214a,0x441117545612ea89,0x7544c06260312eaa,0xe6b2e8a4baabd645,0xe712ea88425d5149,0x7541448802722ea8,0xac464523018991c9,0xa4027917574bd62b,0x497ec8baa26472bd]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x29a64,0x13212e12ab9ea72,0xe78973c24c0a82e7,0xae7aeda973d4c262,0x5cf801420000b9eb,0x9eb9eb9ebbec6322,0xaf0b22af0b22f191,0x68c8abc2c8abc2c8,0xabc23c4e091729d0,0x530bb94e5047b94b,0x9ea6135cf82a0e5c,0xf08d5cf53973dd07,0x41cbbee739ce72ef,0xb9ce5df761cc5fd6,0x2f4afbf17dc22d7d,0xe8beebbabeec1d57,0x44b94e53977d4c2,0xee5043b94b9ea613,0x72e7ae7842ab0b9e,0xa72e7b9cec3b0e73,0x9cec3977dcbbee72,0xefaefb19ad785875,0x7dd7cd7de8beebc2,0xbeebc2beebc23e62,0x1084210848210581,0xb02108442608210,0x8424604410848210,0x586bf5fd5e761f5e,0x77495e77375e75e1,0x6075e15e75e11751,0x842108420837288,0x2081c03f88581084,0x222e7aef90421084,0xec088210b0e72ef9,0x586756755e76095,0xe7e2f3b3aaf3af2a,0xfbb179d9d46a8529,0xa429084212e8e01,0xac84248501485210,0x8521104490a02949,0x7ac5292f58a42948,0x1f44baa25d15d16b,0x92689807b07924b4,0xbd628497ec521484,0xbaa2913429084420,0x1a924281173c9214,0x921589905292f58,0xa5261b1485212ea8,0xa44d0a4496982849,0x8445290a42908421,0x6084248501485210,0x8422089214052148,0x4baa291342908442,0x19924281003c921,0x40921587e0521485,0x21484baa29134291,0x25a6084294997c42,0x109734842485092f,0xd8a4290842110449,0xa0290a425d51489,0xa148422118ec9214,0x8e24850248561ce]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x6186099,0x417e65194baebbe1,0x7a60b5505daef994,0x17216ea328ca5d75,0xdf305aa8c16215e6,0xab5324852aed9bc,0xa0975294baea5d75,0x294baea08f52821c,0x2cd7758c62f4806f,0x2945e15e16309357,0x3da65ca7284e5df3,0x2985d4e5df509cbb,0x263282c54e308412,0xa21284a5294a731c,0xc630ebb8ea39785c,0xbc2e60adb9a640cc,0x215ea3000003973c,0xb9f003a0b9ee72e,0x78173d73c4262feb,0x22b0eb22f1915785,0x9168c8abc2c8abc2,0xc8abc22ec632e785,0x6a8ca819d15460ab,0x51946540d0530999,0x4c2665cf5cf5cf81,0xa0b9e652e7b09aa0,0xa6135294a6135630,0xc81b693e2f0af0b4,0x9b05b49af0b49af0,0xb49af08fb29a6592,0x40c92c92b9ea02e7,0xc00a82e7a973dcbb,0xeb9eb9eb9ee00000,0x2e7ae7846ae7ae7,0x884db2cd6c8a152c,0x8ac3ac8bc645a322,0xaf0b22af0b22af08,0xec100cc2e0a70a55,0xcf5cf2408b9e002e,0x7b973d77c0b9ee5c,0xf5cf0a35cf5cf739,0x73c426335b22b0eb,0x22f19168c8abc2c8,0xabc2c8abc2c8abc2,0x36c0800000001004,0x5db1080080000,0x404280000802106,0x1100040040108050,0x8002104282c05d91,0x48412625cf92fec9,0x8765c9524c6035dd,0x6306fc4066109f70,0x4eae7800a1000b9e,0xb9ee5cf5df02e7b9,0x73d73c26d73c8272,0xe7b19ad915875917,0x8c8b46455e16455e,0x16455e16455e119e]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x39c0529,0xc172b9e024002729,0x4c26e5283440e829,0x4c26e52984dca506,0x78000738425cf5fd,0x6455e95cf5e15cfe,0x2e7d173d78573d78,0x573d7846d573d4e6,0x9902e7c00a82e7a9,0xcd32e7003242dc2b,0x4000000122112213,0x18c63187403f94a2,0xf0af0af0aeeb182a,0x2b9ea7280e801507,0x29ca528063180000,0xa5084e0cd7335a,0xf0af4b986dd472f0,0xb9785cbc2240e699,0x7280e8194c2ee539,0x4a700c63324800a0,0xa5084ea3a8bc2,0xbd2ee3a8e5e17355,0xba82380000000000,0xbaebb2212ec80100,0x10040001000004,0x100004004010000,0x425df058165d90bd,0x1484bbee749925e9,0x972549330bbabeec,0x1a952e7aefa94e5d,0xf5394a740c666132,0x94a528427065b97f,0x5785875dc751cbc2,0xe5e172f088ab30b0,0xbc1adcd0530bc184,0x4d0540cc2ea0c951,0x9465182d54666133,0xa2a9925984ca0995,0x294a5294a52985d4,0x106a63b0c762feb1,0x7a58ef8c77463b5d,0xd6307854b9ebbea5,0x3977d4e501cbb265,0x30ba9cbbea701cbb,0x2653977d4600027c,0xc0029405294a229c,0x18ae62f0b0ebb8ea,0x39785cbc2e5e119a]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x4,0x210842108425ca10,0xb02108445cf2604b,0xb621084e113025db,0x10b0e72ef93025db,0xc06cbb1862feaf3b,0xfaf3b0daf3d179d,0x7c57dd8bcec1b25d,0xb1075db1055db103,0x5db1010ff5df0fd5,0xdb5db0f75db5db5d,0xb5dbc077aedaedae,0xdaedaefaedaedaed,0x874aefaef870e177,0xc1fd8bfac61f0116,0x1ba517857c58c1fc,0x10842108420fb518,0x92107ce03dc42109,0x42260501084222e7,0xb09924286184442c,0x294c26490a186115,0x630c5fd5e761b5e7,0x62f3b05af3b32b49,0xb179d83aea107a87,0x9883c573c3bd73c4,0xe1094b9ea6137388,0x10173d73d73c37c,0x405cf82e7ae7aefb,0x18c8ac6456322b0d,0xb22d19157859158c,0x8ac1a9108421083b,0x442728820ebc0748,0x85810842c1173c82,0x1085813844139d87,0x3977c8baa2c340b4,0xaf3b0faf3b0daf3,0xaf8af3d17dda0579,0xda046d9c1cee5394,0xe5072b977d4e5d35,0x71aef870ae7a984,0xdcb9eb9ea72e786f,0xb974d73f0e739ce5,0xdf73974dd873977d,0xcbbebbec6196304a,0xfbb3bafbd17dd795,0x7dd8beec20610842,0x108420dd72892106,0xde036442c0842111,0x73c9214042109c22,0x485010b0e72efbb1,0x862feaf3b0faf3b0,0xdaf3d179d7c57dd8,0xbcec1a484210842c,0xbae1af20d5841846,0x10b4250842d09417,0x6576574f01a785df,0x62feaf5b0faf5b0d,0xaf5d1945b358c158]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x1,0x842109c21124014,0x421080211110802,0x839c4014042230,0x8c2309c2508be2c6,0x11821e2108421384,0x2248028084210042,0x1e21004012840140,0x422091917f48bd24,0x61b2508be2e61182,0x482108421083b5ca,0x1124014042108021,0xd10840108025080,0x280844a12845e927,0x9422f8ba84a0950,0x858108581084e508,0x4250802101108420,0x8420084a1004bae,0x45104848c230f918,0x6c9422f0b984609c,0x847c4211d10841d,0xaa30418b02108425,0x184648b9a210b109,0xff1083ec42207a9,0x3025db1094222e68,0x975d4a0e522e6897,0x5c37435c46d7c58c,0x62f780af2946318c,0x1ff1084212846504,0x1994232a710ca0fd,0x3079904a2094a510,0x4a0d5529cc7318c4,0xae61b751cbcae639,0x826e210842108421,0x1772842108421084,0x212e508981080200,0x94200836c422308c,0x23129186c9422f8b,0x98460a1020080200,0x8020080176c0216b,0xae22aa5df3089817,0x6c022205db008781,0x76c021a05db00858,0x8087fa977cc1fa00,0x7c80000083c4000,0x1400003ad4a0e31,0x282058c6318bd202,0x7ca517857c58c257]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x21084210ab8,0xb0215522854c8210,0xb0210b02c104410b,0x1820882c39cbbe45,0xd372ef9174c5873a,0x945e76095e70235e,0x7a2f3d17dd7b579e,0x8360210b02617108,0x4222854482160581,0xb021104413977c5,0x81630411174c4e73,0x9cc6195e76095e71,0x4f5e75f35e7a2fba,0xf6af3b062c8422e9,0x90844285350ba641,0x4b410845d321173c,0x885d326104211d85,0xf5411ce42e9930e7,0x2174c98630cb03b0,0x4b03b3bb03d17dd7,0x8581d78581d78474,0x4212ef8985c4210,0x88a1492085816042,0xc084b9e220858160,0x985d314716042761,0x7d482739ce630caf,0x3b0eaf38a2af3af9,0xaf3d17dd7b579d83,0x7242108422142868,0x20a0a174c827e422,0xe9908822174c885d,0x326174c4f4845d34,0x10985d3739cbbee4,0x2e9b977d8c607609,0x607021607a2fbaf2,0xb03b181d83b8210b,0x213b108422284e4,0x821605810b021104,0x410b02c3977c5816,0x441130ba6e739cc,0x6195e76095e71375,0xe75f35e7a2fbaf6a,0xf3b067dc26ae5394,0xe5099b974d4262e5,0x2e7a984dcb9eb9ea,0x72e9ae7e1cb9ee73,0x9ce5d3761ce72efa,0xefb9cbbee5df7628,0xc32bc2c12beeceeb,0xef45f75e55f7a2fb,0xd07b1c25ee5384b5,0x4c2ee5394256e52e,0x7a984d73c4a55872,0xe7893ae7a9cb9eec,0x3b0e5df739ce7397,0x7d77dcbbee630cb1,0x8257dd7cd7dc4957,0xde8beebdabeec1e2]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x21b51,0xd98842c086c4422,0x186bc821605852ef,0x8b04c2e98d68b02c,0x604220882c0b02c1,0x174c5822e98b0a52,0x94c6195e71ab5e76,0x2f3814af3d1a4d7b,0x579d83d035234e34,0xa34781a119f19d19,0xb5d3199c6184f0ba,0x632f8c605ef0ba78,0x1596136136136136,0x30c8caaf9b18c16c,0x16bc2bdac60c5084,0x210842c0864c8a19,0x120842c0b1820882,0xc0842c0b1818f208,0x827388ba6e5df22e,0x98b0e73186579d82,0x579d7cd79e8bcec5,0xf75ed5e760d80863,0x4431621084210c49,0x192461c82160585c,0xf66716042c0b1820,0x8821088220973d73,0xc49d73d73d8c32bc,0xe30abcec3abcebe6,0xbcf45e15ed5e760e,0x41060c8421088181,0x17f42ef905f50421,0x5ec845cfc610421,0x173d73d0ba64c0bc,0x8bba08b9eb9e85d3,0x23338ba8b9ae7ae7,0xa174c82e2c619630,0xe813af9d28bc2bda,0xc631841c216f10b6,0x88421084430b5904,0x2c0b02c0b045d316,0x42c084b9f8c1042,0x110441294a531865,0x79d78579d82579d9,0xdd79e8d26bc2bceb,0xc235042108422142,0xd2822174c82ce422,0xe990882131821104,0x42e9910ba64c2e98,0xb2b9ce72174dcbbe,0xc6196076096075f3,0x607a2fbaf6b03b18,0x1d8370216310b088,0x421084415f15d208,0x56c581605816173d,0x99c5810b18159160,0x4411318108822097,0x3d73d73c37d73d8c,0x5e762f3b179d7cd7,0x9e8bc2bc2bcec1dd]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x10842110,0x5e08a1cf20b02160,0x4216058208821085,0x816082209ce22e9b,0x97fd77c83c8ba62c,0x39cc62f3b04af3af,0x9af3d179d8beebda,0xbcec1b011068862c,0x58130ba977ccc2e2,0x1084220bc10c39a4,0x1084342210c49044,0x10855c441104a529,0x54a528c6090315f3,0xa517857b69419021,0x8421143eabbe821,0x833e4220885df26,0x1042110442e99308,0x239c85d322efb9c8,0x5d322efb18658c3a,0xbeebe6bef45f75ed,0x5f762fbb06a88248,0x1c81480cc2daa201,0xc0ff9985d4bbe661,0x750feaef8fd9985d,0x43f23eea328ca1f5,0x5df5186fc6e4c33a,0xa64918117f30b5a8,0x57d4a50a6a85254a,0x5099a84ad41caa08,0x71f31f16318c1205,0xebe74a2f0af0b185,0x1a3de3da3d63d23c,0xe3ca3c63c23be3ba,0x3b63b23ae3aa3a63,0xa239e39a39238237,0xa36e35e33632230e,0x2d22ba2a62a22862,0x72396bdac6317bc0,0xb57ce9463077c842,0x10844287248ba322,0x1174c844110442e9,0x93042208822174c9,0x8739cbbee42e9b97,0x7d74c71d8c607609,0x6075f3607a2fbaf6,0xb03b181d836221c5,0x10b08b0213b16043,0x86a5df330b884210,0xb022187046fc6f48,0xba32108664422088,0x215b1088220a0894,0xa5298c6318c4a056,0xbe74a2f0af2b1839,0x210842c086ec422,0xdc8db9042c60422,0x882108822085816,0x8ba62c1174c585c,0xf5cf5cf5cf630caf,0x3b04af3af9af3b17,0x9e8bc2bdabcec1b1]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x421604c,0x2e210844511e9042,0xc0b0216042208821,0x430c222c1174c582,0x4974c58143022088,0xba62739ce630caf3,0xb04af391daf3b65a,0xf3d17dd7b579d83a,0xa421084221447285,0xd3211ba08422e990,0x8822174c98410844,0x110ba64c208e72ef,0xb9c85d32628c32c0,0xec12c0ebe6c0f45f,0x75e5607a303d06bd,0xc46ae53977d4c2ee,0x5394466e52e7a984,0xd73c8c55872e7aed,0xae7a9cb9eec3b0e5,0xd9739ce7397670c2,0x2e5df72efae9b977,0xdcbbebb2e72efb98,0xbfac61f5f761b5f7,0x22f5f7a2fbb66afb,0xb092084210844288,0xb50442e9908ac845,0xd3211044110ba64c,0x1088220885d3261c,0xe7390ba6e5df630c,0xb03b04b03af9b03d,0x17dd7b581d8c0ec1,0xaa12e8ae88842111,0x43b23f23ae410843,0x4a211060c4410b02,0x229c1138b0222522,0x322122efa887d84c,0x8748ba6221b21921,0x710882209ce7398c,0x32c6056300d57ce9,0x45e15ed630878581,0xd98b0218b210a88,0x5b48ba6216112e8a,0xe888421107dc7548,0x210868c422088210,0x8822084d44bc39c2,0x258c6318c0335f3a,0x517857b58c1b6108,0x4ba2b9a211143a64,0x1085816058108822,0x84222e988821605,0x822e9b984d77c84c,0x8ba62c39ce7318bc,0xec12bcebe6bcec5e,0x7a2fbaf6af3b06f8,0x5810d98b0261722e,0xf8985c8ba6213b10,0x84ba2b9a2110c3a2,0x4108436221104410,0x8441104a5294c764,0x22c6196302b1db3b,0xb1dd18ed7b58c1b6]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x50977c4a16,0x4072ec994c2ea16,0xca61753977d4e01,0x946539460014c92b,0x9e60014a529405d7,0x52823d4a2395288c,0xd0a529c4eaea3182,0x5dc751d472f0ba83,0xc6b9e4e665138994,0xbae626f5136989ad,0x44d265133b94652e,0xb9899544c6626151,0x896d73cc4aaa5db5,0xcf5db5128ae7923a,0x973d4baea5d7511f,0xa88f54a52fc91692,0xfaeed28c5ef037e5,0x294a5284a8210842,0x1604225d10b0210e,0x1b94212ec8842328,0x96c4210842100421,0x84a5114221284a1,0x18249c2509472f29,0x282c021084280896,0x458112b90c4aa410,0xa0280b02c2844c08,0x50140581608220b0,0xa5db53099174d4c2,0x645d55d352982d82,0xd79f8bcec5e760b5,0xe760b6935dd5e760,0xb1f1108421085811,0x299144a241085810,0xa041104210b02c60,0x93c82209ce22e9b9,0x77c8ba62c39cc619,0x5e76095e75f35e7a,0x2f3b17dd7b579d83,0x56224d1125884210,0x8449246492472085,0x816050c3088b0466,0x7160985d316042c0,0xa181104410844110,0x4b9eb9e11ab9eb9e,0xc5fd5e72455e761d,0x5e7e2f3d17857757,0x9d84082010845cf2,0x880010821000421,0x44c0173c80b088c,0xce85cf22174c4466,0x72208242fea187d1,0xc451146455dd4310,0xc16d1084210890c5,0x8112091447e41085,0x8108581608220842,0x81044139cbbe45d3,0x72ef9174c5873a94,0x5e76095e7e2f3d17,0x9e8beebbabcf41a4]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x4200842,0x53899c4000842108,0x5800a02114188581,0x8a048a530990022,0x7f000420388e1109,0x423029284e1284a2,0xe7aee9282fa21005,0xa021604224b20,0x88210802109c2000,0x42000420048908d4,0x442308c23049384a,0x128bc2bba460a100,0x108000bae21,0x2ec8010040100000,0x100100400000040,0x4010830882c0f2e,0xc93e8a42c0002160,0x4e9324bd32e4992a,0x6177579d83542108,0x4e50850108c21084,0x2108425288a11094,0x2508c124e1284a39,0x774940e514050140,0x5052ec9985c42108,0x44f6221899482108,0x9644224920882112,0x188822088a260438,0x6a55294a318140ef,0x94a2f0aeed2831e2,0x10842113d9144c64,0x1085810858160822,0x842160582088273,0x88ba6e5ff5df2792,0x2e98b0e7318bcec1,0x2bcebe6bcf45e762,0xfbaf6af3b06ac421,0x80280844ba45088,0xbaa200a02108c200,0x42000420288a110,0x942508c0a4e1284a,0x397c49412a113b88,0x92c58130b8a18611,0x10e19177ccc2e492,0xe98870c4210850c0,0x8862612084225710,0xa041104280882209,0x4a52a94a518c0a07,0x3ca51785776941cc]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x2000001004000001,0x76c420021067b002,0x1000202002008418,0x4400000400401081,0x4e82c05d9148454a,0x8446225cf92fe,0xc987e5c932546035,0xdd63075400000000,0xa8c002a1114f81,0x76c0082ed94e8016,0x5db02e78176c005d,0xb04176c000080000,0x202e7ae78468b0,0xb9ec5fd60329b603,0x61d60361b60328d6,0x35dd63080084210,0x84428a6504297448,0x852a422e99088220,0x8891204220882224,0x4839c826174d1224,0x174d845ce5df761c,0xbb2c6303b0fb03b0,0xdb03d17dd7c581d8,0xc0ec1e6c149e1747,0xba385d12915d328,0xf5d362e8b5bb01ae,0x8b5ce180ca3580d7,0x4579d80d74d94580,0xd7ef0ca38c6179f0,0xba6bd785fbc2fdb2,0x8e174d7dc8bf0cc6,0xca2bcebe2bef85fb,0x5fb5f762fb94592c,0x89734425cd1084a3,0x117345e12e888421,0x88661528928722e,0x68bcb9a50a216042,0x5088b9a25db10882,0x22e68975d4bf245a,0xbeabe2beac5e75e9,0x5f5e2fad18c5f560,0xfe10421088e51945,0x1244104420882208,0x821114a2290c4310,0xc0a8e228e5e54310,0xc0fb1084210b0a30,0x84210844330ab009,0x4391744421604220,0x8825db1088226044,0x5114c62f3b179d7a,0x579f8bcf46935f15,0xe760be8200802008,0x200802c05d71484,0x22600000080000f2,0xeb9428a420020000,0x20000000800008,0x44562549926497a6,0x5c9517457c58c19b]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x175c005d70,0xbaea301764000,0x5d7078462b10,0x3c000175c0bb620,0x5d702eb88025,0x11c897354556ba2b,0xe2ba346035e95d1e,0x2e8d174694a0ec02,0x8020080200802c,0xf2eb88a8a422ad0,0x4000002000581e10,0x8abc008000000800,0x2000161088dc,0x4a9525492f4cb92a,0x2e8af8d283540000,0x20144058442ad3,0x28ac482215790442,0x8441110a2108245,0x1144302a388a3979,0x51445049c4210842,0x140455a451559042,0x1604214050208821,0x850140822085016,0x301a6472ef9242c3,0x9765cbbee5d37528,0xbcec12bcfc5e7a2f,0x3d17dd79579e83a2,0x100020000002,0x0,0x1024400235109826,0x987c5c11498a825,0xdd63044c0baf06b7,0x400baf06110414b,0xa666170000000000,0xf08c0078002a3000,0x4002eb80001000ba,0xe012985c41daa5d1,0x2a95d15fd62f4ae8,0xf17468ba2bbac60e,0xd8175c005d700175,0xd7659f41e02ebf80,0xa5df301764000017,0x5d7641e000462a70,0x3c05db078002a11,0xbae05d702eb80,0x40514ca823c4a233,0x5d15dd5d16317a57,0x478ba2522ba34630,0x8e400000405db329,0x85c0a50176d42319,0x454ea1184229f5cf,0x1094a510a5d48529,0x4a731cc630fb986d,0xc51eea39775cc16a]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x20080200802,0x802c05d7148422,0x600020000000f2eb,0x9638a42002000000,0x2000000084000842,0x7e2549926497a64c,0x372a2e8af2b18345,0x8421085975cb164,0x58658308308c20bb,0x705d38420c23684a,0xc2365d99604f577,0xd77d8c5eb5e95eb0,0x3d5eba328ba9b182,0xf908421085975caf,0xe457b08308c21684,0xa1085976658b2ecc,0xb01a785df630caf5,0xaf4af5b65af5d194,0x57b58c1510000080,0x2eb884bb2080,0x2000400000040040,0x10040100580baebb,0x2576290b00000020,0x21604e9324bd3,0x264b92a6177579d8,0x3360841844100401,0x2ec82000000000,0x1e1080080000008,0x4800001084,0xec4a915cc97f64c0,0xb2e4a8ba2bbac60b,0x70175c005d70780b,0xae00014602ed800b,0xae0f0000008c56e0,0x5db07800f0002001,0x75c0bae002975d73,0x44a1395d15dd5d16,0x301af7ae895aae8f,0x17468c60ec000216,0x408085000040508,0x4bb22328adc42108,0x4010942110422308,0xc230490acc9c251c,0xbca460964a5294a4,0xbaaba256ba2b3d32,0x4bc3292f5ca4bab2,0xd4b4bd725fb94b12,0x60763962b9497ed7,0xad7571a5e7137d2f,0x5c97ed79d7df4bd7,0x86636076396391d3]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x2eb800bafe67b078,0xbaf60000a301764,0x5d75d907800000,0x462df02ed83c0078,0x1000bae05d7516,0xe8175c001004a149,0x5d15dd5d16301af4,0xae896bae8f17468c,0x6104800202ed8810,0x202842328b7c,0x4210840108442db1,0x8821088c2308c3e,0x42d52709472f2918,0x25c42108422145ba,0x8216da2442d92117,0x4c84411044489021,0x1c44120891208720,0x985d3147448905d3,0x61173977dd872ecb,0x18c0ec3ec0fc607a,0x2fbaf2b03b181d83,0xe1294a5292eaae89,0x6be8b574c935bca4,0xbd729301cb52d2f5,0xc97ee52c2fdb56c9,0x79e525fb5eb5d5c6,0x979c5174bd725fb5,0xe75f7c2fdafde97a,0xd81cb4c74c425df1,0x8521084e5089200,0x975c421194c02200,0x975c42108025d710,0x8401084a1004baea,0x5088b9a012eb90b4,0x48c22f4901149422,0xf0b98460db88b3c4,0x2c08425189817858,0x10842110cbbe5965,0x9245cd17b058e216,0x425088b9a25dbc1,0x62885852ebae6914,0x28645cd12ebe0afc,0xb3579579d8bcebd2,0xbce086bcf463179d,0x8434410882239465,0x1659104110822088,0x58641108220a0904,0x42bd5288a4310c43,0x2a01051472f2a18,0x8609d08421404251,0x8421084221977d80,0x4b248ba2210b0211,0x4412ede0b0442c1,0x4451302c114c62f,0x3b179d7a579c0fd7,0x9e8ff2bcabcec19f]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x2eb800bae0f0175c,0x28c05d900175c,0x1e00000118bc40bb,0x60f001e000401600,0xbae05d75d7160025,0x11eae8aeeae8b180,0xd7a5744bbd745ba5,0x7468c60ee8002040,0x4080810000405084,0x6517888421080410,0x8981084226042230,0x8c230290bb48dd24,0xa397948c13b94a52,0x949755744bbf45db,0xa649846525eb9497,0x565a9697ae4bf725,0xeb5eb92eacb4c572,0x92fdaf5aeae34bce,0x47725fb5eb5e75f7,0xd2f5c97ef4bd6baa,0xc723be05d700175c,0x100014602ec800ba,0xe00000bae0f08c5c,0xe00780002ed83c20,0x200175c0bae25,0xa68973545c6ba25,0xd6ba2c6035e95d16,0x1b5d1a2e8b69b183,0xc808020084184410,0x40100581e5d7115,0x1484c2e080010800,0x581e108b94008,0x8000001610,0x10852c4a9174c,0x9925e9930dca8ba2,0xbc2c60e700040580,0x201440584461721,0x945ce4110b948221,0x421108411084121,0x885fd4302a186d14,0x72f0a17850c14b10,0x84210850130b9145,0xc641085810850140,0x8220842140502389,0x210a02c11c4161cb,0xb2e5df749cc66b5e,0x76095e7e2f3d179d,0x7857dd78579d7847,0x810830882008020,0x45d3040000000000,0x3c21001000000100,0x400200002130b,0x89522e192fec97a6,0x5c9517457758c16e]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x18582c,0x3091183800bb600,0x10058101000000,0x200b02020000bb60,0xb020bb660a25cf66,0x712e7aed8b0b9e12,0x6c5fd60361f60361,0xb603a301af0b01b1,0x8c20784210842c60,0x660322ff2fd8308c,0x2105db82e9b08c21,0x5db85976e581596,0x136136317af8bd6c,0x5eb60b5e16ed6305,0x98000020002eb884,0x48600000080000f0,0x8400400080002000,0x200002117b8952a,0x4a925e9972545d15,0xf1a5053010040100,0x40100401602eb8a4,0x22f9000100020000,0x3c21001000000100,0x40000422411,0x2a549524bd32e4a8,0xba2be34a0c18175c,0x5d70001e02eb83,0xca301764000001e0,0x2eb83c2317d801e0,0xbae05db1000ba,0xebae2009447e25cd,0x517aae8af8ae8d18,0xd7a57478ba345d1,0xa5283c4000000108,0x90c4080845f20508,0x42328bec42108401,0x84a1088a1130225,0x9423029384a128e,0x5f12504ec4210850,0x117c8845ee4517a9,0x421605014042208,0x821405010b041117,0x544280b180d372ed,0xb977c8e5df22ea8b,0xe7528bcec12bcfc,0x5e7a2f3d17dd7757,0x9e83d2080200b020,0x290200000000001e,0x1080080000008008,0x1000010985c4,0xa9179c97f64bd326,0x1b9517457758c15d]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x210842,0x10b2eb99cc8cde10,0x611842d094184610,0x5d982e9c2cbb32c0,0xb2e177d8bfabd6c1,0x2bd7c5eba328aeeb,0x182bb08421085975,0xccd6466708308c21,0x65d796210b4250b2,0xecae9e034f0bbec5,0xfd5eb6095ebe2f5d,0x19457758c1510020,0x40008001e5d732,0x1109766008020080,0x200802103310581e,0x5d732f1484bb263a,0x62a0040000004000,0x1000010858d4a,0x9324c92f4cb92a2e,0x8aeeb183d6080200,0x802005db04000000,0x176442002000,0x4000000080000,0x842c226999324c92,0xf4cb92a2f0aeeb18,0x2b00019680100017,0x6c000400002e784c,0x800bae00000e31b3,0xf00000000c2c00f,0x6060000400000,0x2be1ea12e232b130,0x4c12f48b82a09785,0x8c1bd019483c0327,0x176c0001929918,0x3cbb664205d902ed,0x80000004b9ebbe63,0x261a05db0780bae0,0x5db00176d76cc040,0x5cf5dbc00020097,0x3c574c7d77580d8c,0x6c6035e9603e301,0xd18c23c108c74408,0x8500000012e784c,0x885012e798d98c88,0x82108460e2108bfc,0x441004010ad87984,0xa91846118461384a,0x2f0af291830e0317,0x5d731500176fc000,0x31331102ecaec,0x80000000013977cc,0x3cc340bb6002ed81,0x73c0002edaed97e8,0x20000200973d8c,0x6036301b180d7a58,0xf8c0745e15dd205]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x210611040100,0x408ba60802000000,0x3c21001000010,0x80000002000021,0xb6895234f9324bd,0x32e4a8ba2be2c60b,0x603de67b0781ef00,0x1e00006403de34d0,0x780bae000000120d,0x2c0bae0f0175c1e1,0x1a483c0058001000,0x1004616b5cd5f15,0xcd62e6af0b01af4a,0xe6f17368c60f2080,0xbb62040000000201,0x842418d2c4210842,0x2084210042111845,0xfd22f0918148c364,0xa297948c12b10842,0x108423494109211a,0x3885810842212049,0xa02108481124280,0x84822e9924286184,0x48e5d12604bb2c5f,0xd5e76095e761b5e7,0xa2f3af2b03b179d8,0x3a621484212e9884,0x2728449004bae210,0x942008cf44210042,0x108025d710942009,0x75c8a1130012eb90,0xd148c23049384a11,0x785cc23064c58108,0xd0c42128c4c0bc2c,0x8421088633f22e6,0x8976f06762160425,0xcf5dbc084a111734,0x4baf83395285a48b,0x9a25d7c19a9a0aee,0xaf3b179d7bd79f8b,0xcf463179d83fa220,0x84220946519f9084,0x1104421044337210,0x8221999148621886,0x254711472f2a1886,0x870200802008020,0x802c05d71484226,0x80000000005db33,0xd33b148400400000,0x42f000001000010,0x42ce254992649896,0x5c9517857758c1a7]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x2c00000000,0x176c1604044002c0,0x21010000001000,0x16042c6e6220bc,0x8973c5221b0aeaaf,0xeaeab0faeaf17558,0x2d80d7757558c60d,0x24210842165d7379,0x91bbc20c23085a12,0x8420bb305d385976,0x658177c2efb17f57,0xad87d7af8bd6c16c,0xa2bbac60ac000000,0x200802008000bb62,0x1001004010040100,0x40040100401000,0x400580bb245d313,0x3382c05db1484cce,0x25cf92fec987e5c9,0x1baca8c06bbac60e,0x802c00000000176c,0x1604044002c00017,0x5ec200000002c085,0x8dcc400010417512,0xe78a4435f5d55fd5,0xd561f5d5e2ea9b8b,0x1aeeaeab18c1ab8,0x4210842c6de6db23,0x6b840da610b2edc9,0x76e10b2edca165db,0x367667173c04db17,0xf58c3e0a3c365363,0x5e15dd6305988022,0xe790422000a21000,0x20886c202105d482,0x21af900b9e821248,0x6218751c4510c645,0x5e14310c13210842,0x1085011ae90d6cd6,0x482357108d544214,0x5022e7924210850,0x1408b9e410a02667,0x35317322e79042e2,0xb9ebb6b9ebbeb9eb,0xa6b9ec63187413f9,0x4a318bc2bc2c6104,0x801000000003cbae,0x69a2102008020080,0x200802c0f2ebb3d8,0xa423510020000200,0x1000000040000421,0x6f12a4bfb26497a6,0x5c9517457758c1b3]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x42108422147328,0x21cba2448108ba64,0x2208824112240844,0x11044489043904c2,0xe9a24482e9b08b9c,0xbbe89397658c6076,0x9607e303d17dd79,0x581d8c0ec1dd94a5,0x2948e55754e4ce47,0x471fa649786525eb,0x92f5afdc97565a94,0x97ed7ee525d596a5,0xa5eb92fdaeab0194,0xde979c9164bf6bd6,0xbce153a5eb9331e9,0x7ad81ce347c80000,0x840e0c0084042,0x20004000840008,0x59adc425d9000000,0x2c2000000584218,0x31084492fec992e4,0xa925dd5d5631830a,0x580002ed80005c,0xf6610020002ed800,0xbb2037f000000000,0x5d70000001b78c0,0x8827c46b6238b130,0x4c3e2e0a825e1131,0x8c18902ed8200389,0x70e70a082ed9,0xc180000000baebb6,0x5db12e79be800bb,0x600080000176c0ba,0xebb66f2200175c0b,0xb6bb66da25cf17f1,0x6173cd64e0577580,0xd8c06c7ec07c603a,0x301b18c2480420d6,0xe08020080200802c,0x5db5d711514846b,0xa08400000000b017,0x6c4237b002000001,0xe100000004000042,0x17d104ec9926498f,0xe5c9517857758c1d,0x202c00000403309,0x16110d744b9e6fe,0x6fa4110dec822084,0x220886ee420886d6,0x4210423574310c43,0x1fa388a2f0aeea18,0x860c28000b000000,0x176c160404400000,0x400160021010176c,0x5810b1b48882f,0x625cf14886aabaab,0xfababc5d562eab05,0xb01aeeaeab18c19f]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x10842140476a,0x21114766411d8885,0x81405010b0411175,0x44280a021104410a,0x2c6034dcbb2e5df,0x2388baa2c397fdcc,0x62f3b04af3f179d8,0xbcf45f75e15e760f,0x480100000084000f,0x2eb9d18840802008,0x200802103ab0581,0xe5d767b148475e00,0x4000000400000010,0x1089344a9324c,0x92f4cb92a2e8aeeb,0x18384080200b0204,0x5d30400000000001,0x7644200200000020,0x8000084496,0x269991d6c97f64c3,0xf2e4a8bc2bbac60b,0x302103ab00210000,0x1518844920840,0x2ec88408,0x202000400010,0x1004c932a497f,0x6472b26979717857,0x758c18b002000400,0x80000800000151a,0xe7b24800bae00000,0x39f000005db003c,0xa000000000000005,0x42c92264911d4898,0x2393130e8b82a097,0x858c1b402ed83c05,0xdb00176c0001d39d,0x2b1783cbb674605d,0x902ed80000017644,0xb9e73a05db07973c,0xe640bb6002ed8176,0xd75c400004012e79,0x239d0aeeb01b180c,0xe4580dcb580f8c07,0x46308c8408081010,0x2000000211248192,0x44212e79cf9ce884,0x21104221cb884210,0x453e211184610e3,0xc8c270945e15e523,0x5a0000000000176,0xc1604044002c0000,0x1005810100000001,0x604040003cbb60b0,0x21629d11199c4b9e,0x2910e6d7557f5755,0x87d7578bab46035e,0x15d55e15e15e11e6]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x2108421085822,0xe8c8421090224850,0x1084220a4490a126,0x11108845d3248509,0x308a94490975e47a,0x7a66b9a66982da4d,0x77581d9a60cd0976,0xc501405014044b26,0x5db43a288f444210,0x84441e79e69e5917,0x4642118443c71084,0x41104bb65fe5fa43,0x13021993198c630f,0x78c6305b05af0b2,0x9b183bc421084220,0xc792821e3a2443c5,0x21174d4424174c84,0x4110482e9b08a244,0x82e9b08a14826174,0xc65d1224174d8454,0xa6135614baec6303,0x9dfb03b181d82da4,0xd94d81d8c0ec2159,0x724c37294a4baab9,0xa787a3c1d324bc32,0x5eb92f5ae8b28c97,0xad81cefe4bd7292e,0xacb525eb92fdaf58,0x23aeaae8e979c657,0x4bd725fb5e7693d2,0xf5ae8b79e97ad81c,0xef48381004010040,0x100401602eb8a423,0xb50400000200003c,0x2100100020000800,0x200002112989,0x52649925e9972545,0xd15dd6306200bae0,0x2eb800002eb83ca,0x30176400000005d7,0x78463bb00176c0b,0xb6bae2000005d702,0xebaeb9dc88025128,0x897354766ba2bbab,0xa2c6035e95d1e2e8,0xd17458c60fb80000,0x42040423b50284,0x2328eec421084010,0x8476e21088a20047,0x6246118460527094,0x231cbba4609c4210,0x842165d73b991dbc,0x20c23085a1284216,0x84a165d996093f0b,0xbec5fd5eb5e95ebe,0x2f5d19457758c143]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x42000,0x400080016f1ec884,0x7a2000175c040020,0x80200802c0b78fc,0xc5211f8800000810,0x421a911a4c972,0x4c9324c16b9abbac,0x60ce820080175c10,0x22e9820084000000,0xb0840000040000,0x810000421a711,0xa47df25fd930dc99,0x260b5cd5dd630584,0x42000000bb6bb,0x67ae210000010000,0x4016008100401081,0xf682c05d7f33e8a4,0x25d73eb3e9000421,0xa512e7c97f65c932,0x4c9305b01aeeb183,0x7a08020080200b02,0x290200800108000,0x2ec88400000400,0x200000408000210d,0x1882b64c9325c932,0x4c16bc2bbac60b50,0x20080200802c0f0a,0x4225904000002100,0x2c2102000008000,0x2000081000042257,0x11a4c17260b9724c,0x9305ae6b32b05b05,0x8c2000000000f2eb,0x888000000b020800,0x2c080816000,0x160404419f128522,0x1f3aeaafeaeaf175,0x58baac16ba2bbaba,0xac6306141ef1f282,0xf419ec100401e3,0x309a1d141e00176c,0x3cbae241e680,0xf02c6000005db0,0x58403030781e1186,0x7441f660ab5cd3e3,0x5cd62e6f18c5cd60,0xb5cd5e1630822c7c,0x365db3dfb7ac7ba7,0xb763d9b2ed9ebaec,0xfad83cf3cbf58f26,0xcbb6bb785db301c1,0x2a8cd9eaaeeb1878,0x7c63182d82d8c182]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x102000004080,0x8100080cc2212e7a,0x8a0788421004211,0x4400976c422308c,0x230293846128bc2b,0xba460a0801000210,0x20007975d01442,0x4030401004010830,0x88200802c0f2eba0,0x68a4240b00200000,0x200000b00400004,0x21b512a4c9324bd3,0x2e4a8ba2bbac60ec,0x2008017641022e9,0x82000020000000f0,0x8400400000040000,0x100001086cc4a9,0x204c97f64c3f261b,0x9517457758c16b04,0x20c2208021004010,0x401604052040108,0xb084000,0x40000000810000,0x421b111a480f25fd,0x930dc992a2e6aeeb,0x1831e0f03c0f001e,0x58003201ef20283,0xc05db003c0b00024,0x2008175c1e31ff83,0xc0f580010176c1e0,0x7858078461af5cd5,0xdd5cd62e69fcb01b,0x173415d7368c60f1,0x80bb62040001020,0x2040020184240310,0x8483200884212842,0x21fe884200976c42,0x20844c08422308c2,0x1fb91840552514bc,0xa460c61084210885,0x1ffa087fa8910fec,0x845d3211044120ba,0x689120ba6c22422e,0x9a08824174d12241,0x74d8450e4130ba63,0x5a89120ba6c22e72,0xefbb0e5d963181d8,0x2581c14d81e8beeb,0xcac0ec60761284a5,0x25eb930dca4baaba,0x27f3a3f7d324bc32,0x5eb5eb92f5ca4bab,0x2d497ae4bf6bd725,0xeb92f5aeab2ec97a,0xf4c5725eb92fdaf5,0xaeae34bce357a5eb,0x92fdaf3afbe97af0,0xcc7a5eb6073f523f]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x308,0x87ea2c9915d154c,0xa453328ca6015df3,0x228aeda27a8ca329,0x13576cc86682263c,0xd51cf9bf9be98d2d,0x463661ea528b9d45,0xbea601528ac5454e,0xa60150dfa8465416,0x2896bfac63187c18,0xd86e945e15e1630a,0x191243fd0cd11d11,0x510d1050fd0f50ed,0xe50dd0d50cd0c50,0xbd0b50ad0a509d09,0x503d004f2ceece74,0xcfcc64c34becbc4b,0x2cb24adca24a1c96,0xc6f508d7958c62f7,0x830f294630880421,0x844728442088241,0x9484242088220882,0x2088ba2411107d4a,0x228883a862188605,0x4711472f2a18860a,0x388421084a308421,0x844330a884ba221,0x104412ec88441117,0x44445117444ba245,0x2e8ae9b179d8ba6b,0xd2ba7c5d3a2efaee,0xae9b063442108421,0x842908421108410,0x8421204410848148,0x82939c412ecc906f,0x4cd3f4eb9a7315d3,0x731607669cc45401,0x40100401004016,0x405204010002000,0x5d9108008000,0x8000000200002,0x10dd89a664c9324b,0xd32e4a8bc2bbac60,0xc180100001000010,0x20002e7b308000,0x10440000000000,0x5db00175c40000,0x6e4415e24191304b,0xd22e0982a097858c,0x17702ed800bb6002,0xed83c0020ba0a817,0x6c0000175c0bb200,0x973d03c1eb00020,0x200175c0bb625,0xcd02ed8973c6dd04,0xd77580d8c06bd2c0,0x7c6036301d18c1e8]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x140028084211,0x4222e8884080000,0x8019221391cd19,0x4441004211184611,0x8461384a2f0aee91,0x8270000000101421,0x8ca463110421008,0x2108865241888ba2,0x21088c2308c0a4e1,0x184a397948c11d00,0xa001404210882113,0x200040800020184,0x2419184421004211,0x12048c2308c0a461,0xb2514bca46098800,0x4227b0284232,0x917c441084010842,0x1110a47f11174444,0x6118460527094231,0xcbca460920050108,0x9744210886113020,0x102020184241,0x9174421080210844,0xa1284a118149c251,0x4be24a09a0000000,0x8051948e24410821,0x1044208842090c43,0x10c0a8e228e5e543,0x10c0e70191f4c661,0x73091ec46123c884,0x63291dcc00000031,0x808ea8305aa91cd4,0x6518ca4713290b9e,0x8718c6318c631948,0xdea6298c5e957154,0x52f0a98386810b40,0x5aae7a36a0c8d683,0x20c8d285cf5db72e,0xc9975d1e32eba099,0x4c8cee4653231a11,0x84c8be845d330aa1,0xae7a0f3ccb9e65c,0xf5df318cbbe6330a,0x9870516d7958c631,0x8c0a0cbca518c24d]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x8500080a108465,0x2158842108022084,0x2111422604211184,0x61181480ce46128e,0x5e523046c4249910,0x84a1000214002019,0x642910840108444,0x972308c23029384a,0x297948c0fa000001,0x92540a108465213,0x8842108021084222,0x844c088c2308c0a4,0xe12846397948c10c,0x1084251842108424,0x9551848321288421,0x42108942509423,0x29384a29794940f,0x800000028ca48d32,0x913486507ea84620,0x8c4c82528825294a,0x1398e631895cc36e,0xa39795cc73049800,0x11d576c16,0x23eaeda2cb94002,0xed8000002c080973,0xc0000016041c0001,0x76c16041ce5df139,0x77c5872efb17f580,0xd87d80d86d80e8c0,0x6be2c06c5f760fd9,0x8492623092444232,0x47b24a8ca319491a,0x832199848311318c,0x65245a98a6318155,0xc5514bbaa6096000,0x405084232919,0xc421080210922442,0x124390c648520046,0x2e21088c2308c0a4,0x61384a397948c13f]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0x210842108,0x4b9a45d190852108,0x4220892140421088,0x224850108845d373,0x89212ecc928f4cd2,0xf4eb9aa2e9aeeb03,0xb34c17584210842c,0xbae94b241f841846,0x10b4250842d0942c,0xbb32c069e177d8df,0xabd6bd2bd7c5eba3,0x28aeeb1828600000,0x2005d70580bae,0x252ec800bae00020,0x802c08080000200,0x802c080800801764,0x1602ec89cbbee5df,0x72efb977dcbbf866,0xb5e161dc7314c2f0,0xe17857dd7847fc42,0x108421097348ba32,0x10a4210844112428,0x8421104490a0211,0x8ba6490a124a373,0xb4cd2f4eb9aa2e9a,0xeeb03b34c16e8421,0x842cbae22b241d4,0x1b840f4e10b42508,0x42d0942cbb32c0e3,0xaefaefb18c5e9069,0xe528bc2bbac60a08,0x8500000202478842,0x5cf4514311084211,0x25db1084942210,0x927c86200462e210,0x88c2308c4a461384,0xa2f0af29182d4004,0x1004000000005db,0x5db42f1081004000,0x802c010bd0040108,0x3088200841274160,0x2eb8a425d931d315,0x20000208714,0x4b9f25fd9312c992,0xe4a8c06bbac60ff0,0x842124d884280000,0x101925c89e85a210,0x8021088c2308c230,0x9c2517857948c0f7]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0x2e,0xda76aebaeca75aeb,0xaecaeba74a73aeda,0xed9ebaecaede176d,0x76575d39576575d3,0x8d74538537d37536,0xd7657670bb6ba24c,0xe3ae982bbac5e963,0x1af94a3183dc05d,0xb0780bb60f0175c0,0xbb22c017640bb200,0x2ec80004d94d702e,0xbaeb8000009c8ca0,0x2ec800200002009,0xc3ab8625faeee198,0x66398a31836005d7,0x175c00028c05d9,0x3de00046463003,0xc05d702ed8002000,0x200175c0bae25cd,0x526a8943a6ba2bba,0xba2c6035e95d1e2e,0x8b17468c60db03c0,0xf0176c1e02eb83c2,0xc03c0f001e000064,0x175c00f78001211,0x8400b00020000200,0x8c3a2b9a9a6b9abb,0xab9acc2f4ae6b8fa,0xe6d18c1a702eb800,0xbae00014602ec800,0x7975c4645f003c,0x175c0bb620000,0x5d702eb88025131,0x8973549a2ba2bbab,0xa2c6035e95d1e2e8,0xd17458c60de83c0f,0x175c0bb205d7078,0x4b9a826507800f00,0x1e019005d700000f,0x2eb8908ba0058005,0xd91001e008023130,0xae6d17357c573698,0x5e95cde2e6d2941c,0xb4cf4cd5dd5dd5cd,0x5f15d14cb4c94c75,0xcd5dd5d15f15cd5d,0xd4c55f14c35dd5d1,0x4c14bf5d15cd5d15,0xcd5f545b4235cd5e,0x14bd5e14135cd3d5,0x5d13a134131f5f56,0x25da5ca5ba5aae8a,0xe8966ae8afab1745,0x2cd2c52bd7d497c7,0x2d7d58ba295a956c,0x4a94a731412e6884,0xb9a21094612e8884,0x2108cc2a84221604,0x22088b9a25db1088,0x222e68975c8a1c92,0x2e68975d7352957d,0x57757d58bcebd2be,0xbc5f5a318beac1d0]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0x5d7003d600146,0x2ec800bae0f0175,0xc1e0004644102ed8,0x3c05db078001000b,0xae05d71600bae05d,0x702eb8b0a53b1287,0xa57453257458c06b,0xd2ba20e6ba2a72ba,0x3463082d4dd4d7cb,0xafe5194ff5d74eb5,0xd95d7f2ebf97351a,0xd0fd76fca66baebb,0x6686bb6baebaf853,0x15cd2711e74cb4c7,0x6318bd2a5ec434a3,0x183520f2eda9683c,0x5d7078ca560f03c,0x7ac0019005d700,0x9087a005800,0x10000100461e55cd,0x5295cd5dd5cd6617,0xa57378b9b463067c,0xbae002eb801e5d7,0x5180bb2000000f01,0x75c1e1190ec00f00,0x5d702ed8800001,0x75c0bae200944da2,0x5cd5293ae8af8ae8,0xd180d7a57478ba34,0x5d1a5283ba0f2eda,0x9283c0f2eba9183c,0x6521413783c00780,0xf2eb9945d005d70,0x9087200580,0x3a71001e0080231,0x35ae6a8fae6aeeae,0x6b18bd2b9bc5cda3,0x183c0a3aa366528c,0x9946517327ea7da9,0x3a53654651946469,0x43743552e69842d4,0x543fd05cc7baa3a5,0x5192ab0a26bb6a52,0x94ac2975d4a2691d,0xf1dd52e6a975d445,0x43d3157c58c62f78,0x38f2946318c25950,0xd50b5db509478ca0,0xebaea0a8f1975d04,0xdea06a028327fa0c,0x8327ea7d9939d35c,0xc8320c843341541e,0xd998bcc6466318c6,0x30eda7ca7ba61aee,0xb18c5e906fe528c6,0x1048175c005d7000,0xa30175d75c0bb20,0x5d702ec8175c4ba2,0x646700176c001000,0xbae0f793d40bae0f,0x793cc4b9a65e34f1,0x4ef0004012876574,0x57757458c06bd2ba,0x2c5d1e2e8d18c227]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0xbb20801,0x764000394002ed80,0x5db81c18175c40,0x175c005d702eca,0xec8175c4a6015835,0x810000bb205d9100,0xbb205d91387e458,0x705ce17f580d7a70,0xbc3861bc36fe1785,0x7857848e00080010,0x176c00f08,0x40000400002bf,0x8648000023980000,0x1f7105b89825,0x691304c1705412f0,0xb182d205d700175c,0x28c05d9000000,0x8c8e200780002eb,0x8176c400000bae05,0xd71000bae05d7128,0x7d44b9aa57d5d15d,0xd5d16301af4ae8f1,0x7468ba2c63074c4b,0xa2af6af225d112e8,0xe15dc4ba22c09745,0xcaeaa57316042108,0x425d1c11489625d7,0x5d16f31097344211,0xc0897348222e8895,0xc57455bc4212e889,0x7448222e88976574,0x55b44ba225d12387,0xcc8ba225d9208db8,0x2cc4bb2ba2c731ca,0xd65a385fd569c2e8,0xe17470bbabf6ba2a,0xceba68debfaba2d6,0xec22832ba27c783a,0x938b5dd5d15f1345,0x32b5d36515655635,0x6155fc6305d785dd,0x2d1c2e9af5e15755,0x6d5670be385dd5d3,0x2751f15d35ebc2ab,0x890af8862aeee18b,0xbaaaac5535512dd0,0x7bc05370000a3aa0,0x605d75db4ed02ec8,0x175d76d53c0bb600,0x25cf44702ed81,0x76fc7be05d702ed8,0xb0032702ed8176fc,0xa9a05d702edaedaa,0x58b0b9ea92000802,0x5cf1ef4cf5dd6036,0x301b1fb01b180f8c,0x74630a6975d4d7c,0xbafe51b5015d74ed,0x5db5d7f2ebf97351,0xb511576fca8ebaeb,0xb6a8b85435d75d72,0xcf5d75cd2731ed4c,0xd5dd6318c075e528,0xc60d383cbaea820f,0x175c1e329f83c0f,0x781e0000640175c0,0x24221801600,0x40000401187ad73,0x54f57357c5735985,0xe95cde2e6d18c19f]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0x2eb,0xaecac78175c1002e,0xba977ccc2e05d900,0x175d7644645,0x5003c002cf8176c1,0xe12ce80005d702eb,0x88005d702eb89440,0xe211f5060ae8abca,0xe8b18c5d1e2e8d17,0x457858c22c040100,0x40100000000176c4,0x204010833d820080,0x2c0f405202ed8200,0x841844100420b360,0xb0176575d9ec5212,0xcc80000080000844,0xa25cf92fec98fe4,0xc972546035dd6308,0x4a1084210b2ebacb,0xc91ee1067b841656,0xcbaecf7259384176,0x576577e165d992ef,0x901e177d8bfac632,0x8f19468ca2bbac60,0xbb8175d64563c100,0x400baea5df32c481,0x76400000005d75d9,0x11914c00f0000389,0x78400000bae05d7,0x1280bae05d712880,0x4423aa0bf5d15775,0xd16317a574588574,0x68ba2bc2c6110421,0x842165d758d923c,0xc20c23082edc174e,0x108597659ee58b2e,0xccb03ff85df6317a,0xd7a57ad8857ae8ca,0x2bc2c60b22973d77,0xd4a72efa9ca32961,0xdca7194c02202840,0x4c70e61014a1014a,0x5287f44052eba94a,0xbb12845c0a5d772,0xbab98c609771d472,0xf0b98e60dc395fdc,0xa729ca58b7291dd7,0x7dd2523eaefa2cae,0x7a984dcb9eb9ea72,0xe7ba4b9f0739ce73,0x9d2741ce5df73977,0xd77c7edd274177d8,0x45ce5df5df761cbb,0x2bbe17ac6318257d,0xf8bef45f75f15f76,0x2fbb09a4c05d7018,0xbae0018ccc2c2e6,0x329624ca3194b0ea,0x328c8385418c6318,0xc652c2a95cd4c62f,0x4ab8aa297854c156]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0x16b5ad,0xe5d7115f597551fe,0xd667df5bd65d5b7a,0xdeb2eadbcbb2bbeb,0xbebaabfe4f2c632e,0xaf4b2ef194577597,0x68c60b3084210a02,0x1131096948a4d122,0xea8842c0a0280844,0x1105614050108822,0x2ea885016301a6e5,0xdb72ef91c45d5161,0xce63179d82579f8b,0xcec5e7a2fbaf2af3,0xb07a400802008000,0xbae21001000,0x2100400200200841,0x8441004207560b01,0x75c5212d38000008,0x844ee27497f6,0x4bd3264b92a61775,0x8c1b610842108425,0xcd2130490a021484,0x2109022485010842,0x2089214042211755,0x74c921424c22e712,0x425d9d334bd3ae6a,0x8ba6be2c0ecd3068,0x8000000610842218,0x44c0848108421128,0x4a12846052709452,0xf89281a200000000,0x844f600000007842,0x20004000100100,0x2000161096944,0xa9524c92f4cb9262,0xe8aeeb1828021084,0x210a021132295f57,0x7c9210847ce210a0,0x2810441404214050,0x2089210a025df238,0x9212efb976dcbbee,0x5d37318c61d5f7e2,0xfbd17dd8beebcabe,0xec1dd0020002c880,0x5cf66100176400,0x2ec80004570001e,0x5db003c2000,0xf00005a300176c,0xf0968400000824,0x4186257b1304c7e2,0x60b82a097858c1e0]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x5d93175d9,0x5d75d95d75d95d75,0xd15e34ef5814db5d,0x95d75d95d75d95b5,0x5b35df5b15d95d73,0xe95d95d75d15d75d,0x95d95d15d95d1601,0x62feb18c5e9079e5,0x28bc2bba40608000,0x5db0581011,0xb000004016040,0x4000000058101000,0x58101108544b9e,0x29116bd7557f5755,0x87d7578bab46035d,0xd5d5631836821084,0x2108582117449214,0x429084211090248,0x5010842408921404,0x241174c921424c22,0xe712425d9d334c13,0xae6a8beebbac0ecd,0x3066fde5d75d7115,0x5d7f2ebf973520d7,0x5fcbafe67d5d7f2e,0x6f975d9efcbaebb2,0xbbebbebafe5cd5d7,0x5cd613213631ae57,0xa5945775ae78d734,0x6306e04214042262,0x10844526a9173442,0x80a021604220882f,0xa0280a02c3976dc,0xbbe2110445cd111c,0x45cd161ce63179d8,0x2579d8bcfc5e7a2f,0xbaf2af3b07304210,0x84210b0426092140,0x42908421204490a0,0x2108442409214042,0x21174c921424c22e,0x712425d9d334bd3a,0x61bd517dd79581d9,0xa60cd8a4290a4290,0x9754522685210852,0x9084212e69082849,0x7ec4290842110449,0xa021084410a1260,0x844231d9242811c4,0x90a0490ac31d2949,0x7ad97e5292eaae8a,0x69e92064c22cbf29,0x203ca4bab2d4b4bd,0x725ad9497565a949,0x9c5d5c69f248474b,0xd725ab1230cdd2f5,0xc99a5eb5d55a91c5]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0x21000000f2,0xeba7188400000000,0x8444a00401000800,0x802105cb0581ef2e,0x38a425d75c35bb00,0x4012a4bfb2a497a,0x64c9717457758c1a,0xd040100000004010,0x3c210200802008,0x2c05d7148450600,0x4010040001001004,0x1001602eb8a42,0x28112a549524bd32,0xe4a8ba2be34a0d6c,0x21084216f279c921,0xe10842de92e4910c,0x207db684a1684a18,0xd162fed28c5e907,0xde2f0aeeb1825c00,0x2ebaebaa78175d75,0xc000004602eb8000,0x4600175c00100,0xbae0f799f40bae0,0xf7971c4b9a65e35c,0x15b90004012887d7,0x457f57457770bd2b,0xa2c5d1e2e8d18c20,0x1f7845575d75d75f,0xcbafe5cd4855d967,0xbf2ebf975fd85ff5,0xd9f33eaebaebae8a,0xecaebaebae8aebae,0x6b0990eb17f5ae57,0x759457a5ae78d734,0x63071802108ca4e1,0x1000000002111281,0x4210802109714421,0x2e190c65c1111744,0x401004436a511846,0x118148c2709472f2,0x9182ea000175d75c,0x465e36014df,0x16fd46001,0x75c0012ec800bb20,0x5d75d75bd02ec817,0x5d75d6ec4ba265e3,0x5e35b90004012b0b,0xfac6617a70cc7314,0x5df5dd2011404226,0x210842110c9e2b06,0x9ba45d1118b8a028,0xa0280a025b72832,0x2152ed9984c423eb,0x1088222e88975c42,0x2088ba225d92288b,0xa2227f21921752ef,0xa833d8c6318c0a0f,0x7ca517857958c250]) = true := by decide +kernel
theorem c304 : R 304 2 (p64 [0x21000000f2eba,0x7288400400000040,0x1000800802105,0xcb0581ef33e8a425,0xd75c55bd00042229,0x12a4bfb2e497a64c,0x9517457758c1ad84,0x210842de4f59244c,0x20c23085a1284216,0x84a165d796089f0c,0x26c5fd5ebe2f5af4,0xaf5d1ae57758c13c]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))))) (appendSafe (appendSafe (appendSafe (cs c72) (cs c80)) (appendSafe (cs c88) (appendSafe (cs c96) (cs c104)))) (appendSafe (appendSafe (cs c112) (cs c120)) (appendSafe (cs c128) (appendSafe (cs c136) (cs c144)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c152) (cs c160)) (appendSafe (cs c168) (appendSafe (cs c176) (cs c184)))) (appendSafe (appendSafe (cs c192) (cs c200)) (appendSafe (cs c208) (appendSafe (cs c216) (cs c224))))) (appendSafe (appendSafe (appendSafe (cs c232) (cs c240)) (appendSafe (cs c248) (appendSafe (cs c256) (cs c264)))) (appendSafe (appendSafe (cs c272) (cs c280)) (appendSafe (cs c288) (appendSafe (cs c296) (cs c304)))))))
end Cp10u2d2
namespace Cp10u2d1
def R := chunk book p10u2d1 p10u2d2 306 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d1 i n := chunkSafe Cp10u2d2.safe ok
theorem c0 : R 0 8 (p64 [0x16b5ad6b793,0x88eff2d1b0ed4da3,0xaed65a36b7ade5a3,0x65269b6d6b7ade5a,0x365269b6c9cdaeaf,0xb4da9fc56a9b51e9,0xb541a7f1d3452ad9,0xd40b67e367a33351,0x2d9e94a1032731ce,0x9cd38a735f69c472,0xa734e29cd388e3c0,0xe15be9c5c5adf1be,0x9c549a735be3756f,0xa71536b7d39a934e,0x6a4d39afb4e69cd3,0x9a9b4e6a3c6da8f0,0x5a9cdaeafbc28f15,0x6a6c2ba8f629562b,0x7666acd998d96674,0x6669d58c2b794a52,0x94936a691afa1aa3,0x4f4a0e4346525072,0x926d929f96941c94,0x9ca49b65a96941c9,0x49a6dc27f5ea2a54,0x7a8fd283c2fb6318,0xda81637c637477aa,0x258c636c1f419e33,0x54daff53632c648c,0x7536314618c151e2,0xfc5ea7f176a6d4d8,0xb9536a4d4da93536,0x2dd4d8b5166a6d3f,0xa9b536a4d4da9353,0x62c54d8af4fea6d3,0xfa9b51ebed4782d4,0xfe2b5478ab4febd4,0x54a8f51f4a315080,0xbe5294a2794eb4a1,0x688a714a28c5089f,0x13a26c4c89712a24,0xc4888f11a22c4488,0x710a20c4087f0fa1,0xec3c8770ea1cc388,0x55056c562c542025,0x45d289e542b18354,0xa6c37a9b0daa6c35,0xa9b0d219d478654f,0xea0c318610be1754,0xda9b0b6a6d4da9b5,0x369fc2ca7f506a6d,0x49a9b536a6d4da8f,0x5369fd41a9b526a6,0xd4d85751ea3c2aa7,0xf506a6d498530a2a,0x3c14827629562b70,0xaace944f2a258c6,0x30b1c2784d51e12d,0x4784951e11c22843,0x51e1041fa8f07a0e,0xd9583951e0dc1a83,0x3656a4c18b2b51e0,0xbd47a8f51ea4d47a,0x9351ea3d47a8f51e,0xa4d4782d51ea3d47,0xa8f056a3c1482763,0x34f2ad401f2944f,0x29e53ca794f29e4a,0xa0128235b3c042ac,0xd6c81f6660740d81,0x902e0558a0d3cad9,0xe2d9026b656c8115,0xb2c6d6cb1b62d901,0xeb678b65c0b67566,0xb678c6c06ad9e367,0x666c6c05809636c5,0xb201c028036369e5,0x6cb18db1b380126e]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x4a5294a49b4a3,0x945d143d28391419,0x4941ca49b54da7f5,0x26a0e52537253f2d,0x28392935064fd36a,0x9b53e9fc41e941c9,0x49a8327a9fd47e94,0x1a9b5f6c52ac6d50,0xb1be31ba2794eac6,0x31b6122409dc09cc,0x2108421626e4d644,0xcc98c149c149c149,0xc149adf25f052708,0x2935264b6105bf04,0xfea4d41c21684a16,0x5bf25362042c82f6,0x316cb16ca815b3c5,0xb344f29e58c20f84,0x21084095c149c094,0xd938927912584149,0xc2105270527684a1,0x526a4ed0942c9cd,0x7dc94d8b1b2d14e6,0xbee4a0d4d923536a,0x3e945b2a056cf16c,0xd16cd199a89a507f,0xa108293812184210,0xb27123f223b05270,0x52708293842d0942,0xcb460a4e4a0e0a4e,0xa4d49da125070b2,0x73929b15ea6d47b1,0x4aad9502b648dad9,0x702b668ccd3ab183,0xf36b5968dad6f271,0x233e5a3622e9b48a,0xdacb46d65bf6f2d1,0xb2935376b5939a93,0x62a9b539f939f968,0xd949a6d4fe1ed4da,0x8f4daa0d3f913629,0x56cea05b3ab36cf4,0x6669e5b3a794f29e,0x48ee1082fb811184,0x210b27121f221b05,0x270527082938416f,0xc250829382934fe4,0x2e0a4e104e6a4d8a,0xa9b85939c94d8795,0x36a3d8a556cab75b,0x24256cf16cd199a7,0x56308025294a524d,0xa41c82e881901d28,0x390ff94941ca4a6e,0x4a7e5a5072526a0c,0x7eca4a0d36a9b4fe,0xa4d41a6d537a4fe1,0xdf4a0e4a4d418fb5,0x1ea3f4a0d4dafb63,0x18da816360358dd1,0x3ca7d6318db09521,0x80f980f784210b2,0x711eb21e70527052,0x708293842d09420a,0x4e0a4d39afb82938,0x4139c13fa9350764,0xe725361d54da8f62,0x955b2a856c8f15b3,0xc5b346669d58c1fa]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0xf2,0x9e33c24e4efa933b,0xa3dceda933b231ce,0xb9d53a610ce89cf3,0x9a72ce49c738a70c,0xe09bf37a6ecdc9b7,0x35e694c69832e658,0xca59432664c49291,0xd22a434819011e63,0xac708d51a62ec498,0x6507ac6318c53a05,0xf94a2794fac615dc,0x21084149c0dac216,0x3666c646be0a4d49,0xc21684a1085a1284,0x149c149d968c149c,0x941c149d96fc94d8,0x915360ed8a556ca8,0x15b3c5b2c5b344f2,0x9d58c1d781ad81ab,0x8420a4e06a610b26,0xf34f234b05270526,0x9c57dc149a7f3470,0x5270526a4e10b425,0x5270527052765a3,0x5272507052764e3,0x253623d4db2b6295,0x5b26856cb16c8135,0xb348be9d58c24c33,0xe674cd99952665cc,0xa99332263cc6a935,0x26e2d4998b526a4d,0x49961526a0d4992d,0x5a2e2d418b911a16,0xc1cb14a989e318a8,0xd51a794eac60dac2,0x1084210527030f64,0xe2616460e1052705,0x26a4ed0942108293,0x8293526606d0942c,0x9ce4a6c5bd968a73,0x5f72506a6cbfa9b5,0x1ec52ab6540ad9e2,0xd9a2d963334eac61,0x240bec0bdc21084,0x205e6c5dcbac8b9c,0x149c149d8b8c149a,0x7f2df05270829382,0x93527684a1085a12,0x8596f8dd929b16aa,0x6c1bb14aad92dab6,0x55aad9e2d9a2794e,0xac610258b5dad6b5,0xbc5a4b3f97dd8b2a,0x6d2c76b161b596fa,0x935269b56fdacb7d,0x6ff968d94995f2ba,0xa6ede5bfe5a362b6,0x564aba6d16621d4d,0x8314daa0caa95362,0x9562b7023ca513ca,0x756318c243815181,0x4f84210842c9bca6,0xc8a5c149c149c149,0xc149a9b293052708,0x2938416fa93526a6,0xe1085a1285938c94,0xd885536cad8a556c,0xa795b2a056cab35b,0x348be9e53ca7920c]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x4210552,0xdbe10b2713f7239b,0x829382938293842,0xd094210b2d184a10,0x527052765a29cdc5,0xafb4932506a6d23d,0x939c94d8a3536a3d,0x8c5b2a056cf16cb1,0x6cd199a756308260,0xa4e06ae0a4e0486c,0xbee0446491603de1,0x82a96df0859379f,0x991cb840d4c21684,0xa1085a1285938c97,0xf8a10da12d21a416,0x2956281042ace944,0xf29d58c1e2842108,0x23552764e27de472,0x610527084149c149,0xda12842105270527,0x684a164e72536316,0xcb4539b5d5f68fe4,0xa0d4da3d536a3d8c,0x5b2a056cf16cd16c,0xb199a756307fa08e,0xe05ee0a4e0486cbe,0xd378e5923946e31e,0x1084208d549d9379,0xf591c7840cbc205e,0x6d094204ae1684a1,0x64e3218630435849,0xa5294628103fca51,0x3ca89a507b2d6b5a,0xd64e286d7da6d38b,0x6b195b5bd6f2fbb2,0x934db6b5bd6f2d1b,0x2934db6f273f2d1b,0x2fb4daa3c4da9b51,0xe9b541a8f466c52a,0xc502ccf8cce8ccd3,0xab3363183ea8c517,0xa2d4569bca7a7145,0x2a4d13a6f2229c54,0x9a6f1ca89511a210,0x869c50fa1d4e29bd,0x38a6f4e286d7da69,0x3866fcd9a6f3269c,0x4bb9692ce9bca694,0x726e9c538a712329,0xc4879074e29c477a,0x711c69a45f8990d2,0x19c2083f43285d8c,0x628103bca513ca79,0x630c7d0aa1342283,0xd06a0b41281d02a0,0x34027fcfe9fb3f27,0xdcfa9f13826f4d89,0xa7322614ba94526a,0x49c8f9051ea35c5e,0x8973e69d58c62810,0x37ca518c1ca94a52,0x94936a693e26ecdc,0x9b7948c7ca49b65a,0x96941c949ca49b65,0xa96941c949a6dc69,0x3f895d28392933de,0x7b547a8fd283c1eb,0x3d279d8c6281033c,0xa513ca756318c208]) = true := by decide +kernel
theorem c32 : R 32 2 (p64 [0x10552aa610842,0xc9c500a1f3ff23a3,0x819b842c5ae1284,0x149c131a934c3052,0x704be9752dd97da7,0x14b2e2d2bc941a55,0x4a694527c21684a1,0x64e7219e29d4d84f,0x6295628163012f29,0x44f29d58c2558293,0x81ab8293817bb24d,0x814f924b813982a9,0x55308421643a7f64,0x73e10333085a1284,0x21684a161cf219a2,0x943784d6318c6301,0x1f2944f29d58c1c4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32))))
end Cp10u2d1
namespace Cp10u2d0
def R := chunk book p10u2d0 p10u2d1 34 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u2d0 i n := chunkSafe Cp10u2d1.safe ok
theorem c0 : R 0 1 (p64 [0x862087e1e8,0x761c86e1a8661885,0xe168561484e12846,0x1083e0e8360c82e0,0xa8260881e0681604,0x80e02806c1d58308,0x3ca50591558c19f]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u2d0
theorem close10u2 : ¬Possible full target (MorningSuffix.rootState 10 2) := Cp10u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness13 : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [13]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [8, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.and, [12, 17]⟩], 18⟩
theorem upper13 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446655015575194881 : ℕ).testBit (tableIndex x)) 13 :=
  ⟨witness13, by simp [witness13, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_130120__k13

open PEqualNP.Outside.V_meta_130120__k13 in
theorem PEqualNP.Outside.V_meta_130120__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446655015575194881 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446655015575194881 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) := by
  refine ⟨upper13, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h8 : b ≤ 8
  · apply ExactFront.close8u4
    exact ⟨b,u,by change b ≤ 8; omega,by change u ≤ 4; omega,run⟩
  ·
    by_cases h9 : b ≤ 9
    · apply ExactFront.close9u3
      exact ⟨b,u,by change b ≤ 9; omega,by change u ≤ 3; omega,run⟩
    ·
      apply ExactFront.close10u2
      exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 2; omega,run⟩
