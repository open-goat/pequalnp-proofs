import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127642__k14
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
def full : Nat := 18446744073709551615
def target : Nat := 3712944147733414916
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
def rowLeB (ws : List Nat) (r q : Nat) : Bool :=
  ws.all (fun w => !w.testBit r || w.testBit q)
def chainB (d : Nat) (ws : List Nat) (r : Nat) : List Nat → Bool
  | [] => d.testBit r
  | q :: xs => d.testBit r && rowLeB ws r q && chainB d ws q xs
theorem rowLeB_sound {ws : List Nat} {r q : Nat} (ok : rowLeB ws r q = true) :
    RowLe ws.toFinset r q := by
  intro w hw hr
  have val := List.all_eq_true.mp ok w (List.mem_toFinset.mp hw)
  simpa [hr] using val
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
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 66 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
private theorem inExcept {w i p val : Nat} {ds : List (Nat × Nat)} (mem : (w,val) ∈ ds)
    (ne : w ≠ i) (h : val.testBit p=true) : (except i ds).testBit p=true := by
  induction ds with
  | nil => simp at mem
  | cons cur tail ih =>
    rcases List.mem_cons.mp mem with eq|later
    · subst cur; simp [except,ne,Nat.testBit_or,h]
    · by_cases same : cur.1=i
      · simpa [except,same] using ih later
      · simp only [except,List.foldr_cons,same,ite_false,Nat.testBit_or,Bool.or_eq_true]; exact Or.inr (ih later)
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
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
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
def matrixClique (ws vs : List Nat) (budget : Nat) : Bool :=
  isStrictAsc ws && isStrictAsc vs && Nat.blt (budget+2) (ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => Nat.ble b.1 a.1 || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨⟨ndb,nvb⟩,highb⟩,included⟩,covered⟩ := pass
  have nd := isStrictAsc_nodup ndb
  have nv := isStrictAsc_nodup nvb
  have high := blt_lt highb
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (by rw [ble_false_of_lt lt]; decide))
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
def binateClique (ws vs : List Nat) (budget : Nat) : Bool :=
  (!vs.isEmpty) && isStrictAsc ws && isStrictAsc vs && Nat.blt (budget+1) (ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => Nat.ble b.1 a.1 || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨⟨⟨neB,ndb⟩,nvb⟩,highb⟩,included⟩,covered⟩ := pass
  have notEmpty := not_isEmpty_ne_nil neB
  have nd := isStrictAsc_nodup ndb
  have nv := isStrictAsc_nodup nvb
  have high := blt_lt highb
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (by rw [ble_false_of_lt lt]; decide))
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
def rootClique : List Nat := [12297829382473034410,14757395258967641292,17361641481138401520,18374966859414961920,18446462603027742720]
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 9 u).words rootClique (rootState 9 u).bin = true := by
      change Matrix.binateClique roots rootClique 9 = true
      decide +kernel
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 2) (xs := [6, 30, 62]) run (by decide +kernel)
    have two : successiveDrops target 2 [6, 30, 62] = 2 := by decide +kernel
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all

theorem counts {s : Nat} (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) :
    ∃ b u, b + u ≤ s ∧ 10 ≤ b ∧ 2 ≤ u ∧ TwoRun full target b u roots.toFinset := by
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
def wordsFor (words : List Nat) (mask : Nat) : List Nat :=
  words.zipIdx.filterMap fun p => if mask.testBit p.2 then some p.1 else none
structure Codebook where
  lengths : List Nat
  symbols : Array Nat
def extractRows : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, v => v % 64 :: extractRows k (v/64)
def packedHint (s : State) (code : Nat) : Bool :=
  if code % 4 == 1 then
    Matrix.matrixClique s.words (wordsFor s.words (code/4)) s.bin
  else if code % 4 == 3 then
    Matrix.binateClique s.words (wordsFor s.words (code/4)) s.bin
  else
    let rs := extractRows (2*(2^s.inv)) (code/4)
    chainB full s.words (rs.headD 0) rs.tail && Nat.ble (2^s.inv) (successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := ble_le high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def eqOptState (o : Option State) (t : State) : Bool :=
  match o with
  | none => false
  | some s => s.bin == t.bin && s.inv == t.inv && s.words == t.words
theorem eqOptState_eq {o : Option State} {t : State} (h : eqOptState o t = true) : o = some t := by
  cases o with
  | none => simp [eqOptState] at h
  | some s =>
    simp only [eqOptState, Bool.and_eq_true, beq_iff_eq] at h
    cases s; cases t; simp_all
def edges (book : Codebook) (next : Nat → Option State) (split ebits : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    if s % 2 == 0 then
      packedHint t (book.symbols[(s >>> 1) % 16]?.getD 0) && edges book next split ebits ts (s >>> 5)
    else
      let r := s >>> 1
      let code := r % (2^ebits)
      let tail := r >>> ebits
      if code < split then
        eqOptState (next code) t && edges book next split ebits ts tail
      else packedHint t (book.symbols[16 + (code - split)]?.getD 0) && edges book next split ebits ts tail
theorem edges_sound {book next split ebits ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next split ebits ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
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
  | k+1, v => if v == 0 then [] else dictionary[v % 512-1]?.getD 0 :: extras dictionary k (v/512)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 8
  let xs := wordsFor roots ((code/8) % 64) ++ extras dict 5 (code/512)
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
  let word := pages[i / 16]?.getD 0
  (word >>> (width * (i % 16))) % (2^width)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (split ebits : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 4096
      let bits := code >>> 12
      rowOK book next split ebits s (bits % (2^n)) && chunk book bank next split ebits (start+1) len (bits >>> n)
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
  by_cases h : i<n
  · exact safe i (by omega) (by omega) _ get
  · simp [pageBank,h] at get
end SixInputCompact
end Core

open Core Core.SixInputPrefix Core.SixInputCompact
namespace ExactFront
def book : Codebook := ⟨[], #[0xb,0x7,0x13,0xf,0x1b,0x23,0x17,0x2b,0x33,0x43,0x1f,0x27,0x53,0x4b,0x47,0x2f,0x8b,0x3b,0x93,0x83,0x63,0xa3,0x37,0x4f,0x5b,0x113,0x223,0x87,0x107,0x103,0x123,0x10b,0x213,0x3e78608,0x2480008,0x3f,0x308080,0x67,0x73,0xc3,0x6b,0x9b,0x8f,0x268a384,0x243,0x57,0x153,0x97,0x207,0x3ef2480,0xd3,0xcb,0x143,0xb3,0x163,0x75d348,0x193,0x11b,0x117,0xa7,0x127,0x203,0x1a3,0x3f7db68,0xc7,0x20b,0x18b,0xe3,0x133,0x2a3,0x3e78e28,0x1678e28,0xab,0x14b,0x147,0x9f,0x183,0x3f7c308,0x187,0x3e79648,0x10f,0x7b,0x1c3,0x608080,0xbb,0xcf,0x33cba68,0x423,0x313,0xe7,0x303,0x34f2ca0,0x293,0x12b,0x2c3,0x443,0x6f,0x233,0x263,0xf3,0x1e3,0x383,0x77,0x2cf34c0,0x253,0x323,0x238ba68,0x2baba48,0x3a8a384,0x1d3,0x3ef2ca0,0x283,0x5f,0x33cba28,0xe79648,0xb7,0xdb,0x2baba68,0x3ef34c0,0x167,0xeb,0x186388,0x197,0x75d648,0x227,0x13490c0,0x7f,0xd7,0x173,0x217,0x1c78608,0x247,0xaf,0x1a7,0x307,0x1cb,0x21b,0x1b3,0xb288a0,0x3fde388,0x3e7965c,0x413,0x19b,0x403,0x2584308,0x27df3c4,0x2eaa384,0x35f2ca0,0x3ff6584,0x13b,0x343,0x2ca0828,0x1349678,0x33cbae0,0x287,0x3a3,0xf7db68,0x1b6ba88,0x2eaaba4,0x3e78e08,0x1c7,0x2ba2cf0,0x3e7a480,0x3f5c308,0x3fde384,0x137,0x1ab,0x30b,0x608384,0xb28e78,0x3e5c608,0x3e79608,0x3f5d368,0x28b,0x1b68308,0x1d7db68,0x33c34f0,0x34c1048,0xfb,0x503,0x155c308,0x36cba68,0x333,0x75d368,0x1df6584,0x3acb3c4,0x18f,0x2e3,0x779648,0x1c78e28,0x2df75c4,0x36de384,0x15b,0x16b,0x393,0x679648,0x155d348,0x1678608,0x186ba88,0x1b68608,0x1b698e0,0x1b6bae0,0x1d7c308,0x2babae0,0x3ef2c80,0x3ef35c4,0x1e7,0x75c608,0x75d678,0x75f4c0,0x268bbe4,0x27de480,0x27df5c4,0x33cbe78,0x36de584,0x14f,0x273,0x77db68,0x167aca0,0x1b69808,0x1b6ba80,0x1b7c308,0x2babac0,0x2babe78,0x35f6da4,0x3aaaba4,0x3aca384,0x3ae2480,0x3e5c308,0x3ef2584,0x3fde688,0x25,0xf7,0x157,0x22b,0x363,0x603,0x23824f0,0x248a384,0x2ca0808,0x2eaba68,0x34f2480,0x36ca384,0x36cba28,0x3aaa384,0x3e78408,0x3e7db68,0x3ef3480,0x3ef6584,0x31,0x1f3,0x3c3,0x308678,0x3098e0,0x55d348,0x1578608,0x1678b28,0x1868308,0x1b6baa0,0x1c79648,0x1cf2480,0x1cf2ca0,0x1cf34c0,0x2480048,0x24f34c0,0x25f75c4,0x268a3e4,0x26df5c4,0x2eaba48,0x33cbaa0,0x36df5c4,0x3a4935c,0x3a78608,0x3e78308,0x3e78628,0x3e78c28,0x3e7aca0,0x3ef2da4,0x3f7c380,0x3f7d348,0x3fdf3c4,0x3fdf3c8,0xef,0x11f,0x12f,0x1d7,0x1eb,0x24b,0x2b3,0xb2bac0,0xb2bae0,0x134baa0,0x135d678,0x1678c28,0x1678e68,0x1868608,0x1b68e28,0x238ba48,0x23aba68,0x23abae0,0x26df3c4,0x2babac8,0x2ce34c0,0x2cf35c4,0x2eabac0,0x33cba08,0x34e2ca0,0x34f2da4,0x35f6584,0x36cbae0,0x36df3c4,0x3a68308,0x3ae34c0,0x3b7db68,0x3e78e68,0x3e7b4c0,0x3ede480,0x3ef6da4,0x3ef75c4,0x3f7cb68]⟩
def extraWords : Array Nat := #[0xf0f0f0f0f0f0f0f,0xff000000ff000000,0x8888888888888888,0xf0f00000f0f00000,0xcccc0000cccc0000,0xc0c0c0c0c0c0c0c0,0xf0fffff0f0fffff,0xff00ff0000000000,0xff00000000000000,0xcccccccc00000000,0x3333333333333333,0xaaaa0000aaaa0000,0xffaa0000ffaa0000,0xff0f0f0fff0f0f0f,0xf000f000f000f000,0xcc00cc00cc00cc00,0xffff000000000000,0xffffffffcccccccc,0x3f3f3f3f3f3f3f3f,0xc0c00000c0c00000,0xffaaffaaffaaffaa,0xa0a0a0a0a0a0a0a,0xffaaaaaaffaaaaaa,0xffff0000ffff,0xa0a0a0a0a0a0a0a0,0xf0f00000f0f0000,0xff00ff00ff00ff,0xcc000000cc000000,0xc0c0c0c0c0c0c0c,0xfff0fff0fff0fff,0xcc888888cc888888,0xcc88cc88cc88cc88,0xffffff00ffffff,0xffffffffffffff,0x3f3fffff3f3fffff,0xf0000000f0000000,0xfafafafafafafafa,0xcccc0c0ccccc0c0c,0xf0f0f0f000000000,0xff00f000ff00f000,0xff00aa00ff00aa00,0xffffffff,0xff880000ff880000,0xffcc0000ffcc0000,0xff0f0f0f00000000,0xff0fff0fff0fff0f,0xffff0f0fffff0f0f,0x5555555555555555,0xcfcfcfcfcfcfcfcf,0xff0f0f0f0f0f0f0f,0xffccffccffccffcc,0xffffffffaaaaaaaa,0xaa00aa00aa00aa00,0xfcfcfcfcfcfcfcfc,0xff0fff0f00000000,0xfff0f0f0fff0f0f0,0xfffff0f0fffff0f0,0xf0f0f0f0f0f0f0,0xa0a00000a0a00000,0xcc0ccc0ccc0ccc0c,0xff00ffffff00ffff,0xff88ff88ff88ff88,0xffffaaaaffffaaaa,0xf0f0f0fffffffff,0xfffffff0fffffff,0xc8c8c8c8c8c8c8c8,0xcc0c0c0ccc0c0c0c,0xff888888ff888888,0xcccc000000000000,0xffccccccffcccccc,0xf0f0f000f0f0f0,0xf0f0f0f0c0c0c0c,0x8888000088880000,0xaaaaaaaa00000000,0xafafafafafafafaf,0xff000f00ff000f00,0xff333333ff333333,0xffffff00ffffff00,0x3333ffff3333ffff,0xaaaa0a0aaaaa0a0a,0xf0f0f0f00000000,0x3f3f00003f3f0000,0xc000c000c000c000,0xcc00cc0000000000,0xcccc8888cccc8888,0xccccc0c0ccccc0c0,0xcfcf0000cfcf0000,0xf0a00000f0a00000,0xf0c00000f0c00000,0xff00cc00ff00cc00,0xfff00000fff00000,0xffff0f0f00000000,0xffffaaaaaaaaaaaa,0xcccccc00cccccc,0x3737373737373737,0x7777777777777777,0x8888080888880808,0xcfcf0f0fcfcf0f0f,0xff0a0a0a0a0a0a0a,0xff0f0000ff0f0000,0xafaf0000afaf0000,0xafaf0f0fafaf0f0f,0xcc88888888888888,0xccc0c0c0ccc0c0c0,0xccc0ccc0ccc0ccc0,0xf0a0f0a0f0a0f0a0,0xf0c0f0c0f0c0f0c0,0xff008800ff008800,0xff0fff0f0f0f0f0f,0xff88888888888888,0xffaa000000000000,0xffaaaaaaaaaaaaaa,0xfff0fff0fff0fff0,0xff000000ff0000,0xc0c00000c0c0000,0xf3fffff0f3fffff,0xf5fffff0f5fffff,0x33ff33ff33ff33ff,0x8a8a8a8a8a8a8a8a,0xc0c0ccccc0c0cccc,0xc0c0ffffc0c0ffff,0xc888c888c888c888,0xcccccc00cccccc00,0xcf0fcf0fcf0fcf0f,0xf0f0fffff0f0ffff,0xfaaafaaafaaafaaa,0xff00c000ff00c000,0xffffc0c0ffffc0c0,0xffffccccffffcccc,0xf0f0f0f0f0f0f,0x77777777777777,0xf0000000f000000,0xf000f000f000f00,0xf3f0f3f0f3f0f3f,0xf5f0f5f0f5f0f5f,0x3377777777777777,0x33ff33ffffffffff,0x3f3f33333f3f3333,0x3fff3fff3fff3fff,0x8800880088008800,0x8a8a0a0a8a8a0a0a,0xaa00aa0000000000,0xaaaa2a2aaaaa2a2a,0xafafaaaaafafaaaa,0xc080c080c080c080,0xc0c0c000c0c0c000,0xc0c0c0c000000000,0xc0c0f0f0c0c0f0f0,0xcc0c0c0c0c0c0c0c,0xcc0ccc0c0c0c0c0c,0xcc0ccccccc0ccccc,0xcf00cf00cf00cf00,0xcf0f0f0fcf0f0f0f,0xcf0fcf0f0f0f0f0f,0xcfcfffffcfcfffff,0xf0a0a0a0f0a0a0a0,0xf0c0c0c0f0c0c0c0,0xf0f0000000000000,0xf0f03030f0f03030,0xf0f0c0c0f0f0c0c0,0xf0f0f000f0f0f000,0xf888f888f888f888,0xfafa0000fafa0000,0xfafafafa00000000,0xfcfcf0f0fcfcf0f0,0xff0aff0a0a0a0a0a,0xff0cff0c0c0c0c0c,0xff0f0f0fcc0c0c0c,0xff0fffff00000000,0xff0fffffff0fffff,0xff88000000000000,0xff88ff8888888888,0xfff0f0f0f0f0f0f0,0xffff3f3fffff3f3f,0xffff8888ffff8888,0x77ffffffffffff,0xf00000f0f00000,0x777077707770777,0xaaa0aaa0aaa0aaa,0xf0a00000f0a0000,0xf0c00000f0c0000,0xf0f000000000000,0xf0f0a0a0f0f0a0a,0xf0f0fff0f0f0fff,0xf0f3f3f0f0f3f3f,0xf0fffffffffffff,0xf3f3f3f0f3f3f3f,0xf5f5f5f0f5f5f5f,0x30f030f0f0f0f0f0,0x3777377737773777,0x3f3f3f3fffffffff,0x3f3f3fff3f3f3fff,0x3f7f3f7f3f7f3f7f,0xcf8fcf8fcf8fcf8f,0xcfcfcccccfcfcccc,0xf030f030f030f030,0xff0c0c0c0c0c0c0c,0xff0f00000f0f0000,0xff0fff00ff0fff00,0xff3fff3f00000000,0xff3fff3fff3fff3f,0xffff3f3f00000000]
def p10u3d0 := pageBank extraWords 13 1 9 #[0x1fb]
def p10u3d1 := pageBank extraWords 12 18 15 #[p64 [0x13f62fecffda,0x1fb1bf61fcea7d31,0xfa62f4dfe9bdd03f,0xa07b45fe8bf561f2],0x2fd85bb]
def p10u3d2 := pageBank extraWords 11 92 25 #[p64 [0x60b,0xf10b00fe45807b20,0x817ea040bd50405f,0xa8782fd42c03e916,0x1e482187c810c36,0x41061f20a30f90f1,0x87c880c3e41861f2],p64 [0x401,0xed0200e682807b40,0x435da2001ed0300f,0x480863b20437d900,0x1fc8205fe8102f7,0x41017fa0a0bf50f0,0x5fe8802fd41817ea],p64 [0x61b,0xf9040dee8286f740,0xe5ba0c1bdd030de,0xc81007f40803ba08,0x1ed0500fe8006bf,0x43c03da2001fd060,0xf680863f20437f9],p64 [0xa18,0xbd001eee83063f40,0xfbfa0618f90f0c5,0xe88062f4f4313a0c,0x18bd7d0c5e81862e,0x40837ba081bfd0f0,0xdee8806f741837fa],p64 [0x14,0xfd8009fe8100fe60,0x807b30060f902153,0xe810a9741054fa0a,0x2a7d0f153e880a9f,0x41854fa062a79020,0xc5e810627410317a],p64 [0x21fd0210e,0xe800877408097b04,0x49d8003fe810167,0x6100b7b004ffd000,0xf7e801dbf4080dbb]]
def p10u3d3 := pageBank extraWords 10 150 34 #[p64 [0x40405da,0x81010172a040b00f,0xa4102c03a9080b00,0xf24782c03c9040b0,0xf24102c03891601,0xd724982c03c9040,0x4185c81010613204,0x5184c8201461720,0x406186c8005061f2],p64 [0x40b00ee,0x4202c03d90a0b00f,0xa4782c03d9200b00,0xfa4302c03c900000,0x9fe4102c03d9040b,0xe64282c03c9160,0x10d764802c03c906,0xb00f04004c03d90,0x4d05faa680817aa],p64 [0xf00f6,0x4004003f9000600f,0x6400009bfa004d01,0x6e81010177a04040,0x5ce8002c0ff90405,0x5ca82014176a000,0xb0f7e4101817aa00,0x1405fa8100c17e20,0x40305e88102c03f9],p64 [0x7600f6,0x4100c03d2040300e,0x481004315904010c,0x46400f4039906010,0xc744001c03d90401,0xde64086837d9060,0x10df44007803d900,0x200fe4000803b90,0x400f64001403f9],p64 [0x1a0c5e,0x400f403b90c010c7,0x6400000ff904010d,0xee4200437d920010,0xdee4300437d90000,0xf7e4003803da000,0x110f647008039a04,0x110e641014031a0,0x4f00f6401f403d9],p64 [0x77e,0x8000443f9000e016,0xe8100443b9040400,0xd681010031a04050,0xce82014035a004f,0xfe4000435d9007,0x600fe41018039a00,0x1400f68100431790,0x4010c4e428043179],p64 [0x3c7e,0x8100c317204030c4,0xc800f407b27a060c,0x4e801e4317a00780,0xc5e9e80c31320404,0xdce8001c37f9001,0x30dfe4100c37b208,0x50dce8005037ba0,0x6396e8000ce5b2],p64 [0x310ec,0x80008c1f20002306,0xc81010547a040415,0xe81014543a08051,0x51e8101854ba0014,0x153e8100c54f2040,0x3152c81018313a00,0x140c5e800f40dba0,0x3cfe8004c31f9],p64 [0x410de,0x81010433a000410c,0xe800080f7a000203,0xce80014433a00050,0x3de800089f3a0004,0x27de8001843ba000,0x20a4ec000047fa00,0x209ee80000a5fa0,0x310fc8100c43b2],p64 [0x23fe80000bdfa00,0x223ee80008bdba0,0x2123ee80084bdba]]
def p10u3d4 := pageBank extraWords 9 77 43 #[p64 [0x40505806120,0x8a00f64100c16,0x1e0820182c03810,0x20980732000052,0xf6410101601a48,0x20202c0309004d05,0x80792001c0b00f26,0x68081601c48e0102,0xc0389008a0580792,0x8260b00e2401481,0x601e480010506132],p64 [0x203007320,0x1400f64000816,0x7bc800102c0f390,0x8ff2000414,0x5ca810101601ac8,0x20202c0319040505,0x80652100a0b00d24,0x10181601c4800a02,0xc03c900000104f72,0x4d00f6401340,0x401cc8e0102c0399],p64 [0x227806320,0x2300f640000f0,0x1ec800180443d10,0x4030088722380401,0xc464100c0218a88,0x2018043111003d01,0x8072200040700d64,0x80e018c820180,0x43791000202006b2,0x40400c6400080,0xa019c80020140359],p64 [0xe01007320,0x1c0202468101002,0x218c800113c03390,0x20a00634080c01,0xc46400f40c01cc8,0x1e403d9000001,0x1ef200000203ce4,0xa07bc820200,0x4371900000091fb2,0x12f76400080,0x247cc8001004bd99],p64 [0x10108f1a0,0x41091e34000407,0x10ce4000028219d0,0x8473a000030,0x87e200046010ec4,0x8282a1d000104,0xc313900001e84f72,0x520c5e400080,0xe1b9c800003803d9]]
def p10u3d5 := pageBank extraWords 8 6 38 #[p64 [0x40723c6,0x40108c031901c020,0x3c64010500319000,0x211ce60a02c0309]]
def p11u2d0 := pageBank extraWords 13 1 9 #[0x1fa]
def p11u2d1 := pageBank extraWords 12 30 17 #[p64 [0xcfd,0x1ffe83ff4e3fa10f,0xd19fe8d7f42bfa06,0xfd1b7e867f44bfa0,0x3fd01fc807f203d9],p64 [0x47f411fa27f,0xd057e84bf495fa34,0xfd017e80b749dfa0,0x4fd1cfe817f503fa]]
def p11u2d2 := pageBank extraWords 11 228 26 #[p64 [0xc00f64f,0xc03d9010d764bc03,0xd91000f64cc03d93,0x500f645403d90142,0xf64b803d90300f64,0xc03d1010ef64c40,0x3d9010b7652c03d9],p64 [0x1900f649,0x403d90300fc4c403,0xf91100f642003d90,0xa00f644803d94a00,0xf64d003d90128f64,0x803d90200e65380,0x3d90500f660403d9],p64 [0x8100fe43,0x3f93f00fe40435,0xf92f00fe43c03f90,0xf00f65c403d91000,0xfe4cc03f93500fe4,0x5403f92e00fe4180,0x3f90600f64d803d9],p64 [0x3e01fc81,0x807f21100fe42003,0xf92700f642803f91,0x200fe4d003f90200,0xfe40803b94e00fe4,0x1003f90400f64e40,0x3f93900f641403f9],p64 [0x3501fc85,0x407f21101fc82007,0xf22701fc80807f20,0x201ec93807f20401,0xfc8e407f20501fc8,0xc93f2af01fc83c0,0x7f21001fc80d19f2],p64 [0x1dfe84,0x33fa1112fe80149,0xfa25057e8084bba0,0x51fe8940bfa2506,0x7c80085fa1101fe8,0x2007fa0201fe8080,0x7ba0c01fc8fc07f2],p64 [0x10037e81,0x8a7fa0029fe8186b,0xfa15037e81827f90,0x9fe4086dfa021b,0x6e8d80bea110cfe8,0x2033fa0a0cfe8083,0x3fa020cee81433fa],p64 [0x11037e82,0xdfa27037680127,0xfa02037e8080dba4,0xe037e8100dfa3903,0x7e8140dfa060a7e8,0x29fa80037e8181,0x9fa3f037e83c0dfa],p64 [0x165e8c,0xc05ba33027e800d7,0xfa0a1afe8011dfa1,0x10afe85411ba1505,0x7e8001bfa0006de8,0x5405ba15027e800d,0x5fa00107e8541fba],p64 [0x407fe80,0x49fa7e07fc83c3d,0xf9000f7e400b7fa0,0x2dde9c405ba0034,0xfe82021ba002a7e8,0x821ba04087e8003,0x9fa0f086e80059fa],p64 [0x50a7e80,0x14bfa002d7e800b5,0xba00507e89c19fa0,0xa067e808193a0014,0xfe80053ba002afe8,0xfc097a0807ee83c1,0x5fa1207fe8081fba],p64 [0x40a7e81,0xff90003fe40051,0xfa00146e800adfa3,0x9025e8440b7a2702,0xfe8008bfa05257e8,0x80bba0202de8080,0xb3a0402fe8100b7a],p64 [0x20e6e91,0x805ba17016e80143,0xfa003dfe844097a0,0x8027e8013dfa0405,0x7e84809fa34027e8,0x809fa02026e8080,0x97a02024e81049fa],p64 [0x8016e80,0x13fa02057e84805,0xfa38017e80071fa4,0x6017e8002ffa0204,0xee8084fba02056e8,0x4805ba02256e8d00,0x5ba02126e8e005ba],p64 [0x2efe8008,0x1f91208be84810fa]]
def p11u2d3 := pageBank extraWords 10 596 35 #[p64 [0x1518807b2007,0x700f44440216ec84,0x42dd90a0085bb2,0x4010b764080216c,0xc828042dd90c0085,0xba220010b7645402,0x16e88892c03d90a2,0x5807b2044b00e641,0x49601ec8019403d9],p64 [0x2e01807a2220,0x10ef6420021dec81,0x43bd9020087732,0xa010ef6414021de,0x480004e7d9100087,0x7b2043100f640862,0x1cc8015c03d9310,0x6007b262010d7640,0x13001ec988d403d9],p64 [0x3f01807a26a0,0x300f44540601e888,0x80c03d10801807a2,0x40300f44080601c,0x8a700c03d1050180,0x7a2064900f46bc06,0x1e88180435d12f0,0x1807a2200300f440,0xd1801e89f00c03d1],p64 [0x150086bb2002,0xf64080285cc80,0x509d9001b805b2,0x6400f64b80401c,0xc9700435d92f1700,0x7b2003c00f64b820,0x1cc8880c03d9080,0x1807b2040300f640,0x80601cc8600c03d1],p64 [0x20800732001,0xc00f6440021aec80,0x1f003d90016007b2,0x2c00d64cc0401c,0xc9980435d90a1a80,0x7b2008e00f64442a,0x1ec8a8200399150,0x5007b2000d00f640,0x1a01ac8a8080399],p64 [0x20086b320a0,0x10d7671c021aece1,0x80435d90048007b2,0x5c00b64009801e,0xc801300399001300,0x7b2002600f2400a0,0x1e89780803592f0,0x1006325e0500d642,0x2001cc8015003d9],p64 [0x31007b2005,0xa00f6400b401cc85,0x3003d9020600632,0x6600f64005201e,0xc800a40399002a80,0x7b200015bf642002,0x1aec8500435d9120,0x86bb268010d7640,0x2b6ec8100435d9],p64 [0x340100732040,0x128e64083801cca3,0x80399170100732,0x40142664380401c,0xc801ec03d9110280,0x6b2004500f641494,0x1ec82804a3d9020,0x280732040500d640,0x80a018c82804e7d9],p64 [0x123b2241,0x100b644810016c88,0x804a2d9080100732,0x900f64081401e,0xc8900803d9460100,0x7b2001700f643804,0x1ec8003803d9020,0x480732040a00e644,0x80401cc811280399],p64 [0x201807e2040,0x300ec4100601e89c,0x80c03d10501807e2,0x1e0300f44400601f,0x88300c03d1021880,0x772083100f6400ae,0x1fc878c403d9004,0xc007f2000600f640,0xba01ec801b403d9],p64 [0x20c807b2041,0x900e64143201ec80,0xec03d9100c807b2,0x222500f64014801e,0xc9282803d9021280,0x73200a300f64940a,0x1ec9283003d1002,0x1007b2220300fc42,0x601f89380c03d1],p64 [0x606007b27e0,0x600f6418021aec97,0x81803d91003007b2,0xc5300f6400a601e,0xc830d403d9150300,0x7b25c0600f64086c,0x1ec810d80399360,0x280792221900f642,0x3201ec8506403d9],p64 [0x20300772080,0x600f64e40c01ec80,0x5003f90f03007b2,0x5300fe4440c01e,0xc8401803d9004980,0x7b2040600f64080c,0x1cca701803d9050,0x3007b20c1400f640,0x2801ecc001803d9],p64 [0xa1a807f2000,0xd00fe4001a01bc8a,0x80803b91502007b2,0x6a00f64004001f,0xc8a83c0399001b80,0x5f2006400fe4b804,0x1dc9701003d9391,0x7007b2000f00f640,0x7801fc9704003b9],p64 [0x2d806b2e20,0x200e6400d201ec84,0x4003b9002a007f2,0x41000ee4102001e,0xc8007003f90f0800,0x7721e1000e6400f8,0x1fc800b003f9001,0x6006f2660200ee4c,0xc0801ec801ac03d9],p64 [0x13007d2005,0xfc4bc0401bc97,0x80803392f02806f2,0x40f00ee4101e01e,0xc8009003f9080780,0x7321e0a00f64481e,0x1ec8103c0399001,0x2007b21e010d765f,0x81e01e88016c03d9],p64 [0x2d007f2005,0xa00ee4014001ec93,0x83003d90a06007f2,0x40c00ce4005201f,0xc800a403b9002a80,0x7f27e0400d641002,0x1aac8017002f9002,0x6007f2004c00ee40,0x801ec8009803f9],p64 [0x14007b2002,0x800e6400ac01ec80,0x435d91102806f2,0x4e0500f64008a01f,0xc8101403b9020280,0x6f2040500ce4100a,0x1ec820140379040,0x2806b20a1400f640,0x14a01ec8018803f9],p64 [0x1102006b2100,0x400f64013c01ec82,0x2803d91202007b2,0x680400f64080801e,0xc810100399020200,0x6b2040400c641048,0x1ec8205003d9001,0x4007f2002800ee40,0xac01fc9c8100359],p64 [0x20480772042,0x700e64081401dc89,0x803b9340100772,0x42400ee4084801c,0xc9c0080399020e00,0x7728c0200ee45c04,0x1dc8700803b9005,0x807b2007b00fe40,0x80801bc810100339],p64 [0x1580ee47c0,0x201ec8080c03d900,0x5007f2000184fe2,0x5d00fe44822017,0xc8902002f9080100,0x772000900fe40814,0x1fc8900803f9380,0x1007b2003800f640,0x2e01fc8003803f9],p64 [0x20280e64080,0x501dc80806499900,0x1b007f2003600f64,0x100f01ec8081e03d,0x90000145f2000187,0xbe2041001ec81020,0x3f90007007f20f0,0x800f64223e01fc8f,0x81003d9000ac07f2],p64 [0x80100f64000,0x901fc8008803f901,0x2407b2021380f64,0x42401ec8083803d,0x92200807b2110200,0xee4100401fc80808,0x3b9010100732000,0x181fe2002801fc80,0x5003d9010140772],p64 [0x17ff2100,0x201ee8001203fd00,0x5c07f2020480f74,0x2e0201ec80818039,0x9000a407f2001480,0xf64221501fc85410,0x3d90003407f2000,0x680ee42a0201ec80,0x15803f90000c81f1],p64 [0x20506774220,0x50cde8008a19fd01,0x14333a00050eff4,0x21dce8202019d,0xd0015033fa021282,0xb74222502de8084a,0x59d1282819f2021,0x2832640011217e80,0x442dd0010819f2],p64 [0x284ff2000,0xc09fe4007e13fc80,0x4ca5f9005704ff2,0xf09fe4002013f,0xc800d427f9000a84,0xff200c909fe4086c,0x5b5010d80b2a080,0x10677400090cfe80,0x81419fd0102433ba],p64 [0x322ff2000,0x45fe4001a06bd00,0x123fa020304f72,0x1409fe4010013f,0xc8014c27f9000884,0xff2000809fe4004e,0x13ec8000827f9000,0x104f72004e09fe40,0x813fc800e427f9],p64 [0x301ff2002,0x8036e8080a069d00,0x29fa020305274,0x611fe4002214b,0xd0000829ba000105,0x2f400020a4e80028,0x23fc8000047f9003,0xf81b740406064e80,0x5206dd000183df9],p64 [0x8883f4000,0x8106e8000420dd00,0x1041fa000683f74,0xd07ce8002a24d,0xd0003c41ba000a87,0xb720006207640000,0xbffc800e00dda021,0x381b347002036680,0x92fd010100d3a],p64 [0x8836f4000,0xd046e8001a0afd00,0x34df7a000682274,0xd055e8001a58b,0xd0005413ba150102,0xb74000d014e8001a,0x4bd0a808093a000,0xa81ff20002356e80,0x58fd000010ff9],p64 [0xf2cfe2005,0xb014e8000469dd00,0x113f9020204274,0x1003fe400081cb,0xd000403db9001616,0x6f4002c014e80058,0x4bd19808093a001,0x981ff2000235ee80,0x59fd000010df9],p64 [0x14812f4002,0x9024e8000855bd00,0xfc0f79120403d74,0x1707ee808080f9,0xd0003c0ff9000010,0x7f2000f3d7c800fc,0x1ef8800203db9000,0x507bf200120f7e40,0x41edc800103df9],p64 [0x3801016748c0,0x202ca80808059d00,0x140ff90002116f4,0x80503de4000a07b,0xc81014293a000288,0xff200005cfe40018,0x40fc81024193a021,0x383274040a064e80,0x8480c9d0b8081932],p64 [0x901ff2003,0x403fe4000407fc80,0x80fb9000101ef2,0x203ce4000e1ab,0xc802a80ff9004d81,0xff20028025e80050,0x49d00010ad7a001,0xc81ef20005207e40,0x84e059d01014953a],p64 [0x340101274700,0x20246808081c9d23,0x8093a170101274,0x404124e8000841f,0xc81010293a000208,0xff2040403de40808,0x79c800900ff9000,0xa01ff2001103de40,0x1007fc800280ff9],p64 [0x107f74001,0x7126e80000b8fc80,0x174097a00002ebf2,0x2411021e84810047,0xd04008093a000481,0x2f40404055e84804,0x4bd1c008095a000,0xb812f40409024e80,0x8080a9d09008093a],p64 [0x9025f4000,0x347e8002e08dd00,0x5c15fa000007ff4,0xad0166800e002d,0x90000845b9000110,0x372240204ae80004,0x41dc80008d1ba000,0x127774001704ee85,0xc040add0000939ba],p64 [0x2b7b40000387c80,0x22fc8902004ba]]
def p11u2d4 := pageBank extraWords 9 535 43 #[p64 [0x22050085ab20,0x8a010b764101402,0x168c8a060042dd10,0x40c0085a22202001,0xb66401500216ec8,0x68042dd1000d00,0x85aa25404010b644,0x800216e8820512,0xc0399220525806b2,0x80a4b00c640028c,0xa01ec80011940319],p64 [0x1c00877b20,0x45700c6410c418,0x18c80068c403590,0x23b807a2000477,0xe4400014c01ec8,0x8010042d99000900,0x85bb20814010b764,0x5c0216e8800003,0x82dd904090085b32,0x814010b664b8080,0x216c880070082d99],p64 [0x6401807a2b,0x8040300e4400f006,0x1e0800029c03d91,0x20087732001201,0xef6400001c1dec8,0x2048043b99041c00,0x87732001c020ee64,0x1014021dac820280,0x43b1922050087692,0x80a010ed2410140,0x21d8482080043b99],p64 [0x5c01805a20,0x980300f44013006,0x1c8801300c03c10,0x30807a2bc0403,0xd4578080601888,0x20800c0391001c01,0x807a24006010d744,0x88f80601e8be0400,0xc0391002b01807a2,0x560300d45f0080,0x601c8801b80c02d1],p64 [0xac01807a20,0xda0300f44400806,0x1c8800480c03d10,0x4401807a2001c03,0xf4410240601c88,0x20e00c0391880201,0x8072238040300e44,0x10140601a8820280,0xc031104032480622,0xd80300f4401b00,0x601c8880180435d1],p64 [0x21e007320,0x78010d76400dc20,0x14c880100c03990,0x901807b2002e03,0xf4410240601cc9,0x70100c0391040c01,0x8062200520300f44,0xa40601c8910a80,0xc03d12a080180722,0x1a0300f4400340,0x601a8950100c0391],p64 [0xd05006b20,0x1a015a564005412,0x1cc950102803990,0xd0100632002a0e,0xe640034021aac8,0x888003d9000810,0x73200042000e64,0x80021aec800030,0x803d900370100532,0x6e010d36400001,0xc01ecaf170080319],p64 [0x5e0e01006320,0xb8050096401300a,0x18c803684003990,0x4d007b2001c10,0xe6400013201ec8,0x11f00399002c00,0xad6b200580200c64,0xb0021aac800883,0x40359000d0400732,0x1a0a00f640034d,0xe01ac80068200319],p64 [0x46807a20,0x8120c00c64102818,0x18c8e0103003190,0xa33007b2000466,0xc649020021a6c8,0x2028043519000a48,0x7b2001c4c00e64,0x98c201e0800109,0x8035900021300692,0x42600c6400084,0xc018480011400311],p64 [0x2d01005320,0x1c0900e64700814,0x1cc920700803991,0xc022180732000443,0xe6400383801cc8,0xb8380399220500,0x944b2001c0500d64,0x101494018c820280,0x4a3191c020280632,0x80a0139c640008c,0x401ac80011880319],p64 [0xf807b20,0x1c2d00b6400005a,0x16c800702003990,0xe0100732000043,0xf6401c00401c88,0x190080399000019,0xb3200000224664,0x900812014c800126,0x4039900170480732,0x5c040a00e6400083,0xe01cc8e168080299],p64 [0x42b806b20,0x40600e64000028,0x1ec800031803d90,0x4b007b2000011,0x24364000010486c8,0x368080399000038,0x7a200003200f64,0x32ec800000,0x891d924080100532,0x240900b64005c1,0x1cc800b82803d9],p64 [0x2801807a20,0x500300e44101406,0x1b8820280c03310,0x80501806a2201e03,0xe44103c0601c88,0x28803d1041001,0x8076210200300f44,0x700601f88f0800,0xc039104060180722,0x280300f4410106,0x2018c800115c0339],p64 [0x42502806329,0x4140c00f44109418,0x188800890803d90,0x2210073200840c,0xf4440080601d88,0x480c03f1040901,0x80762084e0300e44,0x10900601c8820e00,0xc03b1220401806a2,0x20080300f4410100,0x601a8820200c0311],p64 [0x43602806920,0x86c0500c24400832,0x1cc800486403d90,0x40a0c807b2081219,0xe6410283201cc9,0x102864035900450c,0x807b2080a1900c64,0x287601ec80010e,0xc031910100c80732,0xa81900f6410941,0x401cc91128140359],p64 [0x4060a006320,0x221400d64000828,0x1cc800105003590,0x20a0063200fe06,0xe64101818018c8,0x148180399005c03,0x5b2004c0600f24,0x18a001e8af0101,0x80319000d03006b2,0x9100f6400dc0,0xc016c801e01803c9],p64 [0xd07806320,0x2a2400e64003c40,0x1cc801b80802b90,0x3702005b200c804,0xd65700808018c8,0x170a0039900021e,0x77200083c00f64,0xdc20015c820201,0x8031900280300732,0x41400ce400012,0x401ec82028180319],p64 [0x40e006b20,0x585900d6400b004,0x19c801601003596,0x602020063200046b,0xe640000b201ec8,0x69600359000d01,0x672001a0400d64,0xa80808018c80011a,0x8039900002c007b2,0x42000ee400104,0x1ec800683c0399],p64 [0x213006f20,0x42600da4000808,0x18c800109803390,0x21300652000450,0xcc401700a013c8,0x20140359040407,0x8063248100f00a64,0x5c1e01cc80079e,0x803d1005b0100632,0x46900e6400000,0x9afc82020400319],p64 [0x42b006b20,0x84e0500c65c0080a,0x18c820201403190,0x422806b2080a14,0xc640008c4019c8,0x2048300339042706,0x63208140c00ce4,0x109018018c801481,0x35900290200632,0x85500d6400982,0x801e480010100359],p64 [0x902006b20,0x8080a00d64900808,0x1ac800b81003590,0x409020063208080a,0xc64900808018cb,0x401010031904040e,0x63318040400c64,0xb80808018c8e0101,0x31904041200632,0x8081400c6400a00,0x801ac80140100319],p64 [0x34007b20,0x1f00fe400005a,0x17c80000c805b92,0x4020480572000468,0xe6400093a01cc8,0x1270039900020f,0x80772002e2400e64,0xb404015c800110,0xc03b9005d02006b2,0x4822040096490200,0x8016c88010100319],p64 [0x4040800e640,0x200303fc4001038,0x3b9000800c3db10,0x111580ee4005608,0x1ec800ad5603b90,0x158200732003e04,0x80f6400560201cc8,0x8280399000000,0xc47f100020184f62,0x197e490200,0x4015c800902402f9],p64 [0x201907620,0x880901ec8400808,0x399000481007720,0x4090200e6408081c,0x1cc800440607b88,0x400c0ff1000201,0x81ee200040303cc4,0x140607b8820480,0xc933200440112664,0x597c400200,0x61ed8800100c3db1],p64 [0x170400f640,0x403116e4005c12,0x3d9020483007320,0x110680ee4001a08,0x1ec80034de03b90,0x68200732001504,0x80f64001a0201cc8,0x6ef9000000,0xc45f100440400f64,0x6e016c800080,0x622d8800100c81b1],p64 [0xae0104e720,0xd09de4000190,0x137c800031027d90,0x1e04fd2000019,0x117e400083222dc8,0x1024773a000205,0xee7400001944fe4,0x1094140c99000110,0x8193200000897ff2,0x22fee400001,0x85ff8800000c45f9],p64 [0x108ef20,0x211ce4000046,0x52bc800000183f90,0x20a04e7200007f,0x9ee400084e13cc8,0x10102739000014,0x4f7200040509ce4,0x818139c80000a,0x427b900006504df2,0x9f09f6400004,0xc13f4800023c27f1],p64 [0x202082740,0x2003fe400001a,0x249d000005483b90,0x687b7200000d,0xf4e40000401edc8,0x10188199000000,0x303f200040603ce4,0x4149d000000,0x47f900020308e72,0x41411ce400002,0x223bc800000847b9],p64 [0x161d2f20,0x2c03de400cc04,0x79c8000008b33a0,0x1d3f2000002,0x436e400001a75bc8,0x5445b9000006,0x82674001a02054e8,0x1a07bc800a80,0x80f3900000116274,0x3afe400000,0x487dc800002441ba],p64 [0x206102720,0x40c20ce400083e,0xc9900000a40f790,0x1481e72000055,0x3de400001e1fdd0,0x103c0f39000007,0xafbe200007a0f7c4,0x48101e5c800005,0xc3db900020207a72,0x5efe400082,0x79c80000700f79],p64 [0x170101e720,0xa903be40000c8,0x7bc80550080f390,0x4b81ff200049b,0x3ce40000ae07bc8,0x2500fd9000014,0x1ef200002803ce4,0xac07bc800101,0x4813900020281e72,0x4503de400080,0xa239c80010304539],p64 [0x20a01e720,0x5d03de4004822,0x73c80090200ef90,0x80101e72000009,0x3de400081407bc8,0x90080f7900000b,0x81ef200040903ce4,0x814079c800900,0x80f3900340101e72,0x42403ce400083,0x8079c80230080f39],p64 [0x10eb720,0x21d664000004,0xbbdc800005c45b90,0x12f372000009,0xfee80000481fdd0,0x5c83b9240801,0x1074002409021e8,0x81fbd000101,0x453924020481074,0x4040fce800080,0x8419c80010104739],p64 [0x41764,0x67f9000000,0x75f90000000ebb2,0x80fee800000,0x482cc8000008cfb2]]
def p11u2d5 := pageBank extraWords 8 170 50 #[p64 [0x14c02,0xe640000018c03d,0x900003e010b74400,0x70202d990000c6,0x200e640020f8042,0xd9100001c090b664,0xe010282d990000,0x2e0e0b6444090600,0x42d11102818010b4,0x4400e010302d1100,0x3404010b4440000a,0x8382d91000840010,0xb644002051940319],p64 [0x445603,0xd4402b0400c039,0x100ad560300d4402,0xb0400c031100f812,0x300e4402b0100c0,0x31100dc040300a44,0x21e00c03810001,0x4e0200e640001900,0x83b9900018a0200e,0x64000168083a9900,0x1c090ee6400007,0x703b99003804050,0xec6400e010143b09],p64 [0x341003,0xc440150480c039,0x10034040300c4400,0x1b803d1011010,0x300e440002180c0,0x3c10000dc0200e44,0x1900807910110,0x120300e4402d0100,0xc02910038120300e,0x440022180c038100,0x38380300e45c0202,0x80c0311102406490,0xc44000011840311],p64 [0x380426,0xc6400e01098030,0x90038045000c4400,0x54659900001a,0x900c6400d010280,0x31900002a2d00a64,0x683803190000,0x122000e640000708,0x399005c100300e,0x440170480c039110,0x24180300c4401106,0x80c0351003410030,0xe4400d3780c0351],p64 [0x15002,0xe6401207024029,0x900b4044300a6400,0x490c039900002e,0x2d00a640000707c0,0x39900b4040500864,0x20290c03090000,0x48d00c440001900,0x8191900b4040c008,0x6400e04830031970,0x8140c00c6400205,0x198031900084c610,0xd04002131840301],p64 [0x10103803,0xc444040800c031,0x10010380300d4400,0x20a00c0311000004,0x1400c64000012580,0x3990000006700f44,0x400890990000,0x9243640000407,0xc03990000046700e,0x4400001254039900,0x64024ae6400001,0x249099000000171,0x96640000487c0399],p64 [0x84c14,0xc240000787c039,0x90000045900c6400,0x11600319000808,0x2000c64000068900,0x31900dc040400864,0x2020f003190008,0xc5000c44002048e,0xc03190008143b00c,0x6442505030031100,0x8840c00c4500202,0xc0311002408030,0xd444090200c0311],p64 [0x80649,0x114c40020800c0f3,0x10000380303dc400,0x1580d617100007c,0x3116c4000158240,0x7320000040311cc4,0x1207c03999020,0x404008640120481,0x2590000081f00d,0x6400019008091990,0x812040086400202,0x7c031900b404040,0x8640020210c0319],p64 [0x48f,0x9cc4000010ec453,0x90000040c2fcc400,0xb80c45b1000818,0x3114c40000a80c4,0x5b100001a0901cc8,0x107f10000,0x241ec40000100,0xc759100008803116,0xc40020200c453100,0x20040303cc400004,0x80c0f71000812030,0x3cc40020e00c0f31],p64 [0x480409,0x38e40000107c0f3,0x900015202038e400,0x125c0f39000004,0x9403c64000010307,0x5190000001f0f6e4,0x8e9390000,0x151d6640000003,0x44539000000023ac,0xe40000008045b900,0x42003ce400000,0x348339000000021,0x1ce40000127c2719],p64 [0x447c4,0x911b10000,0x43a58c640000005,0xc75990000001f116,0xe40000007c83b900,0x4041d46401204,0x80e39000024090,0x39e40000007c0f79]]
def p11u2d6 := pageBank extraWords 7 14 49 #[p64 [0x68ea3,0x20000680c4531000,0xac0622988001500,0x900a6400000068ca,0x32000068b4021900,0x682406018880ac12,0x300c4405a020287,0x41200000038c7990,0x3180818018880381,0x20c0b4478040a060,0x5a22000068382d11]]
def p11u2d7 := pageBank extraWords 6 1 31 #[0x718c1911]
namespace Cp10u3d5
def R := chunk book p10u3d5 (fun _ => none) 0 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d5 i n := chunkSafe noNext ok
theorem c0 : R 0 6 (p64 [0x240842288a22890,0x2608a5594c2110c9,0x16450164512405c,0xa5252141ae42108a,0x2288a2108a528865,0x1112c1158b2ac490,0x1329482bc0800100,0x8020000510900,0x1c0212044014028,0x80281402a832000,0x20080000003,0x11440325a0118090,0x12a018d290578000,0x401000020002,0x10803001c5108842,0xb402698ac282e400,0x51080000c00,0x10040181a011da01,0x98401f04029800be]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u3d5
namespace Cp10u3d4
def R := chunk book p10u3d4 p10u3d5 6 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d4 i n := chunkSafe Cp10u3d5.safe ok
theorem c0 : R 0 8 (p64 [0x42119941,0x184c108421004230,0x8c26084213044130,0x4c35046118460384,0x61084c608026084c,0x2080013600006450,0x602000028040180,0x6018080000402088,0x106a00c0300cab,0xc0038804110e01,0x15902b0100c154,0x1084665046130421,0x840108c23328209,0x4426098413046118,0xe11842131800056,0x2130820004880001,0x914018080000a010,0x601806450015808,0x41100400c032ac0,0x3000e2002b221c40,0x5640ac040305000,0x180692880,0x3800001c0349c02,0x2c0000c03100401,0x3003101305480240,0xe958023a0000000,0xc0349447000158,0xe019d4201c4038,0x1806200806130,0x310130548096ac2,0x30000000000c0349,0x44001c0000807100,0x6000060188020090,0x1880982a4011807,0x120074ac011d1084,0x2108420084260842,0x1180410aca2027c1,0x289a72bae645c628,0x1a18b8430a44f104]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x6318c,0x63598e618d43198c,0x6d0830366652906,0x8f608c4707c2570,0x3ae0e12108421144,0x5308651090211049,0x1150219446108a52,0x98432892c1150b2a,0xc456256949505404,0x88421304c1304c10,0x8420084c60b82109,0x8413056104a2b098,0x70982b08251584c,0x3801588c6200001,0x366318cb32cc7338,0x36b2cc0670c066c1,0x2d98e0af9ef634e0,0xac2f884210845114,0xc219482130490aa4,0x54086851448108a5,0x2984628889608ac5,0x95621a40acad2909,0x390842108a229843,0x2884810982488a23,0x845294c21944960,0x8a810cab115095a5,0x2541501130200802,0xa01000400,0xc80381a240082400,0x8000c8a001a2002b,0x2400606804005603,0x18800ac802005290,0x8421da05f5042114,0x76a015c10c081a29,0x81b0034534528088,0x1a2982206822e0fa]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x1806000002,0x884400c030100020,0x21104400c04200,0x103001580252589a,0x4451001a0221044,0xc80f541382240a,0xc012ab0c0f40c1a9,0x600100001442,0x6001000008020,0x41a8001184400,0xcc0000d22104800c,0xa09c112014c00988,0xc03000a211,0x2100080c00ac0,0x402080400c030004,0x10060680623b403,0x30809e0805698013,0xb02000000c03000a,0x2100042001000040,0x1000300c00100400,0x340311da0198404f,0x402980118000000,0x180001004400c040,0xe0282901100322,0x8002000210880180,0xe19442210ad009a,0x62b0a8098884231a,0x82308c2108420084,0x611846108c210882,0x308c6a08c23184c1,0x3008130461184200,0x8c23088250851442,0x118d411846108421,0x42308c6a08c606,0xc420944411846309,0x8260102608c23084,0x3e23088250850,0x446088401000108,0x8c0110019c802208,0x420825008c21104c,0x9802201220080f,0x9004005602102b01,0x14407c6721088172]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x300c,0x4011000680076805,0x1a42a8080700003,0x1845100c9680460,0xd20554c018d2909,0x601c000000018062,0x80039c02800090,0x80000060188a202,0x5a01180902aa600c,0x6948424842100401,0x80220044281322a,0x22140238840110,0x4c80203ea00004,0x1004005602102b0,0x114407c132108815,0xe2108420224d288a,0x449a51084c11040,0xad409aa0407d4471,0x1040342709d50201,0xaac38270440d14c8,0x6a8110445322140,0x884e0b8222884e42,0x84ea045408c0031f,0x4020000000001004,0x400c042003000000,0x2804440000008422,0x60038a21108568,0x4d3158540488421,0x84210880108c211,0x84200842002c2e08,0x16e0013d20df4182,0x800581884a1881a2,0x7889908420080208,0x80220044281322a0,0x221441118022000,0x9900407d40011000,0x4c80203e01100158,0x8022880f9082bc4,0x210840449a511408,0x934a2108c220815a,0x81354080fa884391,0x88024034272142,0x75408068222891cc,0x9c1103453201aa0,0x448850221382e088,0xa21384ea045501f9]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x318c6319864,0x18de18cc6e1b0631,0x9811a0d8302a0a85,0x2920481204211445,0x114426090502aa05,0x540a90d0a2815240,0x9822940aa8152194,0xa91120a48a0a48a,0x2481594a42bd0802,0x3805700ac0158630,0xa82a0ac280ac007,0xec73044171ce00b,0xc03b1cc3b0ec3b10,0x9000080180000080,0x22006020000340a0,0x208880a603010030,0xc00ac9620220319,0x40220069489a0188,0x8030528080200800,0x100400100320,0xe02090260900200,0x3228070084c1200,0x301c0502a4018ca0,0x7c04029428a84210,0x6ea1a82108a3b50,0xc41043b805034171,0xcc1145280b8a2068,0x22805c170f500006,0x1800000802380c0,0x180e001000208a23,0x80c0681a30360768,0x501a42aa82509c0,0xd0100d60a2064817,0x11c062037905320,0xa46680001800001c,0x2008001800001c0,0x228800010600106a,0x4940618270340460,0x2400349003252122]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x6,0x318cb32cc7318c06,0x6d6b328e804623b1,0xc07f8171459611f8,0x2a84ae054090f024,0x842108a22984328,0x84840092109222a0,0xaa8842294a610ca,0x24b04562cab1240a,0xcad2908e80000000,0x300c40100070008,0x1c034804018000,0x1806228809680460,0x240a80c4400d2908,0xc0000400c0000040,0x1100301003180800,0xc05010442008018,0x600564b01044214,0x220069489a01958,0x305140002006000,0x20088018080002,0xb028082220298100,0x300c00ac962052a0,0x110034a44d00cac0,0x1826244400f22090,0x2108a22888510815,0x9112d29ca81108a1,0x3045281554204442,0x4149141491502482,0x992a1252a1001c58,0xc080200801800000,0x80200080200e0056,0x480104800c818c08,0x180600564811803,0x1940220129110022,0x82914a4210872208,0x82108705700a5031,0x8820ba200ea03b0e,0xe00e81b005c730dc]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x802008000,0x100400100401c,0x41204c120032280,0x210070084c12003,0xa21108503e020,0x3e0561428a842100,0x6ea1a8210803dda8,0x6208a380d05c1180,0x1e0782e2881a088a,0x2805c5105c3fc000,0x38040110000,0x380451100001,0x20d2511c809c0,0xd011803480069200,0x34a423a481084211,0x4451150220844301,0x92608a5595622088,0x613049076a2210a8,0x400f222414914454,0x8894a40b91ca82a,0x2d0421204211445,0x10ca410d0a120424,0x9222a0452086260,0x8a5594cb11482199,0x20448a0448a710d2,0xa65274aca63058c,0x2000000040110,0x32280400060000a,0x208801806018002,0x104400c60200a04,0x804700c470182624,0x2120421144510ca4,0x10d0a130490aa454,0x905201503c86260,0x8a5594cb10886482,0x922829229c434829,0x949d2b298c16d000,0x80000001004400c,0x8a00c8a000158140,0x4111003c06018060,0x840a4063010050,0x240238062380c140]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x64500602,0x100401806019,0x140380a0a4044010,0x94065588c03804,0x240884281f0101f0,0x281f50a288c21184,0x2108401084610880,0x108c260800709822,0x220201a2406a821,0xd060a00721d8107c,0xc51272408c210845,0x1144540882408860,0x324c118ae2acab11,0x1030498248555110,0x854200791120a48a,0x2282922252902e47,0x2a10075501902108,0xc230845114454088,0x230902110a528885,0x4088260806b04790,0xaaa09550b08e4804,0xe089150b2811b0a6,0x442811948299052a,0x82a1000c6b800000,0x20080000003114,0x40325a01180902aa,0x18d296035c38e08,0x803802455315c278,0x899084211044288a,0x8114421088239525,0x11c4704a09822453,0x8885608098772711,0x856200793009826,0xac026a5605640000,0x180620088001,0xce0000e01a402000,0x18062288096804,0x600d20554c018d29,0x89800000000300c,0x4010007001a001da,0x9008030000300c45,0x1000700d2d008c04,0x8150188801a52127]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x1c0300,0x100470180700c,0xc003e00680a0308e,0x7034030340313046,0x11c800144201a064,0x9c1591c0b281f058,0x58c0003806000002,0x8e03000f801a02,0x80e23b0288340303,0x40313046000a2101,0xf0324e0ac8e05940,0xf82c28a215842109,0x8211042130420085,0x611002b080000b8b,0xef035094dfe06bc5,0x75c2787d10844108,0x4511502214421204,0x2294a81104404a42,0x1a89295082a0490,0x2245022e5409205e,0x40aaa12541508006,0x2bc0000003000020,0x880180840000028,0x4400c0000042110,0x3001c328844215a,0x134c5615011d210,0x8421144540865108,0x42114a5408651204,0x201b25298442a049,0x224540865408a64,0x8155495080989204,0x2108451144540882,0x120c2608a5595622,0x886109252a10540,0x8890524505245408,0x8902f2902e472a10,0x5405640001914018,0x800004010060180,0x6020004014022000,0x41a8030025019562,0x300e010902210050,0x1a0201a0503ea15e]) = true := by decide +kernel
theorem c72 : R 72 5 (p64 [0x40000,0x80201000180e0,0x108c018c070140b9,0x80328110100a540,0x358183002c870c42,0x910d04389b108422,0x88a8114481304907,0x6a510ca21a40b914,0xb9144910d2902ab,0xe82ac6982a58aac8,0xc087818226c48118,0x42108a2288a81104,0x8120c064982315c5,0x595622200c909252,0xa105401502c88905,0x2450524505244482,0x99481723950801ea,0x80cd084210842110,0x4211842260423088,0x2158407080242fac,0x71d860b18d095917,0x9e1f40000000100,0x40000800084200c0,0x71442210ad009a6,0x2b0a806b06360048,0x221885221b84f11d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (cs c48)) (appendSafe (cs c56) (appendSafe (cs c64) (cs c72)))))
end Cp10u3d4
namespace Cp10u3d3
def R := chunk book p10u3d3 p10u3d4 77 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d3 i n := chunkSafe Cp10u3d4.safe ok
theorem c0 : R 0 8 (p64 [0x1084218c193828,0xe05193b0a40c7813,0xf028e10a13b8c147,0x28e05193b0a14a4,0xf9ae5293e5198e4f,0xa3652e0a32770038,0xb939ce71fa51ebce,0xa19251e0e5738057,0x1faed006ea61d876,0x8fdd79d4c3b0e2ec,0xdf3f4cf2ed13404b,0xb3f4c9384e116311,0x8461184210842100,0x42308c2308c61304,0x60201a108c6108c6,0xa098202002110026,0x880d10b9120d143,0x6e83450a9a0d12f4,0xbf2ecbd1a4318c63,0x18b1e2386378c6a3,0x388d30b127c9b600,0x25893e4d9c24f9c2,0x5899a689a30f99aa,0x999a6897a5f9d65e,0x8acb18c672d666ac,0xc65adeb328e85ac6,0xad801616e5699262,0xf0a3e18a65bd665d,0x1ea9b267097e659a,0x2739ba2942108423,0x842130401084230,0x8421304020846108,0xcc51042318423328,0xa216a588944f89c6,0x8b9b772a6e344b92,0xfdc6895e6e8c3084,0x2108c21084c11802,0x13042b084cb00223,0x284c109821098230,0x82b194428782540,0x9a73d6e7b5c68b95,0x326cbf72a6579ba3,0xc26084210842130,0x460084c600221084,0x2508421084c11804,0x10aca2143c12a04d,0x38d173eee6ddca99,0x365fb8d12bcdd16d]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x1184611842108,0x4211042308c2308c,0x61305c02046108c6,0x108c6a085c008b31,0x802170401166011,0x6685b50d4a0bf402,0x682fcdb2fcbd2f46,0xb8c6318c66709fe1,0x8de31a8ce20b32c4,0xb14162589f658a0b,0x13ec9b2c4fb3356d,0x2fd4f33411334bf4,0x5cbf2f4bd15e0000,0x8020080200601800,0x5008801808401080,0x4c06013602010440,0xc8a00c8a00c8a01,0xc0d1200411102740,0x64500645008413a0,0x70344800fd22204e,0x80c883c07e80c4b0,0xfd200fd21fa0b10,0xfd03098908421144,0x51da297502751441,0x56668228a1367fa2,0x82ae055a2855982,0x8a209d76a07ec09d,0x441e4da1a4da3703,0x149b4349f26d0d27,0xd0d26cf327d0d717,0xe3ca82ad0842288a,0x3b452ea084156098,0x22826d055c1055c0,0xe545114451da8220,0x826d0d26ccf814e4,0xda1a8a509f26d0d2,0x7c9b27dc320631a8,0x6350d431ac6418d4,0x31a86a18cc340c63,0x216c619a82751437,0x8de2a4c1614ec365,0x14a58c7f95a67385,0x3cc6350d4350d431,0xac6418d4a18a9330,0xd481a86f191b614e,0x6a209d350de3236c,0x29d807a09d401b63,0x2365d99ce15ea529,0x4f78c5f13b42a525,0xa14f4304c7a183e4,0x6ca702c9d024c52a,0x58335d1b32c05104]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x6318c61aacf599,0x63559e731943641f,0x650b145d9629d943,0x54c129586ab28c29,0xec6dd8a76046e084,0xb13550f06585494a,0x6bb0d5b1aa5898a6,0xaac2ac9b6e2aca50,0x5c7f8d4318c6a1a8,0x63598e61a9407cc6,0x330a76520c354d43,0x50c661906315262a,0x594a40c761ab62c4,0xd52ecdb7156e15e5,0x294a514aac495229,0x55892a4e531452a9,0x50540b5548a35414,0xc72a0a848a19146a,0x8495272985a94a4f,0x9aea27e452aa1229,0x4a331d4c81ab2294,0xb5324a539cb52d64,0x5296a6dc8a591472,0x71464ec8a528c1d2,0x80318d431a86a18d,0x6320c6a18d4350c6,0x61a06319853b2886,0x1b26f18cf6528827,0x586cd8c6c9766738,0x4d8a729cd929cfb2,0x9cc529d0b29c1b06,0x4a743ca7314a735c,0xa743d17314d937cd,0x93ed3b4ecdf384cb,0x404502108409fc1a,0x7828ca7850a33361,0x5e1881a7028c15,0x850a386205195e51,0x94f0a147034cdf27,0xca537cdf294df815,0x269a02699e2699a6,0x3522108dca08c240,0x8421088011846116,0x6211662108859884,0x599a82308c230ac2,0x608b3108442cdc21,0x802008b382da7e9,0xd27ebb27ebea7e81,0xe6d97ee2f476c421,0x1b94118481084211,0x2308c59d045988,0x4598885988b31184,0x61584c1166210885,0x9b842008022ce0b6,0x9fa749faec9faec9,0xfa059b65fb8bd1c2]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x84210,0x8c23084f934a2289,0xf2695823884f95a1,0x89184415a179105a,0xa5e45408827cab51,0x3e4713e659184c11,0x43f5450aa042ed5,0x8222a4413e15909b,0x61aa5aab25a9b6a8,0x58d521364f9ae5a9,0x3e4da1a426d44f93,0xe86934832d44f96a,0x5293e6b96aac96a6,0x9ab04f996a27e013,0x9ab909f210846118,0x427c9a51144f934a,0x2109f0cc31211056,0x85a4416a427d5022,0x9f2ad45b91c4611,0x844110a285502214,0x42209f0a484db0d5,0x2d5592d4b3542c53,0x909b27cd723985a9,0x3e4da1a426d44f91,0xa27cb52949f35cb,0x52d544faa05b4040,0x300c02008001,0x4422006021017800,0x8405a06000481104,0x400c832c06018080,0x2000200880180840,0x520430d501fa036c,0x962689f35c04d809,0xb22104440ab01906,0x5a8b527c87e80db5,0x618658184d821098,0x21304c130461084c,0x1180213042609823,0x8c2109823284233,0x2826084718982330,0xcd0388e119941318,0x6a8ac2e162628996,0x29c46619e47304c2,0xe4ff119456898260,0xacc3acf51010a812,0x7000040006018080,0x2000500880180800,0x1003010040004011,0x300c8a01800120,0x4411003210b020d4,0x2186c80fd018962,0x15a07009b2210444,0x9d019085a805690,0xfd07158030885084,0x2114450fdc14b881,0xca84056840528a1f,0xa8822084511471fb,0x44107e9c27e99e4,0xf9c270a0ab354bb4,0x4cdf2ecfd294e138,0x5c32a84210833d04,0xde8afd409d451013,0xa108720af440bd45,0x10872205dc09d451,0xc4d9f65495e5dc0c,0xb2acaf3849b27ce1,0x384af37caf39467c,0x421304c1304c1304,0x61084c1180213182,0x33282308b1109823,0x328a130466504665,0x5611b62658a7119,0x940384c119941318,0x538ac236c4cb14e2,0x330250388568986d,0x8362328bb1304c15,0x9877b32202150276]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x18c6318dcb,0x61c6318d46590e35,0x4c1a98b32cd04d9c,0x3c3178ea53064996,0x55ada5597e1783e6,0xa9d28797e709ba2b,0xc210842308461084,0x4008423084610840,0x1084630840018423,0x1a82101003084588,0xc6216a4da16d435,0x280b505fb28936cb,0xf2e4dd1952109821,0x84c11ca22b0472b,0x47130421088220a,0x122a0442b047108c,0x61104f956442a459,0xaa04460cd561c441,0xb93d64a810b9562,0xc50e0b93fc9a560a,0xd3fc9a47958284a3,0xc1d650993c3c49a5,0x63065ab10274a284,0x210846108c230844,0x8c2118c1a88c22,0xcc4011842308c230,0x84010840402c2e0a,0xc0b70050e90b6a1d,0xd417e80ad85f9b65,0xf9366e8cf88c2108,0x421184610880118c,0x1a88421080210846,0x1184200842002c2e,0xac0b70050e90b6a,0x1dd435280a585f9b,0x65f9366e8be08424,0xac240ac21084400,0xad61166217044116,0x622cc56170459920,0x22cc4598ac2e08b3,0x24045988401298c8,0x40e7e9d27eb527e9,0x7e7e8366d97ee2f4,0x746d645b96e5a08e,0x1f76e1f76858f12c,0xedc2ce059f385cf0,0xa329ca731e07434e,0x92fcbf4341943cbf,0x32cbd14a21084108,0x8020080210840cc4,0x22005a900441004,0x7088c11180220044,0x28a122a002208ac0,0x8e1118426004400,0x87ea8a122a002176,0x4560042e4044004c,0x66444130042ec803,0xf40421fa00188a21,0x76ccc88471088294]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x318d431,0xa86a18cc320c6a18,0xd4350c6b1a06378c,0xc61ca827514378c5,0x4b0a7678d530514a,0x16e7598ad316f615,0x40000e000c030000,0x70104011c0601c00,0x38060000e0224023,0x80c019de01808411,0x447018e3c41a0180,0xe37808319f234d56,0x3d4b9010b9030905,0x13e47409d031078c,0x8af914642ee739c4,0xdeb5e750d3d60cd7,0x383f769da0f5d434,0xdd8769daf3a982bf,0xe34ce126c9f37dc,0x549a68095e6cb8a9,0x2a4d334c5dc42119,0x941184c108421004,0x2308c260845c884c,0x1104261a82308c23,0x98c038081584260,0x9800084401182750,0x6e3a5c6eb9312ec2,0x5717e5db4637a210,0x8cca08c260842108,0x21184665045c884,0xcb1aa2215a211846,0x1318070102b084c1,0x3000108802304ea0,0xdc74b8dd71f25d84,0x6e2fcbb68c6cc000,0x40100000004030,0x8062142022040300,0x3840308a10080,0x5c88401080611420,0x100b9008b3100802,0xe48da910722ca40c,0xc81db325e8d98000,0x26c1c20084d,0x838006800700c02c,0xc85091002e406016,0x25a96a4400b10189,0xb0d405896a8996a4,0x400b126ce12d49b2,0xc4fb0162426cb527,0xc9b384ad6d4f953c,0xad0c4ad0e52f2f49,0x2484f908421084f9,0x34a2289f26958238,0x84f8761c9084613e,0x4415a5f9105a909f,0x5408827cab513e5b,0x90844110a2855022,0x1582388821365a96,0xaa8109b561c5a93e,0x4da1a426d44f93e8,0x69348f289f2d4a52,0x7cd72d5592d4e356,0x9f32d44fc0372ee]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x2,0x10827514421c8822,0x4ea2882ad1a3850,0x51a09d813a63ad68,0xa20ab451c54b9358,0x18b089514a1fa24a,0xd34409d450d3d60,0xcb47a04eb8a71b35,0x29451aaca5495254,0xa0a448a3541451aa,0xca5142a5221228d5,0x514aab48b19725c,0x51472870c5520a32,0x74a134d52548a352,0x2451aa050943228c,0xa1d14264ab1228e4,0x51c8a3813b228dc5,0x3924a10833514421,0xc8822066a3c81251,0x4420b941a6881fe8,0xf20cd451c8d9727f,0xc0f1419a5ba2066a,0xa938ce32b50d422,0xf0335c7b8c8318c2,0x9d8c6599629d9473,0x1853b18ce32c53b2,0x851b186ab2d642dc,0x4e996e32e1438cf7,0x638cd650b7668cbf,0x2b6cf1c7c1770000,0x8020080200601800,0x2008801808401081,0x1c060380a2940440,0xc8a00c8a00c8a01,0xc041204c11102740,0x64500645008413a0,0x70344813044409d0,0x1908a81c0328af23,0x145d8085d80ca2ed,0x5025842108451142,0x6f50d409d4510559,0x9a22a28e10d0529e,0xe881568a15660a28,0x8275da86204ea115,0x707e4d952529ce4f,0x9de529ae4d93e6ba,0xc5294d7295031e0,0x41568421144509bd,0x4350420ab11c4543,0x841414a82ae072a2,0x88a228e443104383,0xd26ca9294e727cd9,0x4528529ae4d93e82,0x94a519003800000c,0x3000070104011c0,0x601ce10c00738410,0x1808448047018e31,0x4060180003808228,0x8e0301a068c5481d,0xa0f4083153234d46,0xd96a4d8084db0d70,0x32452809b23a0558,0x188316457c8af258]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x18c614ec632ccb,0x14eca398c29d8c67,0x19629d9428d8c652,0x96b58a729dcc364b,0x33658e277c5bb386,0x2b3c69f1c66d8a71,0x7210846118461184,0x210802118c23085c,0x1104611846130459,0x8102308c2309822c,0xc08013641294830d,0x29a04940b2c06cd,0xb64cbb2f4668c631,0x8c66190631526e1f,0x66c1bc6330b3415b,0x8314651956619562,0x88aed59aa0ca1ec9,0x9ae5e893a09d413a,0x827514421c882208,0x41568275c65b9358,0x18e8276063a284ea,0xc282ad14779c9ac0,0xc784728a78fd14d0,0x69a204ea0d3d409d,0xd40a31346f49d274,0xcd2accb2acc7274c,0x7274ab2accb4d4c7,0x1549d585833fc513,0x351f334c74749d47,0xd0d31d1d384c7404,0x4b15ea52942a7c53,0xf89da50c1587d431,0x6863d3d429cd9276,0x88789e549ce549ce,0x7887aa0ab4510842,0x1c8822055a3c82ac,0x5314508da0cd4509,0xb46d05594a8fa0ab,0x421c7ec1102ad08b,0x9562794a8815682a,0x4c932605593687c0,0xab294e71c7818f08,0x409fc147828ca785,0xa3840c71344b861,0xbd8193031ca331d0,0x128d018531028ca3,0x28c9d850a3819273,0x93e529cf0a14b032,0x4e7324f1324c91cc]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x108413a84234e83,0xa04ea28827508439,0x51a204ea2884528,0xe32d1081b302749d,0x738b78409d29cb73,0xaf5842d1e28cc729,0xd5b714e32a0000c8,0xa00c040000200803,0xc0301000200a01,0x100020d401805980,0xcab1180700848110,0x80289b0109b028ad,0x540c38473019e112,0x95a0695ec9a1151d,0x142104ea28843910,0x4409d45104ea29e4,0x1568d152828d04ec,0x9d2ad055a28e2a5,0xc9ac0c5413b02749,0xd3f45941a6880ca8,0xa1a7ac1968f14663,0xb8a71cc000064500,0x6020000100401806,0x19140380a2dc044,0x1002cc065588c03,0x80424088428ad010,0xad028ad540c380ab,0x18e1128420495ec,0x9a1151b842104ea2,0x88439104409d4510,0x55a3486a0a3413b0,0x274c75ad055a28e2,0xa5c9ac0c5844a7e8,0xae834d101851434f,0x5832d1e28cc7714e,0x33e6318c6330c831,0x8de31a8cb21c5895,0x2627d01370c5360c,0x549c65995661956d,0x59b20f9aa2fa1ec9,0x8866e8a530a76318,0xc6599629d9473185,0x394e2fb18ca538cb,0x14e53946c3558cb5,0xac53b28e61626ab1,0xc4ef8a535d963578,0x629a66db8ab28c5d,0x19f421084511426f,0x50d41082ad082acc,0xd720a544114a2288,0xa3910c410e16d142,0x950145204e93a529,0xae4d93e8294a5168]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x842102b49f2,0x8c9f28cc7850a384,0x21881465294663c2,0x851c0e5c15a7196f,0x2749d28cc732e07,0x19ee5694672c0a92,0x8e05194e719ce519,0xc6519ca728e8a108,0x42288a137a86a04e,0xa2882acd741568a3,0x9052a2055a288a22,0x8e443102751470e6,0x4d952529ce4f9b25,0x29ae4d93e6ba0c52,0x94d7294e51b32608,0xc210842208851150,0x22b04713181d486d,0x909f2309827dbd22,0x304e9426d930a294,0x9821088221525115,0x823b0399424f914e,0x22158238a13264e2,0x210ac409d26b0389,0x4250ab0509a6ac2b,0x4a682ad0842104d,0xea1a813a8a20ab1b,0xc6d421142adc35a0,0xa5415702ace5421c,0x886204ea28e26ca5,0x27e04e93a529ae4d,0x93e6ba3c529ae529,0xca37042120461104,0x4108a22a0442a044,0x12101a4882609238,0xc8a811102755028c,0xf722088813a4830a,0x72608c57156542c5,0x3911057488613044,0x48d353950813a442,0x2922bc8a2bc88540,0x88915f228e45291c,0xa8409d54204e94f1,0x2042408c22088211,0x44511502209080d2,0x4613049120a28c88,0x54088815644409d2,0x21853930462b8ab2,0xac481304448e3538,0x8842a10274884524,0x5791445408894a45,0x291ca82a044c4211,0x441084c118a22b0,0x472b042608821098,0x230a122b0472b042,0x13e4413882a48c41,0x4e50ab32d2b10334,0x883d4ad228ad2395,0x62215c95958b14e4,0x758e12218509a650,0x9925091585630659,0x271084c118421104,0x4288a81158238982,0x3084260882848a22,0xb047109f2308827c,0xa922186ca8db9166,0xab1305095a453888,0x5608e284e3938884,0x2b102749a478a128,0x4a134c9a5615822b]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x4,0x810842308c211445,0x40885408824203c9,0x9082a2461088448,0x8a84150222065918,0x46108a52a0442a04,0x4130426d86ac8d35,0x1b6a858d52220559,0x6a4f9150b289fb21,0xa44289f914b22be4,0x57aa102ad50806e5,0x1084204fe0a3c14,0x7028c9d852063c31,0x32610a13b881465,0x1947028c9d850c93,0x9c9f29605198f02a,0x4c9324a331cc93cc,0x5dc8424084611842,0x288a8110a8110481,0x902308491150221,0x502208c814e46108,0x84294a8415022208,0x59304648d355950b,0x1b2443287a95a454,0x2ca2b488914a4748,0xaf9146a840ab5420,0x4e91f80000000030,0xc40110006800768,0x7701a47180807000,0x301845100c96804,0x600d228d4c018d29,0x60c3c0eb876c9f0a,0xf00b9a6a9b8dd19f,0x380000000300c40,0x1000738770001201,0xc03114404b,0x402301228d4c018d,0x2960c3c37b876c9f,0xa702e9a6a9b8dd1,0x7c240902408c2208,0x8211445408851088,0x813a44409d260905,0x146a2955028cc722,0x204ea8a322206b91,0xca121031c982315,0x6514aa814663910c,0x54488b1304448d35,0x3950813a4848af22,0x8af22150248af914,0x6a84950542037956,0xc21027604e95a4f9,0x464f94663c09d28e,0x10276063e09f28ca,0x528cc78553035cf3,0xc0ea5699a71a3e5b,0xa6a519ca63a3b039,0x4e33dcad2dcf781c,0x2519cb038cf738ce,0x728ce538ca331ca3,0x394e51b497484220,0x8821098231445608,0xe560844110421304,0xb2a4ac11cac13042,0x7c84fa0cd2609f6f,0x490419a50ab323f5,0x58819a4c1ea56914,0x56b8f723956220a1,0xe10ad560a33948e8,0x1c24430a134ca134,0xd450ab0ac606b28a]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x84231a823,0x8c2108c21004230,0x8c230846108c2208,0x4635046118c22c44,0x6240081184613040,0x384c110ad010b11,0x20c342a284550aea,0x812e60f2ed531db,0x2109023088220845,0x1150221502209023,0x2c4841652209824b,0x8454088813aa8688,0x8813a4430a72608c,0x57156542c5391102,0x755071304448d353,0x95028c6722114915,0xe4515e4428af2224,0x57c8a3914a472a10,0x2ad50813a5462108,0xc6a08c2308423084,0x108c231a823187d,0x10982215a2118c22,0xdc46240081184613,0x400384c110ad010,0xb9120c3455284550,0x93a07f4560f2ed53,0x1d12109023088220,0x8451150221502209,0x80f644130491a64,0x54088813aa81467b,0x911027490614e4c1,0x18ae2aca858a7222,0x939304448d35395,0x28c6322114915e4,0x515e4428af222457,0xc8a3914a472a102a,0xd50813a51e040100,0x4000000080200080,0x1900701048130480,0x1000191403804260,0x900180e028a3200c,0x6515a02014a81870,0x1a60b2c04d0cc132,0xbd53417a37084210,0x4dea1a82108a3b50,0xc4103eb87726ca54,0x49f4528529be4d9,0x3e8294a5394c31ed,0x4f3944b0c4113dd5,0x3334bd16d0000601,0x800000802380c018,0xe001000208a2380,0xc0681a3152076877,0x1a471a8b32d49b0,0x109b61be0648a501,0x1c0620c5916f22df,0x61e1ad2b42fc0f2,0x69aa63de0000c000,0xe01004000c0000,0xe01144000083000,0x83524a030c5a9360,0x2301201364801929,0x60c3c2bb86f4ad0b,0x70a89a6a9b8dd195]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x2000000000,0x1004400c0020c002,0xd40380423006300,0xa21100301c0514a,0x422204e80ca2b404,0x400ca27c0c831f05,0x96034c08341da92b,0xdb7417a38e481090,0x2308421144540885,0x4088242041918422,0x204c124482a051aa,0x4440ab2408c2608,0xc57156542c539110,0x274849295082a044,0x48af228af2215022,0x245bc8a3914a472a,0x1027550813a48842,0x1204611042114454,0x88540882408c210,0x8491150221502209,0x2309823146da8b3,0x542c6c9110274842,0xe51252a105408891,0x5a4515ae54088916,0xf228e45791ca8409,0xd54204e913000070,0xc000004011c0600,0xad00340514a023b0,0x6f8180d00c0d00c4,0xb10ad030c0028847,0x184702cac02d863,0xf074e0f92bc49c35,0x257a0ee2f46f4421,0x1842108c21088210,0x8c2118c211042118,0xc2118d410882308c,0x220842310460090c,0x7b15d62bac6a58b2,0x9b6dbb8dd1721184,0x210842308c211042,0x10842110c2308461,0x8821184410ac260,0x1c23004863d0b2b1,0xdb6352c4c4db6ddc,0x6e8ac88423084211,0x8461088210842118,0x461084630844108c,0x2208561300e11802,0x4186853d8edb0bf6,0x4ba6ddc6e374564c,0x6318c6b1b06318c6,0xb18c6b3306c19da2,0xacc32ae2d3cdab35,0x6053ce053acbd0fa]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x842108,0x4210982300426084,0xc108c21304650842,0x1084c1180410ac26,0x8ca22b825605671,0x86e525c98b85b26d,0xdd717a579a230c07,0x1c0700c00000401,0xd01c0d01c4c10,0xad2600c721603034,0xd00c4610ad03180,0x28847008e011cac,0x2eb83a707495e29e,0xe92bd19717a370e,0x769da761d876b5a7,0x60ad72166c936e29,0x49fc1964de0cbd60,0xcb294df5d4e949cf,0x7144df3a4f7464cb,0x2f453d8c632ccb31,0xcc614e85f1966619,0x66598e26f8cc68cb,0x30ccb804eb814d71,0x3ccb5fcd72f44604,0x21304210b8260844,0x10842108b3130421,0x3182110022cc4410,0xac2601c0702585d4,0xdb53cdb954db774d,0xba2cdba35c6e8bb8,0x700c4010,0x700c45100,0xe0034030112511c0,0x38069136023812b,0x10496175c24f873,0x4ad7770429a6f6b9,0x6718b000000000e0,0x1880200000000e01,0x88a201c006806022,0x4a2381226c0401a5,0x60689003892c2eb8,0x49f0e695aeee1493,0x4df771ba316c6319,0xcb59986319c65985,0x9b2ccc1378e38a53,0x7d753ce2d3ce7343,0xe013ce0132cbd109]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x15ac4588421084,0x220ac210842b0982,0x1104213042008561,0x1002b0980701c017,0x175e31fc30cb35b7,0x861f0d171ba2c626,0x304c10b821584410,0x98260b8260ac2613,0x26098260b8260ac,0x2613026084210044,0x165d6cc7d8c3b,0x187c81ec90b8bd18,0x161b2ce1f6cb1e2c,0xc318ce32ccc32ccb,0x31ccc69da3c57530,0xcc33c4c33ee073c5,0x2132cbd118000080,0x701040100003,0x800038082280c2cc,0x1a4494470244d808,0xe048a55608e813a0,0x711d2c2eb849f03a,0x95aeee08934ded71,0xba33e210842108c2,0x3084470842108461,0x30422384e10ac211,0x226c4400ac2602,0xce04b0bae165c37a,0x56bbb8524d37ddc6,0xe8b90842108c2108,0x4c11802131821084,0x2608ca1084210982,0x30082b19445704ac,0x11ce30dd45ba5d70,0xe64d97ee21caf54c,0x5b442108421084c1,0x1802130426085610,0x996508421084c118,0x410ac2608ca2098,0x232b82560467186e,0x3a5c84b87126cbf7,0x17a579a232a48118,0x4211042114454088,0x5408824204490db2,0x40902608c91b6482,0xa05190a44409d210,0x8452950221502220,0x439084da24a5420a,0x8111227c8a27dca8,0x1112296451aa122b,0xd50813aa84037249]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x318c631ac6c18,0xc6c98c549ac789b1,0xe42cc6b30b7360ce,0xd15661956939e6d5,0x9aa5f9e6f29f25e8,0x9888426098260982,0x108401098c117221,0x5844130561305613,0xe0385615856130,0xe038422014c2cdc,0x90b919720ee23cbb,0x64dc5f9765e8d231,0x8c659966399c3859,0x631598614f6b598e,0x77198d146539e265,0xa4265a3246bca6bb,0x266597e6b97a26c2,0x609826098c1584c1,0x584c2404c1098c10,0x98c29c561084c209,0x821084010ac21584,0x1098220002b31f6,0x30ec61d8c36d56db,0x1a282f467d8c3558,0xc29eccb320cb32cc,0x732c45b2c78b1ccb,0x1b2c2b4b9758c382,0xcf330cf330db55b4,0xf3344cd2f4502d6e,0x70d5e58a7e5b0ee1,0x666cf08bb72da2cc,0xb13ecb127c9be18b,0x6c68b92c4fb9d4c3,0x30d175b4fb30cfb7,0xaccb3745a0421584,0x210ac21088210982,0x132c210042131821,0x32c538840116622c,0xc440084c201c0171,0x8fe187c30cdb5b78,0x61f0d171ba3022b0,0x85c10adc22c4c170,0x4410856108561304,0x22084cb084011622,0xb08801584c0380e0,0xb8baf0c3e18659a,0xdbc30f8f5b8dd181]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x18000100440000,0x180001084400003,0x2884800c0018ca21,0x100316a4d8088611,0x44fc0c382cb05460,0xa895b4495e68b8dd,0x1901084610842308,0xc21104230846108c,0x624c4611662218b9,0x118c211302118441,0xac2601c23004830,0xd093b1db617ec49c,0xdb345c6e8ca88421,0x842100421304210,0x8c0208565115c12b,0x47116e24dc3b936,0x1ab8912dc010ff02,0x1004400,0xc042091000000280,0x4440000008422006,0x38a2110856804d,0x3158542061c14982,0x6301749f2fcaf345,0xc6e8ca8000000c00,0x80220060200070,0x145b808801914001,0x1084400c0070c,0xa2110856804d3158,0x542061c089824f00,0x5c9f2fcaf54dc6e8,0xd200000000001004,0x400c040008001c05,0x842200600,0x38a2110032b40220,0x622150818702160,0x84c01527cbf2bcd1,0x72ce30c0001c0300,0x100470180700c,0xc015a00680ab008e,0x7034030340312c42,0xb48e4000a2109b03,0x8e0595805b061e0,0xe9c1f2578b382fca,0xf23dc5e8e1000070,0xc000004011c0600,0xad00340516e023b0,0x6f834030340312c4,0x2b40051085681847,0x2cac02d830f0749,0x5e2be0bf2bc8d18b]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x80180,0x2008800100,0x301006180e018962,0x30884000a2120030,0x1c055884700ca2b4,0x42b40a032061c16,0x582cb0595652fcaf,0x34505e8d98100300,0x4011003010,0x41a8040106a01c0,0x312c46000a211102,0x64060380a2dc8444,0x9d0194568085680,0xca27c0c818701ee0,0x4a9f25f95e688e61,0x8c6318d6340c6359,0x9025cc624cd63c59,0x32cd6364c5b99d6,0x2760b29d4f29e1b5,0x3d4f3ce1f3e4bd13,0xb020080200000004,0x100040100701048,0x1304800c8a000840,0x1c021304800c0028,0x8442145680856815,0x8540c38107059602,0x68765f95e68a0bd1,0xb84210826f50d410,0x8413aed4310451c4,0xd94a4fc09d274a53,0x7c9b27cdf414a6f9,0x4a729864ac367289,0x61c97e7b9a26697a,0x2ee6318c631626c1,0x8c6f1893316659e0,0xc58952627cd53162,0x629b065989bd19b3,0xab5ad59b25f9b293,0xa2f479966e8af000,0x7008022000,0x7008a220000,0x200041a4a23905a9,0x360230069009b240,0x694b061e15dc37a,0x5697f8544d3345c6,0xe8c82108469d8741,0x8439de84208a39c,0x7d96e56c0cb41926,0x5eb04e94f832ca33,0x1cc331d271e45f37,0xce939cd132cdd163]) = true := by decide +kernel
theorem c144 : R 144 6 (p64 [0x80000600080,0x2200645008001000,0x200a01100300c030,0x1c021184400c6038,0xa2dc8a26c04402c,0xa82a1030e074c15d,0x80ce5697e579a284,0x5470800038000000,0x40110033a8070005,0x6800602804400c0d,0x6018842200630,0xa21100329c0540,0x16c187852709895e,0x32e1d92bcd1717a3,0x52000100000c0010,0x4400c8a01082640,0x70145b8088813a0,0x300c0301c0211803,0x180e028b7228ad01,0x100b2a0a840c381d,0x3049e031a2a5f95e,0x68a1151d10000e00,0x1004400cea00,0xad000daf0145b808,0x8c13a03034001806,0x2100c3000a211003,0x29c054016c187859,0xf07c95e30e1d92bc,0xd1717a36642108c2,0x11445408a2e48685,0x90812e42609238c,0x8a8146a81466590c,0x4c12471a886648b7,0x228b7229c4348969,0x3a5628cc328d2728,0xe2549dd934cd1822,0xb049c7bc84210845,0x115822a04362842d,0xc84613e6a9247191,0x5829550294cb2188,0x492945b914e21a58,0x210cc9124e258a58,0x2ca53e4d36aca576,0x4d334706ee0f91d6]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))))) (appendSafe (appendSafe (appendSafe (cs c72) (cs c80)) (appendSafe (cs c88) (appendSafe (cs c96) (cs c104)))) (appendSafe (appendSafe (cs c112) (cs c120)) (appendSafe (cs c128) (appendSafe (cs c136) (cs c144))))))
end Cp10u3d3
namespace Cp10u3d2
def R := chunk book p10u3d2 p10u3d3 150 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d2 i n := chunkSafe Cp10u3d3.safe ok
theorem c0 : R 0 8 (p64 [0x2a6a9,0xb46a9b6ee6b7ee6b,0x6aa982608aa75daa,0x6dfaa607aa75dd02,0xdfb46e9b46dfb6fa,0xbcf40bfa068a018,0xc6a1a86a1a863598,0x861a943016662726,0x81a86f1a8c4e4d44,0x25e84bcde37989cb,0x139425e84bd8c831,0xf05fec97ac697c5e,0x97c9297ac6f2c4aa,0x7aa2e7a9e3d54a52,0x9ea2ae9ca5e9ca76,0x4d13901e8acd153,0xf79394e52f4bc035,0x9d9567d596d5576b,0xd636be2f58d63796,0x2553d518354f1813,0x2766318c6378d450,0xf88e193b02c0931a,0x89db0053262be98c,0x6378d46191a62869,0x8a5ac0054359d315,0xdd2d67d3167d4357,0xd6357e7f58e4957d,0xe557d6353d517154,0xf2086272c6318ce5,0xac9cb29ab31394e4,0x76300565a9e4d6c,0xc659964e594742d6,0x59ec00b13b5054d5,0x6d57e26aacf15757,0x5635768957649796,0x255cd51575637456,0xf1f4318de318c6f1,0xa9cb22c6f18c6378,0xd461b063528c59cc,0x84f5ccb614b62736,0x59d097b9394f5edc,0x323c4f5634f62f4f,0x6cf5ff2b4f56353d,0x516f54f1cc63189c,0xb18ce5ac9cb28eb3,0x1396319665939651,0x356316765a9e742d,0x6b272c4ed3553535,0x60f8e4bf0aeabab1,0xabb17abb66bcb12b,0x3ea8abab1ba2b78e,0x8b18c631616287cb,0x272ca34bc6006c63,0x2ccb002ca282c632,0xccb272ca394d50d8,0xd4ed41535a563543,0x50577535736467d9,0xfe89b3ecd645e564,0x551645e575d6f1ef]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x97aae,0xafaaec6aaec6aaea,0xca5e22886c2b42c2,0xb42c2ab2c2b52c1b,0x42d4ab2d4b1ac6ab,0x2c6b26ecbb2e9d33,0x89af743b370d84f2,0x6aa2fea9e37098a6,0x2a6a629fb0298ace,0x9fafa98ae6e0a62a,0x4afa98ae6a4ad298,0xaba2087e98a7e1ea,0x62b3a7e1da629ece,0x698a92bea629ea92,0xa7a62aea9a1ca62c,0xa9a1ba62bfce6f5,0xa92bea9abfa92bea,0x9ae3a7ebeafa1aa7,0xec8ad705b82ebb83,0xca92beb0705a7ec,0x8afaf3b82beb230d,0xa7ec8a92beafb0da,0x7eb9afafea92beb8,0x2c4afaf3b82ebb83,0x1ca92b8afafea92b,0xeafa19a352ceb3b0,0x2b3ad705acee6b52,0xb3b0705acee6b8eb,0x386217aceb585ab3,0xaa720acec1c16b3a,0xa615acec0852b3b4,0x720c32c1c16c0b46,0xc4b02d4c172684eb,0x5b6ec4bceb5c16c1,0xc16d4b7f05dbaebc,0x32cebeac484a5146,0x31a86a1a86a18cc6,0x4186a50c0f9acab9,0x906a1bc6a3139630,0x284bcd4378de6272,0xc605097ada11adac,0x42dac7d9814bdff4,0xbd7b4be3b4bd5106,0xc138155153d4f1f9,0xa5294f51394e5594,0xe53b0768abb7f44b,0xe8a9fbc9cb029784,0x2d0b02acb42cfaae,0xf9b5effb5ebdaa33,0x583208bf6a8a9ea7,0x8c0993b318c631bc,0x6a33898f0c9d83e0,0xe98d44ed43327683,0x276631bc6a338832,0x86a1a14350da150d,0x6b425ea1b4296a86,0xd0abeffabf4aaa31,0xdabe0babea8c82a8,0xa9ea790418c6f18c,0x6378d465b16378c6,0x31bc6a70c831a946,0x596b41961516c851,0x589cd93959d53425,0xea2b52a5f1a94f5f,0xf4f57b4f6875fc15,0x4f5518655153d4f1,0xdb4f53d5fd3d57da,0x34f5536457362573,0x5ddb54f55306c194,0xf55f05d3d54e674f,0x5894f5775453d54d,0x7f0553d68e6767d8,0x95fd777d57f68d91,0x86d91a05896fd918,0x6d7d6461b5f61b64,0x6175f61b6255126c]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x9ea7abfa7aa,0xfb469eaa6c8ae6c4,0xae6bbb6a9eaa6338,0xca9eabe31a7aa98c,0x29eb2e9eaeea7a7a,0xa9afe2fa7ad18bab,0xfb2eb4aeefaafed1,0xb222db22dbb12eaa,0xfb00b12f3b22bebc,0xec8b7ec4bcec4c3e,0x4d80001c0701c070,0x70184011c0601,0xce00aa001b5e01a4,0xad8088019d40680e,0x1b5e019d42614a0,0x91184bc067501a06,0x806d780b6b92f261,0x4a091184bc0c70b2,0x3016d8ad444018f,0x9396d1141623a507,0x2ff891f0bde199c3,0x1620862e5a9e5c8e,0x739da7695d727387,0x615d7272968a6ed7,0x97313dd456db1761,0x2f7515d54f5ad79c,0x97e141c25ee15d2d,0x125cd0bd6a0e15d4,0xb59f56d5d68443d2,0xaf85755b5655d6d5,0x7191d715ed8b6e43,0xf0bdc953c99c0968,0x1a03809683,0x840112d0700968aa,0x29800e4b40652c4d,0x1947025a4400c96,0xa76000340700c031,0x133220060180a1a8,0xea3910050c064b44,0x70286e685477ad47,0x52488c25e050d2d6,0x7d474b5436840a19,0x12d51d314b59f4fe,0x474fde36659b4fc3,0xd4fc519cd4f33e37,0x8c6318c6f1a9cb61,0xc6f784f3184d372c,0x84f5d4318de35196,0x418c23993b5b56d4,0x25acff157e2aeea5,0x30adaba9ebfe9eaa,0x29ec761d85ab3aa3,0x9aa2b9ade3de000,0x3400001a0381a058,0x8026816068000034,0x700c03266022006,0x39c0325a9d80c49,0x2924400da5840602,0x8ac3c888028a036b,0xc0515cd493124d53,0x756488c25e0b396b,0x4cf4a2b520e13499,0xe34c8a6323a62bda,0x62f7a9a1ca6225dc,0xaa796d18c6f18c63,0x78d465b16378c631,0xbc6a70c83193b332,0xc84f5d4378c9dadb,0x64296c4e78c1ba94,0xc719d4f5ff4f57b4,0xf5510dc2959d5184,0xd5167d6f1c7318c6,0x32be6378d45b7498,0xe8c2498c6308e6a2,0xda6418c6378d462d,0xa832dab6a1594b58,0xd5b58d5b5834b58d,0x6358f695735f5ff5,0x466f5463b5f4355f,0x55175d516456f208]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0xc6350d435,0xd431986418d4a1b,0xc6b2ae681a86f1a8,0xc4e58c0a12f350de,0x37989cb181425e82,0x356d1f4ca09941b2,0x5eaaa5e3ca5e37a5,0xe4586209c0b128ce,0xa78f7d294a277e4e,0x7c97d3c42d1576fe,0x8acd153f79396052,0xf225a11ed3b5e53b,0x5e5856bd556bc772,0x1e3d0bc117ee2519,0x54f177378c6318c6,0xf1a8c320c6f78853,0x1a94e1b064ecc637,0x8d46590650d3b326,0x2bc9b8ab993bc2b2,0x64ed655b53d5553d,0x93d3d8f56b0b5672,0xe13894615bc75a1,0x84131c26b84d609,0xaa5f0a41598620ad,0xc2144bf104d5354d,0x609aa5f0a2b6bca6,0x29bc13556609dab6,0xada6aacab6c2b26a,0xab272f8dbaa85607,0xb9312aeea7aee409,0x198c6f18c6378d4,0x61906378c631bc6a,0x70d831a946590658,0x545584c9f9989cd9,0x6b425e658565e27a,0xaaa7b2fa7b36b021,0x4ace3fc27128bab7,0x8dc7bcb0f93bf31b,0xe57fc3e8f7e4efcd,0xf979f2c3e685a95,0xc5615c53b64d937d,0x5551ce5f1ae3d82c,0x279362579d4f1634,0xbdaf4bd534bd2f57,0xd3d5753d5652f565,0xaf4bd534bdaf1e47,0x74bf454f64f4bded,0x5cebb4bdaf64e5f4,0xbdaf4f52f576e156,0x52f565af4be016bc,0x7599c7357dc957d5,0x96bd2f6ddc9d2d59,0x6bd737ed596bd931,0xc4a292f4bd2f6d52,0xf54d7f57d5d57d59,0x4bd596d52f54d2f1,0xbd2f54d3d4bd9f4b,0xc6d4bd599652f54d,0x3d9b52f68d5daedc,0x7965596fd2f6d65b,0x1ad7f8e57f565b54,0xbdb78e59f5a68f4f,0x617565b557469262]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x213d42108,0xa22896ea1a82109e,0x96e5aa1c58a13742,0x7b05dd1445114722,0x18821c53a5a9da6e,0xbca62b5a2944dd69,0x4b531426e9baeeaa,0xaeef192af7aee388,0x7a0bb2ef2abea790,0xe01c000006018000,0x38082008e0300e71,0x660039c5880c0422,0x402380c72ae0300c,0x1c04114470180,0xd03464ec0ed14e04,0x193b92caa5b5474b,0x4044b58b481924dc,0x9691d04f40c42af,0x25064a0e155c1438,0x7bd3f0ef057b96f2,0x95e2108421096ea1,0xa825e8a213d4215f,0x451c84dd0843910c,0x412f451c96a6e98a,0x2944dd694b609ea1,0x57827a9bb2abbaaa,0xbb93eccb36bb95aa,0x7aa2cbac6afa9e3d,0x4631a86350d43198,0x6418d431a86a18d6,0x340c6f198c5dd097,0xa286f193b6272cf2,0xcea9a2945257d327,0xe6526c97aaa97bc6,0x97bde9c8d21c82ae,0xfe56bfa9e3c00001,0xc0018060000e0208,0x2380c03800700c0,0x1c044804701803,0x3bc0301082288e03,0x1cc18340301c6f01,0x65864b2aacc3a96,0x229606120a4c48e,0x825e062183928324,0xd70aae1e3c126a68,0x6f82adcb7949edce,0x7392dd6bcea2cbac,0x2bee7152ed3b453b,0xa8b2bb0ed3b5e753,0xa0e1cb2ae696a62,0xb8b93b595935056b,0x72769dacab2afaaa,0x9372792336afa1aa,0xfa12baef2b22b790,0x1c177827308412f8,0x25e9fa629aa629aa,0xb304bd355de09ec1,0x77294a3840b05dd9,0x578e097aeed7e0a1,0x82d6bac2705dd355,0xdd7927e097aeed7c,0x12f825f8826a9ba6,0xaacc12f4d577837a,0xbb93b826d3f57d75,0x72549b85355dd596,0xbe0afaee40aeacba,0x7ea4b2f05cd355de,0xc8aeacbaeae8a6a,0xbbaeacba6abbab2d,0x7a6abbaee4c9f442,0x1065609cc12f825e,0xa6a7e9aa7e9aab30,0x4bd3565609ec0978,0x2730256097e20b2c,0x135666097a6aefc1,0x3d825ecabdf04bd3,0x97cf049c1814d613,0x505854d55955df38,0x25ecab6b82454d5f,0xd658e54171d35655,0x596d60afa5efaaca,0xefa9aa0bbf067d35,0x6560c8acaefacabc,0xacacbe1894d57756,0x5b54d5955648f3bb]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0xe7399d77,0xb4ed3b0ec33ae4e5,0xc64bbca6bb4e525d,0x85f5c9ce97d72c3a,0x5cddec30a9fafaa5,0xb9494ff0ceb98dc3,0x3ba55d495a74bead,0x2aab16bdbbe35ad3,0x43bbecc8ff1a8631,0x8d4350c6b1a06352,0x8631cd635214350c,0x6b3206318a6f5985,0x62d70564d4b30268,0x19d64be214bdf74e,0x5ef4e5ef66e3b816,0x496654f1b3327663,0x18c632766a2866c1,0x8c6398d4a2866c27,0x664ecc6f18c53516,0xd5b70650d3b360ca,0x1aae64ef0ac993b4,0xb74afc42afc7ef7c,0x7ab5c76b5b7320c9,0x2aeade3df4a5289d,0xf957f2b34a513ba2,0xaf430fcc2b02acd1,0x853053b5653b5755,0xd6bd556bebfdbe3d,0xa5e977ed6387d4f1,0x59318cb098c632c2,0x6a28a6c18c6318c6,0x29a8b69b06198cb0,0xd145517065156136,0xca2b06a2ad78564,0xcb0b1ea2aff10b72,0xfbb0336b031db02e,0x1c3366bd2b78f2fb,0xcb0f93bf307e5c7c,0xc0f93bf30be624c1,0xf2c3e60d6b5c5615,0xc53b71d897d6216e,0x64585e3d82d9b85d,0x9b6654f163000080,0x2008020060180020,0x8801808401082dc,0x60380a4dc04400c,0x8a00c8a00c8a01c0,0x41204c11104bc064,0x500645008425e070,0x344813044412f019,0x5f81c0329412314,0xa6808a680ca53550,0x82ab029604bc0bd1,0x41b6ede52bc4210,0x8451144b750d412f,0x45109eabe5aa28e2,0xcd09bb128827a8a2,0x7aa9a2884bdda862,0x97a0bb715296a76,0x9baf298b029bad29,0x6a62b4a1574dd694,0xdd955dd555dca32e,0x5b90fc1965de5244]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x318d4318c64ec,0xd4514d8318c63193,0xb3516d50f0b69ae6,0x5868a2a8b8728ab0,0x9b065158351567c2,0xb3a3558f5957f81d,0xf77dd8193d819bd8,0x176e19a25f95bc7a,0x908425e8a210a5a5,0xb04b608427a8a210,0xe441318215f71a68,0xa292c1a12f7296a4,0xa7f04bd2f5257d52,0xe088292cac0ebdb7,0x2ca93ecacbebdaf6,0xefcfeafa9e3cbef2,0x77e4efcc1f971f30,0x3e4efcc2b02b8b02,0x68ac3e60d6b5c57d,0x5c53b71d897d6075,0xee4585e5f82d7b85,0xdf16ad4f16d42109,0x7a288469d07412f4,0x51067a1caea13564,0xd104bd5974d14427,0xa8a395d77a0abc19,0x54528e72830825e8,0xa28264ea097a3c9a,0xab2e4e559885595e,0xd5962c971bd998ed,0xd19252f53c8e8080,0x100300004010001,0x4400c0420cf018,0x8401c050104400c,0x84ec0801808427a0,0x41a80700c4b11800,0x2884400c0701ca52,0x49022209780c8a29,0x4d01100329310320,0xaac1f7812b033599,0x545bb58c9b108421,0x9ea2896ea1a827a,0x842109ea28e426e8,0x827a876949c41394,0x51cabebd055f0aea,0x72a9a2945257d4b6,0xafa13772cebbc42,0xbbbeecabdebbbdef,0x7d0eefd9e9ea9e41,0xae739c96eb4aeba9,0x8d615d739da7695d,0x7515b7615d76b5a5,0x5dd459535c2e6e69,0x5734b53159dc9de1,0x574dd6b72769dab7,0xa5c7175c57b24e6d,0x5f5515c599726cd5,0x756f20d0000e0180,0x80000070104011c0,0x601c030000001c04,0x480470180700c0d0,0xc076957020cb091,0x6d528a0d224a2380,0xc929602380c9292a,0xc11d04bc16727325,0x416c2ab87df048a,0x9aa8e0cb72ecf258]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0xe739c96eb4ae,0xba898eb0aeb9ced3,0xb4aeb939c26b8575,0xcaeeb4cee8e772be,0xb2a8385cdcd2ae69,0x6a62b3b93b56d574,0xb57372769da62ada,0xe38cae31f94327af,0xaa8ae2d5b9344aba,0xb791d5294a7a8aba,0x7297a73454db54ee,0x89cd159a7a89cd12,0xf57ce559d6957d69,0x365576bd556be938,0x7e972747553e9583,0x5631770380600008,0x70104011c06,0x1ce3a40b681c070,0x340301da39c08725,0xf25b40e000000380,0x82288e031c728348,0x9288e032496808e0,0x3249bab047412f05,0x9c7191d25070aae1,0xb9c1369faa38385c,0xb9fc9d8c6318d435,0xc650f88e193b319,0x3b584cb09a8c3262,0x6378d43198646986,0xf9a898ae26a31434,0xc52d4c59f50d5f55,0x55f5ed9966d5f53d,0x5f2054f545c558c7,0x81caebbce769da76,0x1d8575c9cb95d374,0xdb730296afae5774,0xb9bbc9bb0ae5774e,0xd3b0a6e15d7322ae,0x9b296b9374c70aea,0x5acfe15dd2af8575,0x375a5715558b6e59,0x71cd71c4d976ac8c,0xd4318c6a1a86358,0xd031a94333a6b313,0x98318131acc820c9,0xd9bcc4e589da72a9,0xa15f427b6604d033,0x9374be074e5f74e5,0xe34e57b5ed7b8162,0xf4f54f1d63276631,0x8c632766a2866c18,0xcce98d4a287cc71a,0x1318c9d9a8b6f30e,0x50d3b360ca1aaea1,0xacf8565436852d56,0xd5f81d6b5ede397d,0x6b5ed6b5ee418bd5,0xd5bc7a9394e5674e,0x5734e5574e5594e5,0x814e5a14e5574e4d,0x7605854e55957d85,0x34567565a1575937,0x4e077eebfd7f05a4,0xe937ef1f6bd4f19a]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x2c,0xabaae7adac79db89,0xcacfcb638c6dadcb,0x7157b273cb62dc51,0x56be1df65af96d28,0xaa1b1aa1a6296f15,0x7b2cf85674aea96a,0x1b1b8cb1b10aaaaa,0xb52ffb1aaab1ab1a,0xbab790bb13d6318c,0x4f589cd9966418c4,0xe539b33acb318183,0x181b32cc732caeb1,0x81b306c6b53968dc,0xacb181b302c4c52d,0x7597781e05886055,0x5605556477fe0558,0xd3d53c7e6cabdad6,0xe5b8abd939e5b16b,0x33b6e272b3f2d8e3,0x43c5b78aed96be5b,0x4b6a86d0a8698a5b,0xc55ecb3e159d2bac,0x7a86c6c0ec6e2eaa,0xaab20bfec6aaac6a,0xc6aeade3f363c6d6,0xb72dc3bec9cf2d8b,0x5adcb715db273cb6,0x2ca2ad6c1f2da515,0xa9e352a2a7ea5f18,0x3b2cfa5674aee96d,0x5560755621865558,0x65ff865558667d64,0x56f1e53b4eb59d6b,0x59d8d59d8359d715,0x9d8159da16058360,0x571605a95ad835ad,0x715ad715cd9d6255,0x581d55886175564d,0xa66176cdfd53c669,0x97a12f425e8a211,0xa741d04213d425ee,0x575097c159832b05,0x65144bdb5427684f,0x5caebbd04e60caa2,0x89cb9ca0c2097a14,0x1377504bd104bd35,0x566075657b5657b2,0x94795ed7b7462f4b,0xd4f24e4bd2f4f52f,0x5cd5d5655d5652f4,0xf53d5755d565954b,0xdb57cce967589655,0x596bd5f624db5cd5,0x96bd3d565af64dd3,0x81d7b6e4a31dd7b5,0xedd58bdaf53c7590,0x842109da28a5a5b0,0x4b60afa108427684,0xe5c88263057d0afb,0x94b5253f82b28585,0xc73a97e525854fd3,0x942c2afa92bea970,0x57d105257d656077,0xddf7655e3655e378,0xe9577e7f57d4f23a]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x1304210842109,0x82300426310b1084,0x21284210842608c0,0x208565115c12b047,0x38ef71cee315c53a,0x5a23b90950401168,0x4210842c284b74a0,0xea097a28841d0843,0x90a0a2082a288439,0x10536097a28e4b58,0xd4ed415360aea7aa,0xae696a62b9ae6a0,0xae2a0aeebeaaa70b,0xb665b86be84abeaa,0x2ebbcac8ade45621,0x982609826084210,0x426304a58856113,0x21584c1584c0380,0xa58ac2b0ac2601c0,0x52c42201c76b8dd7,0x192e40d4d1f5c22a,0x9a7e8cd318c65996,0x6399c5cd9655d985,0xc596b598e52f8cc6,0x95d3ad5d36d013fd,0x691ed5d10d693ec4,0x75394e56b4e5834e,0x5574e5714e4fd3ed,0x3967d3955d395a53,0x96456b60d395f5c7,0x635675c57364dd96,0xfdfd6cdab7c59966,0xde7895fd545e753c,0x6e189ca72c3e5965,0x5d9655d906313d62,0x73655d89cd957627,0x3056589cb13d62cf,0x655d8abd95762730,0x565897d996639963,0xb598d3acabc0eabc,0x42abaaaaaaab23bf,0xeabac697a9e442b5,0x9ee9caae7aa72abb,0x7e9cab29ca7ab3aa,0xeabaae9cab2979e2,0xb5b069cab2b5b067,0x5aceb8ae6ceaaedf,0xc0eaaaaaaaaab23b,0xfedfac6d7a9e370c,0x5acf93dd8c4e56bb,0x1e6cb316b8316b63,0x189eb139b32cc832,0xccb31ccb1dec5aec,0xc1b13972b2c5aecb,0x5b13f52dd6616075,0x5621615556155591,0xdff6156357d4f1f9]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0xc6318c65,0xf88e18de31a8ce2,0x34c50d314b5885a8,0x698ae296a62b9a86,0xaf9ee8ea36af96aa,0xfa2e2983abe8122b,0x284f508421096ea1,0xa825e8a213d46517,0x421144f5c89a1374,0x27b04f577421c886,0x2097a28e4b5374c6,0x97a5e9bad296a62,0xb4a3c9bad29baeeb,0xbaaabbbc666bdebb,0x8e228aa2cbac6afa,0x9e488c6319cb599a,0xb3196b7acca3a16b,0x2cf642d8a4a7eada,0xafc4d559e2ba7aab,0xa8a96642ae627aba,0x88af2038a5084210,0x8c21084c10042108,0xc21084c100821184,0x233144108c6108cc,0xa288a3a862509437,0x1e6e31dc58b91352,0xc4d721ea080a30c8,0x4bd084211a761d04,0xbd14425e97a22842,0x1e873a9e4d5d04bd,0x3d421c8842097a28,0xe7342a0a9b057509,0xdab6aeeb097a7385,0x753556559555596a,0xd596e4af20d71545,0xd158d5d5bc8ad084,0x25e84234e83a097a,0x2884bd0843909aa2,0x97a2884528e5751,0x82d704bd2f73949,0x8412f4e5495f7586,0x751e4d5594e5ed72,0x72acaaaacaf6acbd,0xeca8d225aa2efac6,0x9ea9e44284212f42,0x11a741d04bd14425,0xe8421c84d5104bd1,0x4427a873a9e84209,0x7a7ae72830833a8a,0x2eaceeb097a729aa,0xb2e4e559555595ed,0x59664ab1fd69545d,0x158d5d5bc80c4210,0x84610842608c0109,0x82158426590b1194,0xa4884260842608c0,0x20ac65115c12b047,0x38f171d2e435c54a,0x5a24b90750403186]) = true := by decide +kernel
theorem c88 : R 88 4 (p64 [0x84212f45108d3,0xa0e825e8a212f451,0x39423e872ba84d55,0x74412f57509ea28e,0x5751e82af0656097,0xa5ee7283082568a2,0x8281eb094a3c9aab,0x2e4e559555595ed5,0x962cbd22d8b545d1,0x58d2f53c94d08425,0xe8a211a741d04bd1,0x4423a872ba84d579,0x4412f565d3427a8a,0x395d77a0abc19573,0x9418412745141407,0x584951e4d5597272,0xacaaaacaf65c90ec,0x5aa2e8ac63f34a52,0x89df957f2b34a237,0x44ed15a2aedfd159,0x54dfd437cc2b0291,0xd1853fd3b4853b57,0x55d6bd556bdb96e6,0x3d6e66b7ed6362d4,0xf195118461184210,0x84210042308c2308,0xc6130460201a108c,0x6108c6a098200342,0x11002608980114b1,0x20f9419e847d05ba,0x1191541f5340b1a4]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (cs c24) (appendSafe (cs c32) (cs c40)))) (appendSafe (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))) (appendSafe (cs c72) (appendSafe (cs c80) (cs c88)))))
end Cp10u3d2
namespace Cp10u3d1
def R := chunk book p10u3d1 p10u3d2 92 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d1 i n := chunkSafe Cp10u3d2.safe ok
theorem c0 : R 0 8 (p64 [0x37cdf5e4df50d59,0x52d5957cdf1d4df1,0xccdf61de357de31c,0x46f685a378d5f1b5,0xa31ad4357d4386d6,0x17f59341dd15bdeb,0x41d078d5bb4dcdb1,0xb82ecbb2ed412ecd,0xf324bb4ad2939529,0x395412ecdf2ec692,0xecdf19cbb3a4bb41,0x4bb395ab2ecdf324,0x652ed2f3a4632eda,0x139587485ab18553,0x5ad21395412ed435,0xac5f4ace5504c952,0xd05664e96ad99385,0x1741c410c52584e6,0xf3bcb18df37d2f37,0xd435654b5655f37c,0x5d37c5b37d8737d6,0x1164df15da168d8d,0x57d2f68c5550d5f5,0xe1b585fd6b54574,0x57b7252749e35755,0x2536c6e0c93250b3,0x24eb4bcc937d1d3f,0xd153fd03504c937c,0x53144c93ac4f324d,0xf134c948cc940c4b,0x324df42c493252f1,0x1d0b48cf540d8142,0xd2f4744547543455,0x614258d455734750,0x95cd1d52d155cd15,0x6adab384435bc415,0xec1d045cf5c4b40d,0xf37d2f37d435654b,0x5654137c3f0f4df0,0xecdf61cdf0e4df0d,0xd2f61d8d57d2f764,0x3550d6150d6168df,0xd384337ac317241b,0x3e356c42f36c6e0,0xe93a5533a52b3a4f,0xf624e95953d3a4fd,0x624e95942d0ace90,0xa4e93fc273a4df55,0x4e93f5893a4df095,0x534ac233a52f5556,0xb3f58954d2f47421,0x4a5d958d6b3f5894,0x75a74f5897641f3f,0xd4b3f5894f55f625,0xfd5cdd34dd074952,0x70741ba3cdb2ee37,0xcdf4bcdf684df52d,0x6557d650641737c1,0x537d8737d5f37c13,0x4bd876355f4bdd96,0x355f765a752e697f,0x58b8850784d27044,0xf8d4dd36cdb1b83,0x7cdf4bcdf684df52,0xd6557d650340b37c,0x937c0737d9937c0,0x54bc034bdab70c01,0x65dab69d5f7f54b7,0xf4ef3bdbb3bdd55c,0x5b136cdda34db1b8]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x318e6318c6,0x378d433f88e18c72,0xc4af31a863b0a931,0x7a631cc6378d4619,0x1a619e5e972c27cc,0xf3ccbd3d4b93acbd,0x4accf3ac913ac811,0x9c5d3ac4f3acad0a,0x41554409208618ac,0x6318ce5ac62b29ab,0x30c5314ab630a965,0xa9e306cc65996315,0x94742d63cec4fb0c,0x7334d939ce3e1827,0x2f0e33a48f3a47f3,0xa45b1343b3fc273a,0x4a7574071f4318de,0x318c6f1a9cb22c6f,0x18c6378d461b0635,0x28c3ccc871d6cb19,0x6e618b63cd05db8c,0x5324df32d1de1924,0x69923a99232a1624,0x9925284a09a92028,0xe8b18c3158c672d6,0x31594759862b18cb,0x32c62b2860b1879b,0x2d4f3a16b58c5618,0xe66c10143f8e2ef0,0x949d2459d2399d23,0x188e1ba56119d251,0xaba018e6318c630e,0xd619fcb18aca19bc,0x6142c632ccb13eca,0x19ac632ccb18aca3,0x8d933d1931ccd364,0xcd464cf334fd3652,0x9474891ec6f18457,0x47445474214749d5,0x8c011ef314c53dcc,0x543cc538cc53f4c5,0x26c993152b314e33,0x14f53151d3dd0f31,0x4f5475193ccfd3fd,0x8921c771ac5f1557,0x30d58907d7325c66,0x89524d652456523d,0x6552d6557d65235e,0x322de352de357de3,0x2258d68de357d8d6,0x8c8765d7369de561,0xce164ce16b4e1385,0xd362e353bdfd36c6,0xe0bb4ecbb37cbb2e,0xcc92ecff3a4e53a4,0xe54ecbb37cbb4ec8,0x520cbb78ceb204bb,0x4ece91fcbb5651f6,0x1cbb4ecc92ece92e,0xce556ce54ecbb6d5,0x3b1f47b4a52356ce,0x54eceb1e5231dcff,0x3953b3254b3953b4,0x7d9957ce145d4510,0xc334de2183cef2ee]) = true := by decide +kernel
theorem c16 : R 16 2 (p64 [0x631,0xa86a1a86a18d6621,0x86a50c58998629a0,0x7298de3518629a88,0x2ed0859bc6f30c56,0x18a82ed085b186ca,0xd926ec5d92a5d90,0xa5d8d25d96e2987e,0x16832ad81a3e94a5,0x29ea1c6629766298,0xe57d0c52ae872abf,0x4f78c5314bb42ca1,0x3ccf542cf5264e34,0xec934ec832d4b314,0x43d0ac176640b181]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (appendSafe (cs c8) (cs c16)))
end Cp10u3d1
namespace Cp10u3d0
def R := chunk book p10u3d0 p10u3d1 18 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p10u3d0 i n := chunkSafe Cp10u3d1.safe ok
theorem c0 : R 0 1 (p64 [0x1,0x2c4b26c4b4344b2d,0xcd132cd108c2112c,0x1f12c1d12d0512c1,0xb26c1926d0548417,0x40cdf484df054b75,0xa4130440f0340b02,0x407014037e4011b8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p10u3d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp10u3d0
theorem close10u3 : ¬Possible full target (MorningSuffix.rootState 10 3) := Cp10u3d0.safe 0 _ (by decide +kernel)
namespace Cp11u2d7
def R := chunk book p11u2d7 (fun _ => none) 0 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d7 i n := chunkSafe noNext ok
theorem c0 : R 0 1 0x4074c40028 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp11u2d7
namespace Cp11u2d6
def R := chunk book p11u2d6 p11u2d7 1 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d6 i n := chunkSafe Cp11u2d7.safe ok
theorem c0 : R 0 8 (p64 [0x108,0x2108044100c8421,0x44108402688082,0x2108421000230842,0x60002100465281cc,0x80401001101d,0x5100140840104d88,0x465014022004004,0x8420399080128044,0x800908404b5280,0x28000200a0100001,0x1c0201120110a06e]) = true := by decide +kernel
theorem c8 : R 8 6 (p64 [0x2108,0x421004c130421284,0x26094250980f0210,0x840108401084c202,0x3084a21004110002,0xaca21180b400280,0x20008078000,0x100500800008e010,0x120110022000f021,0x982109441084201,0x102e095c12a0a07d]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (cs c0) (cs c8))
end Cp11u2d6
namespace Cp11u2d5
def R := chunk book p11u2d5 p11u2d6 14 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d5 i n := chunkSafe Cp11u2d6.safe ok
theorem c0 : R 0 8 (p64 [0x802,0x8040180840020001,0x40840440100029c,0x900885061a94a94,0x88a8114028952948,0x8a8488a08644500e,0xa509425182e55292,0xa401882308c2308e,0x4a92a4a1046208cc,0x1224c10802900322,0x88a206e45101d628,0x2722880ec0015102,0x15042450421ba941,0x87d108481244511,0x44504e4510d05120,0xa22880ec0015120a,0x22a120c300000020,0xa01000420010000,0x4700804000a70240,0x221415f22046a08c,0x27948840dc8e92a4,0x424880f021084210,0x8421080210823055]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x210,0x80050040118,0x250880000881038,0x91108840004431,0x1442088233962500,0x4650006500882108,0x40b4910525109221,0x125489224880be4,0x2088420084009402,0x2044e1080c821108,0x8865114039044,0x119cb12802328003,0x280440080490840c,0xd910411a82309e44,0x91081b91c092a449,0x124408c210445114,0x280801280440080,0x49080e601a942019]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x4200802001401,0x802508800104006,0xe100c01004032802,0x18020100201080e,0x6210040100c00394,0x108025088201804,0x1004118211846301,0x62104e2208c21084,0x21001c1184214000,0x1184a505f0002058,0x201940000044004,0x203208060080201,0x83700042008c4000,0x37073100c0100401,0x802308060001200,0x230140006e1362,0x3180b108c2108420,0x42308423084260,0x100108000854a0b9]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x10842100421184,0x2034421084200842,0x2084220488842108,0x401080d108421284,0x2108441088408710,0x8421004220840688,0x4210841980821088,0x10e217042e085c00,0x3a2101a210842510,0x5c109820130a12b0,0xa0b9108401080d10,0x84210840203a4064,0x1084068842108021,0x6621704a204220c,0xc426080408542504,0x2a0c8108c23085c1,0x1046108421080011,0x842158002094a0a0,0x1084610842100021,0x185c11046108420c,0xc80108332094a0b4]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x1084215802101a2,0x10842208420101d2,0x3e88461184209c4,0x4118421084200382,0x30842800043094a0,0xaf00800208400280,0x8c40008e00804,0x781084610842110,0x211841988823084,0x210664008419900a,0x505c880600042000,0x37000020dc043480,0xdc1f4403080010,0x419884011841b80,0x6e0000865000,0x1b85788421080210,0x84203542108420cc,0x4210660228215282,0x94c631986418c660,0x668087060942506e]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x2108,0x5c10b800744203c4,0x21084a1084210098,0x5095050550842008,0x4078842108044101,0x5442101e21084200,0x8419885c12841988,0x42100810a84a8282,0xd042108421080210,0x85610b8220ac2108,0xc220056100562082,0xd042108560085c10,0x8421084211042110,0x80fa2108c2108422,0x46108421104210,0x8419904217080528,0x2bc4210842108021,0x662170441584211,0x84400ac2001c4105,0x78842e084210802b,0x856170440844210,0x84400ac20001d0af]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x1098210,0x421584210a44708,0x4a10852078148332,0x142528813c94024,0x8925324491244704,0x8884211802170421,0x8421088405f1084,0x23004203c4210842,0x1008820348842100,0x42101e2128421084,0x1988420cc0450422,0x10842505a0842108,0x2108c2101e21084,0x2100421084408710,0x8421004203c42108,0x4a10842108840781,0x842100421084078,0x8421084600844078]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x201840000,0x4010660118401184,0x2001c00024000148,0x810800a084000,0xdc3ac06450060200,0x100401801980ca,0xb118070084811085,0x420204205042a0e,0x6019140180800004,0x10060066032ac46,0x1c0212044214108,0x81081410a839800,0x802804001080,0x4c00011c02000053,0x8120110022001722,0x1084c1080e10ac21,0x94260842608c023,0xa009880f1284a808,0x30c4210842108421,0x48421005205a1318,0x888421304212842,0x1083312842108402,0x2041989419895050,0x669084640112488a,0x228882308a09c8a2,0x2a0408c8a8588a08,0x48a811508002a0eb]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x318c661906,0x319819a11cf1b060,0x9425078260842488,0xa228842488a0848a,0x23958228868288e8,0x26a0848ac103484,0x210842109805605c,0x10846b084cb02205,0x827108271482714,0x82794a413875a84a,0x9104a1104c911502,0x2a002294a5280552,0x8244421085291003,0x321084210842108,0x405084610460be23,0x8c2308421080211,0x84613041981020cc,0x4210833000825283,0xcc631986418c660,0x668087060942506e]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x201840002a01,0x840301400004600,0x8421008600080000,0x40be00000a80046,0x800500021000200,0x80e6000102100c1,0xb800000802000403,0x240001580004401,0xc008c30c4211042,0x4084210842108461,0x800d22630111084,0xc104a2132c250982,0x10b0251042108c02,0x205012a0254141b8,0x2960800285208d41,0x184f208e52500922,0x494c91244911c168,0x2108421184200182,0x308c2308c2104a00,0x8c2219805884138,0x88234a41b8240842,0x10842200426084c1,0x880108c19d04198,0x88030844601420cd]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x8c,0x2118421104611842,0x130023084211800e,0x8c2209420af1098,0x2108021084210882,0x128422481b842108,0x4230840108c21066,0x2208c21084003882,0x9482804200008008,0x608c02108021284,0x4100c0fa21184210,0x8461084690842108,0x5211000f02308561,0x1046118421300060,0x84211800e08c2209,0x420a5000000200a0,0x1006021009800041,0x200222000014e048,0x4400880066884c1,0x840108561084210,0xa447084a10892087]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x40006e,0x2012e000002306e2,0x1108119040074370,0xaf000001000008c4,0x208c4221023,0x2002308c00000006,0xe000046108811904,0x1b83480000000401,0x622880084,0x81982412c80634a4,0x1385a00000000401,0x62288064b,0x40230120954031a5,0x20af108000200200,0x4601084012844003,0x4884210846108021,0x1842108441184210,0x80231052905008c2,0x308c215844118461,0x1842108001184213,0x608c2209420c3]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x18062008800000,0x301845100c968046,0xd20954c018d290,0x66a94a54a4a12984,0x512f29488a8488a8,0x488a0854a5084154,0xa9494225c2308e4a,0x92a4a08c42069108,0x4210842108231084,0x208168421084210,0xa421084230841981,0x420cc4c08c335083,0x3132412aa420cc37,0x8000000000,0x84200402080a1088,0xfa0000040008000,0x1c00134410042203,0x7000000080100820,0x12e0001c00100407,0x482003a0508440af]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0xc03,0x1004400000180c22,0x88064b4023006904,0xaa600c6948334421,0x842108421284212,0x8422001900000000,0x20080000c0400842,0xc0701412900632,0xb402014a0be26084,0x20464511442118a2,0x288a203aa09c8a09,0x49a2218ac1144561,0x41ae119000110040,0xdc232282309c0118,0x46a104645046ad10,0x8408c30c42130421,0x840109821094210,0x84c1188e80982509,0x4810578000020002,0x1080000c070084c1,0x60380a09480319,0x4108080528334000,0x800008007000208,0xc4202b0051080082]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x81080,0x10082028420034,0x8000000980008000,0x20084005f21000,0x9008119000508232,0x282321023203e88c,0x2108423084010846,0x108c610880108c26,0x800709822042020,0x3a20d70000000098,0x80410229000020,0x2842003e84640001,0x211004206e1192e1,0x19141184e008c235,0x823228235688408,0xc80e8461f4000008,0x84200c00180e0,0x1098200c07014139,0x63282101021029,0x4108730000008000,0x800700023046210,0x158101442080609b]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x421494a,0x5014118144502ea0,0x114a170929295852,0x9585057800000000,0x46200001180002,0x188119040b04612c,0xdc0000037,0x8119040c82110,0x4a21004248802488,0x4013402014a21344,0x91109442008405c,0x8220082200041594,0x4230208002000a00,0x140108822916b202,0xe4035480903f0960,0x802000070,0x42100c0038a204,0x247209a0cd58505c,0x8842108426084210,0x8529084a10880073]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x842108421004,0x2e08561104c11842,0x3080010880530415,0x421084210846008c,0x23085c11027108c2,0x10ac00104a505508,0x4250080e9004202e,0x4911445608220004,0x1594423029442108,0x40008,0x2042202804c0802,0x20b420aa00000200,0x4210407000,0x4110000102080000,0x800100000004d10,0x4400000d20000002,0x20800001c001,0x40748203880000,0x814000000000001b,0x88000001a0dc0001,0xc408c82058370a5]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x300002008801,0x8004000421100300,0x1c328844215a0134,0xc561500d71084a12,0x80a548441314022a,0x413914a17c8a5614,0xa561415e42109252,0x88a2109222880ea8,0x8c5046c504245134,0xa086469403352a01,0x8730842108c2008,0x40c8842109421080,0x2109840871085252,0x80a08c820640a501,0x4450b84502525294,0xac294ac282f84210,0x8401081910840108,0x401084c203980000,0x2800108822916b20,0x32403d4fd903f087,0x10842108420084c1,0x8c213044108c211,0x84000844029820b4]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x1084,0x210842009826301b,0x10982109421304a1,0x98250942605c884,0x2130426084a6384c,0x108251084a638421,0x8ca6581b1081914,0x88a642820eb26084,0x20464511442120a2,0x288a221445134a83,0x95822b045630a0c8,0x1084c10840108420,0x9440108421304250,0x8409048846400244,0x114450023900232,0x46ac046ad102326,0x881184617c210842,0x1084a60842160421,0x299c108423299614,0x4a22990a0830c00,0x20080001000,0x108401800e288442,0x15a0134c56141720,0x1004000060,0x84200c00194420,0xcad009a629500b9]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x230000104000,0x20000020398464,0x1291004228232,0x28011e8239002320,0x46ac046ad1023268,0x811846cd87800000,0x4210060010070,0x84c100600144221,0xa08404c01585064,0x8000000200,0x1580080a200,0x9a100c11c8294421,0x842108821084230,0x8400184270b42230,0x2111009082d0421,0x84210802b0ac210,0x8d61099606c0a170,0x42b0a4290ad209c4,0x19a2108421084210,0x8421094212a40c80,0x1004000080,0x2004210060014422,0x10ad009a02b0a0b9]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x21084511448289,0x2608a504ea22144,0x348272288a812529,0x4f20c8108421084,0x23004c13180d8856,0x1099612827109825,0x84c1284a1303484,0x2130421080210841,0x2884208c421084c1,0x942102414a21084,0x2108581084118842,0x108425084a904100,0x3000200806000,0x60380423080301c0,0x504e424006504202,0x14a0d7000000008,0xc000400104000004,0x640000001180010,0x4000000be42,0x12010232002304,0x801191411908407d]) = true := by decide +kernel
theorem c168 : R 168 2 (p64 [0x210842108460,0x84c10b821094213,0x421008214a4a620,0x2bc4210842108c01,0xb821584a1304c10,0x84020852929880aa]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (appendSafe (cs c24) (cs c32)))) (appendSafe (appendSafe (cs c40) (appendSafe (cs c48) (cs c56))) (appendSafe (cs c64) (appendSafe (cs c72) (cs c80))))) (appendSafe (appendSafe (appendSafe (cs c88) (cs c96)) (appendSafe (cs c104) (appendSafe (cs c112) (cs c120)))) (appendSafe (appendSafe (cs c128) (appendSafe (cs c136) (cs c144))) (appendSafe (cs c152) (appendSafe (cs c160) (cs c168))))))
end Cp11u2d5
namespace Cp11u2d4
def R := chunk book p11u2d4 p11u2d5 170 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d4 i n := chunkSafe Cp11u2d5.safe ok
theorem c0 : R 0 8 (p64 [0x21,0x56581830705760a,0xec16701e0b8c15d8,0x312aec1815c70aea,0xb2c0abaacb02aeac,0xeaeb02c189390842,0x1204911445109080,0xe452e245120a242,0x40191448288a22e7,0x15448288a84842,0x6525bd8392b7282b,0x7256e4adc9af00e4,0xadc95b5c64adc95b,0x9306b7adf05bd6f5,0x655b5bd8356d0b7b,0x6adabaadab6c1ab,0x6c1ab6adaceadb06,0xadace3a221084210,0x8420044210842108,0x4210982118420284,0xad8550842108c256,0xc421085610842108,0x4ae8842109429050,0x84210842308c212,0xb621096d10ac2309,0x6d1081212dab6b76,0x23096d12deb6c85c,0x5b5ab1184b6895b9,0x2e2adadace8b4084,0x2108400884260842,0x1084210842608461,0x8021088256c2e6d,0x6006dcb72dab716d,0xe5993e5b4b8f1abb,0x2daddd9835c78bff,0x183e356c1b77c0fa]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0xadaa4ad805252952,0x57540148ca00a465,0x6c0ad8a4a2094614,0x830e4014a5220a46,0x92940148cadab629,0x2a4a04902518520a,0xa9496f56d5b92b72,0x56e4ada24656d5b5,0x755b92e2adc97156,0xe4b8ab689199d58d,0x6f7356f5bd7392de,0xe6ade656d9d60dbb,0x92b725c55bc48cb8,0xac6adadace8f2aa4,0xadab605c94256e4a,0x92b6adab6adc9525,0x494256c4ad982e40,0xd5740b5758357583,0x575835759d5c5835,0x740760d71025835c,0x68ddb06ddabec1ae,0x2c1b76e6b06c1b56,0xddb06c1afeddaf63,0x325495b00a52910,0x523294a92baa5001,0x25556f5bc4a56140,0x128c290694802949,0x5220a46548029196,0xf5bc5252b1250248,0x29551482e490240,0x84240922288a2120,0xb380e4829712414a,0xe920a57490240905,0x2e24510d05120a22,0x8905120a22a1214a]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0xa548025494a,0x20946911505004a3,0x4a5222a122296704,0x904503aa5084a0e1,0x56c525480292a4b7,0x8042008168842109,0x2488a228862420c,0x90902288a241502,0x409024240d914434,0x1445120a4120a22a,0x1212221098210192,0x2de451144b108459,0xc8a5c48a59c8a411,0x6722ce45bc8a22e6,0xc52e2451173800aa,0x4116752ce452ceb7,0x8b6a94a900525480,0xd5104a3488a81140,0x9804a34a5222a122,0x296704904502ea50,0x84a0ff548025be4a,0x56d6f02d5b2095b3,0x49520440256ccada,0xb6256cd254940920,0x4a3095b104210842,0x40922288a2189080,0xe452e245120a812,0x120548a21a0a2288,0xb9c00f5209051150,0x908e9084c1080990,0x112288a2588459d4,0xb8914b3ae2049148,0x22ced791445cd8a5,0xc48a22e7003d4822,0xcea59c8a59daf163]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x84208,0x220884110c22100,0x2218925c44252940,0x22aa0520445b5af1,0x6b98c6318cc320c,0x6350c663108378d6,0x5fcd032c6b5ac665,0x656532e360d71085,0x6158421084200856,0x15842108c212ce05,0x96b5adb51584b5f,0x17f1584b5884b589,0x6f5ad6d92e329497,0x11541084b5884c13,0x421080212ce2130,0x4c108425104c1304,0x21304012d625ad6b,0x6d44c12d6256d6b5,0xb54b3a8528421184,0x6118461084200846,0x308c217044118461,0x184c12da0408c230,0x8c26096d02008118,0x4412942626318c63,0x30c831963371b534,0xde3198b6a11cf1b,0x65755d0b9000060,0x1800d000aaa80470,0x801800f8000510,0x800180aa9a805540,0x652ba46130040155,0x28902015552aa02,0x14a168529520094,0xa5495257544128ca,0x5295d94a445424a0,0x4900503f222a0450,0x320128ca5084a118]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x1084,0x10042231af210443,0x1080204a01116d24,0x9711094a5008b381,0x481116d6bc41f400,0xd80a40009c0001,0x40580059c0608c,0x21029710110059c0,0x328800940424088,0x4014b3814b3a84ec,0x8421082008446088,0xc2108a56d4402902,0x2184421098011001,0x116d249712085211,0xc4110cd7884b084,0x22b24c108a229845,0x2086230982130a56,0xd4408d4822dab7ab,0x2c1b7645648662de,0xc1914432b2b1ab04,0x32b2b1adeb7adee6,0xadeb68cf88421304,0x2132cdd8944c0982,0x109821084c010d01,0x842108021080233,0x43628014a421c2,0x60982608421084c1,0x288260982b096d15,0x84c0384c10982108,0x466500463042008c,0xc010cb8d0029484e,0xd8c63183c59bb62b,0xf8632cb6d9810b97,0x164d6d5b5cc58dbb,0x72b2b1b76bdae6b6,0xb06c188990841004,0x22308422de420886,0x2108426004554022,0x2da492e221294a11,0xc052044335e2113]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x421184611842108,0x40008c2308c212d6,0x2200c231bc2308c2,0x309825b49802aa23,0x8425b4881104a50,0x9d88423183311846,0x1084210002308c61,0x1842e088059c4630,0x62230b825b446108,0x4b691002094a1273,0x18cb198c66191a30,0x6263196b32ba6319,0x6b5ad63564cb5ad6,0xdaab265755d0f000,0x60180000080269,0x67001003002f0000,0xa01000300c055406,0x52ba461300401550,0x10902014aa808052,0x8528842094c00886,0x2108223244208862,0x10982114a5100a40,0x817914022aa0111,0x841094210e2104a6,0x44310446108221,0x88a200443108a22a,0xa011550290022aa,0x4109420f0000065c,0xd890015500004010,0x160000b380064500,0xa0110002aa0000ca,0x2015501090221005,0x2aa052cea1402108,0x2530022184464884,0x110c450081380446,0x108a22a0a0102d02,0x9002056410942104]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x108,0x4610846118461080,0x2118421084411842,0x3084b6804622e221,0x304b68100555af6b,0xc438842100221082,0x108d79002219441,0x295b5100a408866b,0xc820be1084210840,0x1083f10842108c21,0x18420dc4210842b0,0x4211042108440dc,0x10842358425ac425,0xac0b98841ef03910,0x83710842128425ac,0x4a12d625ac426080,0x45654252b2a12c10,0x7e2e08c23083d108,0x42100425b56d0d45,0xc12da2e096b12daa,0x5c44b6896d3784b5,0x896d1185c12daac1,0x16712da21304012d,0xaa1296750d4877c5,0xac39e2d7c5af8aaf,0x16d0d78b6f16b5b5,0x7159d6b6d78b5b1f,0xc57d6b6d55f5ad5f,0x6655f12710846118,0x41b88421080212da,0xb686a23096d10b82,0x5096d12da232b025,0xb44b6884c1008b3a,0x84a59d4276631833,0x318cb5995f318c63,0x316d42e66624cce3,0x56832ce657d5f0cd]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0xc6318c66190,0x6378c6a1b86c18c6,0x62d68360caeaba14,0xa2108c2308c23084,0x210042308c2308c2,0x30842208461184c1,0x2da0400c2308c260,0x96d0200aa904a509,0xb18c6318cc320c6f,0x18cb19b86c18c662,0xda8557065755d0af,0x350c6318cc320c6f,0x517b318dc3530631,0x98b6a16de78dec19,0x5d574348c6318c66,0x1906379ab104c637,0xdec18c662d68360,0xcaeaba1722308461,0x1846108421004230,0x8c6118d4108dc6ac,0x42308c26096d0200,0xb388c21096d02004,0x12942586f18c6319,0x86418de58d7b373c,0xda88263198b6a167,0xc195d57430c42118,0x4211846118420084,0x6108c23184b58882,0x30846308c231bc21,0x2da002aa45c44260,0x96d020466bdaf14a]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x4211846109e,0x210842b00425b56d,0xd44612da212dab6,0xd2225096d12da232,0xb0459c4b68856600,0x8b3a84a59d42b200,0xd8134060096000,0x80202c0300cb3f8,0x22814b8808b3816,0x702ceb6892032b84,0x59c023808459c8e4,0x11670296750b908c,0x2308c2108c210840,0x108c2308c23184c1,0x2da0408c2118c211,0x8de1096d001045c4,0x42e0882335ed78a0,0x18c6378c66190631,0xbc63798b6a045565,0xbb32d6da995932c6,0xe6b9a1a421f16be2,0xd7c5af8c1f16de2d,0x6b6d22b5ada1ab06,0xb8b06b5b06ddb06c,0x1b06dd87d0842308,0xc2308c210840108c,0x2308c2308c217044,0x118461184c12da04,0x8c2308c26096d02,0xaa904a50a018c6,0x318cc320c6f18cb1,0x9b8da9b06f18cc5b,0x50b3e0caeaba17c4,0x2108a00884208045,0x1002218845294402,0x90022aa4128820b9]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x2108c23084210,0xb820084b688c25b4,0x42108565084612d6,0x25ac465604b5896b,0x10ac20096b5094ac,0xa84ec00019736240,0x6000002015526ac0,0x2ce0301670000a0,0x10160180602aa032,0x95d22d605540422b,0x24d00805295915e1,0x842318423084602,0x42308c611842e08,0x82308c231bc2308c,0x26096d0200b388c2,0x10857001552094a1,0x401084230846108c,0x40846108c210882,0x308c210837008c23,0x8c260b8b68b2040,0x38aaafe4129424e2,0x108c230857108421,0x580212dab6b6a230,0x96d1096d1096d5ac,0x4a12da25b4de12d6,0x25b4465608b3896d,0x10acc1004b6a84a5,0x9d43200000cb9b12,0x301550000401016,0x180602ce00200a0,0x1155001553780602,0xaab68aa032b8459c,0xaa808459c8e4008,0xaa814b3a862c4211,0x8c21184230102118,0x4210c44118461084,0x278002588c230982,0xe2da298100e2ce28,0x904a509388423084,0x2308c230840108c2,0x12da2208c2318425,0xb40011c8b8884c12,0xda0401676bdaf113]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x67e2d7c5af8b5f1,0x83e2dbc5ad6d16d6,0xb5b59360d715adb5,0x5ae8c1ad6b5b6ab5,0xafec1adaddb06ddb,0x628a2108c2308c2,0x3084210042308c23,0x8c2108441184611,0x84c12da0408c2308,0xc26096d0204b5904,0xa509b18c6318cc32,0xc6f18c6e1b06f18,0xcc5b50b6e0caeaba,0x1542108421080210,0xca21084211842308,0x42e8842108460084,0x2208422069084211,0x8425ac425ac0b988,0x431f05f1085d1084,0x2128425ac4a12d62,0x1084022b2a12a0a1,0x1310ca2e08c23086,0x310842100425b56d,0x16c5c12da2e096b1,0x2daa5c44b6896d37,0x84b5896d1185c12d,0xaac096d108420096,0xd5095050ca8c3c5a,0xc5fe2d7c5af8aaf1,0x6d16f8b6f16b5b57,0x15b56be2d6b5abeb,0x5b6aafad6afb02af,0x88c0842308c21744,0x2108401096d5b45b,0x1184b6885c1284b6,0x896d1195812da210,0x84022cea12a0a127]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x10846108,0x42308c21000231a8,0x2118463096b1104b,0x6884611846108801,0x196d0c4441185613,0x981195b10a29084,0x8421040210841,0x124ae908221a4a51,0x8a808862082e4c6,0x318de370d8318c63,0x32c872d6c4996733,0x2cc7a0caff02d042,0x10842108c0108421,0xb8210ac210842e0,0x842118425b442608,0x4c028421086b1084,0xc5084a1294262210,0x842108c010842108,0x4210842e88426084,0x2108c212da213042,0x5b40452ce21284a5,0x870842308c21ac4,0x2108460084b6adad,0xa88c25b442109825,0x96d12da6f096b12,0xda232b025ac42130,0x4012daa12a0a1631,0x842108423004210,0xce210ac21084210d,0x221098a108423084,0xb6884c1096d0114b,0x3884a129424e2108,0xc230869108421180,0x212dab68b623096d,0x1098b6b2625096d1,0x2da232b025b44213,0x4022cea12a0a145]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x421098b5b1e21196,0xb1080b9884378842,0x1584212b62109821,0x304202dec1896b13,0x15b574425ac4c56c,0x4b5ab6c1885a0421,0xde210982308c210,0x425b442b2dad588,0xc25ac4ad896d10ac,0x230982101af1b44b,0x6898adaba212dbcf,0x98ade04b3ab6018,0x86415b5108012b72,0x2080a2294ad804ad,0xad6adaa4ad895b96,0x14a52b6a8094b5ab,0x6ad884104212d621,0x1846108420084b38,0x84c1184210944118,0x4c108425084b5ad6,0xc788c25af9e1304b,0x5895b5ad6d129675,0xb198d4378d65fcd,0x350c63198c420de,0x3318b0a10b586665,0x7ccafd8334842408,0x424884320842114a,0x51148220982294ae,0xa88a410d257c8a22,0xa0434a4a84ac2120,0xc8a00c0400002,0x80300c03010002,0xa01100020d4018,0xb680cab11807008,0x4811080295501155,0x296750af0100019,0x1401808000040100,0x6020063010b6b260,0x522d40016d019562,0x300e010902210052,0xce022ce052cea14f]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x21,0x96b109961080210,0xea2108561304256c,0x4210ac2609820096,0xb12d6256c42b0980,0x7096b56d83109b29,0x4a5754adaa4a92a4,0xe5314aeaa4a9294c,0x74952c2a4a5764e5,0x315d63e4b8aa4a92,0xbaa5ae4aeca4aeca,0xc294210846109821,0x1c213183b885610,0x84a1304378942608,0x42608c023a03c885,0xd1284a80844c4210,0x84210ea210842108,0x42118423104210a4,0x2108029057b18c1d,0xd83ab2cc732cd5b2,0xcbfb15d632765b6c,0xb0b1cb38e2b68b6c,0x5756757407b08210,0x844108c80e649114,0x4511048407121184,0x52e245115021188a,0x1243691508116f22,0xa162296722a04542,0x2a85654a52baa5,0x6d52549527298a57,0x55254952531d2575,0x4c5758f92a585494,0xaec9ca62bac7c971,0x549525754b5c95d9,0x495d9585f0421084,0xc108460084215842,0x1086f10842608461,0x8c2108c01084210,0x842508461105210e]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x21084211445114,0x82189021092210c8,0x2408a5288a410d2c,0x1144540869495095,0x83e8c6318c661906,0x378d65fcd0350d43,0x3188473c6c1971b0,0x5790842108a2288a,0x410c481084911443,0x215021a142408a52,0x88a410d2c1144540,0x8694950958474423,0x304c1084c1080e10,0x9823328263077130,0x5613056119807098,0x2608561084a13042,0x1304013043289425,0x4042b22609821184,0x2608407084c60ee2,0x60ac260ac26295d1,0x304c130561084c50,0x982109820120218c,0x4a12a02145108421,0x84210ea210842b0,0x84c1095b10846108,0x4211842308441084,0x21084200a41fe263,0x4c1084c1080e109,0x82158421284c1318,0x3b8982b0982b08cc,0x6240e13042130401,0x3043089425404280,0xc62d6c63ecc738ac,0x60eecb32cc57596e,0x5961639596056b17,0xd8aead6aeb0360f5]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x2000,0x3228030100000802,0xc040fe3e81485c,0x47b0016d01956230,0xe010902210a59c0,0x459c0a59d4276631,0x8c6330c8318c6331,0x8835a8683026e1b0,0x65c56d0a5318c631,0x986418c631996421,0x6b58cd0604dc360c,0xafada15e0000cef0,0x8023b80038,0x1c0500806000,0x6000ca2295501004,0x560805283fc00000,0x601800200880010,0x200600140200c0,0x300c0010844000aa,0x80ca5748c52aa022,0xaa052a02620000ce,0xf0000038040100c0,0x18007000e0480470,0x301c03494b7aa,0xa022aa022b044201,0x25c6425800010001,0x80600080200c0400,0x60180050088000c,0x300042110002da0,0x32b8462955011550,0x2b0a13110846108c,0x23084210002308c6,0x118425ac44020461,0x1842108801184617,0x4c118443094a118]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x210842108,0x4210842108421084,0xc108c21004412b61,0x400000c8a00c0400,0x20080300c03010,0x200a0110002da0,0x32ac4601c0212044,0x214aa808aa814b3a,0x84ecde318c6330c8,0x31bc41902631b86f,0x60c63316d42db832,0xbaae86188c2308c2,0x1184610842008463,0x784635046118c260,0x96d0204b688c2308,0x461080011ad41188,0xb888c2371ab11046,0x56c42e46a1a86a18,0xc661906378d462c2,0xc64d0abb1933198c,0x4216d20ccb8995db,0x7318c658cde3198,0x6418de378c6f316d,0x40feb5ac6bfaf665,0x8d596ecd45ad636d,0x44132b2658dcd5b4,0x4c69458fcb0f957a,0x7bcb0b26ab8fada9,0x2b1b76b1b76d585,0x7d28b1f961f2af4f,0x796164d571edb510,0x5636ed636edab0af]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x318c631986418,0xde6ac8f318dc37a0,0x63198b5a0dcf1b06,0x5755d0c815ac2158,0x421081a10b82108d,0x6109961dc0a2245c,0x1705c132cc98b826,0x59930694acae2468,0x86710ac290a4068a,0x42b0b68842b70421,0x8021085c1584230,0x843a808712d6212d,0x625bc42e0ac2e0ac,0xd096b5bc0b12de2,0x2144c55657c8b559,0x444a887549525495,0x86bd6d55a4b8f17f,0x55a5c52cf664e4ce,0xaa4a42bb252ceae8,0xe3257d7392e2a92e,0x2a92e2a92e2b8813,0x292e325c47304210,0x8422144210842108,0x4210842130423084,0x508461095b0beb5,0x885b72dcb3076e2d,0xbcb327cb69715b5b,0xbb2daddd9835c78d,0x5afebdf1836adbbe,0x8490842114ae904,0x4208045100221880,0x108220824484210,0x8451144520862120,0x424152511ca410cb,0x7ab245588ac10cc5,0x6d832288642b0434,0x28adab6ac2b7c14a]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x8,0x80010001086e,0x1006450000000020,0x800200a659bb010,0x6001404100642c6,0xadab64009380c8a0,0x80000001004018,0x837800400c00194,0x403800d00845c488,0x401480110ca02402,0x200a5c5426c21084,0x2108c6008426084c,0x1084c11804118426,0x8ca60c42e084c11,0x94262b620205a109,0x200000000010dc0,0x100020002108801,0x808029966ec04400,0xc060c0a020880190,0xb1ab6ad9100e0988,0xce24c0603800000,0x40100c0216d2440,0x6018083524b5a96d,0x680806808229712,0x390d788a02046c08,0x4125c404701125c6,0x430c4210842288a2,0x2904310982120a92,0x88e520865bd59229,0xc456d83210c856d5,0xb5615be08708c230,0x8c21084210802118,0x46308c23098259c0,0x8020423084210002,0x31a8211b8d588461,0x10cc129426c6318c,0x6330c8318d43198b,0x3a10658d635eccb5,0xac6da91e65ad6332,0xb2b1b7665c571109]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x31a862,0x4cd622cd0350c631,0x98c42163378cc612,0xe842be26995f0a4c,0xafabe1d600010030,0x4e9004800c0301,0x70144480880200,0x4c8144601c021350,0x55c8801942580813,0x81409a84ec403080,0x84201800010e0,0x84011802308400,0x1c0900000100410,0xc08875800800004,0xf880600100029000,0x1167000403080027,0x4001084030140008,0x4210080000041130,0x9b10000108405b,0x40040000435e0000,0x610800001c06bc0,0x29670014401167,0x35e226210899108,0x42308c2110025b56,0xd24442308cb6d04b,0x688825b4425b4461,0x30422004b6ada248,0x88030ac26130042b,0x6216d00006778000,0x1c020080600c070,0x340933a02380e000,0xd2535e2380812808,0xac110804971908e9,0x844108c812e4911,0x4442888242038908,0xc2414b891505748a,0x8120462284912a45,0x42046bc8a8588a59,0xc8a81150801ea177]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0xc632c6631b96458c,0x6f318f3608d318c5,0x3996773161b21c51,0xace28f0370de318a,0x5318cc320c658cd6,0x5fcd8378c66310b3,0xf3c6c195db06188c,0x2118461184432ba5,0x2884610ac2208c23,0x84260004e88c210,0x8c0070461104a108,0x2000040006018002,0x80300c03228070,0x14af808802006020,0x210880016d0195,0xc2314b3808b38158,0x50a0084211842608,0x46038426307710ac,0x2132c2509822844a,0x1304213046011d02,0x8c43489425404244,0x21084210843a8842,0x1084610842118423,0x1042108521084230,0x520cd1084508842,0x608c2308460084b6,0x88565b5ab1184b6a,0xdb48895b12da2158,0x461304c101af2544,0xb6898adaba212dbc,0xf098ade15b59d5b0,0x5443660300c8a000,0x80380a57c0440100,0x26c0655898020000,0x10840180e0109022,0x10ac009802b0a11d]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x4,0x2115a210982308c2,0x1180212da2108561,0x184b6895b12da210,0x8c2609820096d12d,0xa262b6ae884b6f3c,0x262b7856d6756c1b,0x10c580c030000400,0x802804400083500,0x602e6032ac4c0100,0x84200c0700848,0x1108029730117302,0xb0a13b318d431a86,0xb1a06318c6631085,0x8cde331839a0cb6b,0x12659d8932beaf87,0x8000400c002aa40,0x1200300c00200040,0x14022000400c0554,0xa2300e010902200,0x652aa022aa05032a,0x13b0000645006020,0x1004018060191,0x40380a5c40440100,0x5b4065588c038042,0x4088429670116702,0x96750a2884255442,0x108c2308440096d1,0x96d108c23084410,0x84c118461088212d,0xab68aa2200c2b098,0x4c010ad88514c631,0x8c6e190633126631,0xe681bc632da559a0,0x66591a55e1c0be00,0x64500600000200,0x88b00c0400c8a01c,0x52e202200647806,0x2005480ca5748c0,0x3804240880194b38,0x81680ca59d5817c]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x18c6318d,0xc320c631bc661a06,0xf18cb69666819864,0x1bd0e05a00003228,0x300000100445806,0x200602000401402,0x20060180602aa032,0x95d2300e01090220,0x652aa022aa03296,0x75605b4c632c6631,0xb96458c6378cc58c,0xd8318cb599677316,0x1321c3cacebff037,0x46108c62c446118,0xc5788c210840108c,0x611842b0882308c2,0x3098260102308c23,0x982601005544611,0x4a10a788c211846,0x1184432be5888461,0x184610ac2208c230,0x8c23084200046108,0x4c00155118441284,0x244230846108c221,0x95d2bc4230846108,0x44118461084c008c,0x2308423001c11844,0x1284208210846109,0x821180e1098c63c4,0x260842132c250982,0x609822b44a130421,0x3046012021ac4a12,0xa021311084210842,0x5ac4210842108461,0x842118423104210,0x84210842300520dc]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0xc00200001004000c,0x20000108400008,0x3500041944018c07,0x140412003295501,0x18052849c0000000,0x180620088003400,0x3b45b80d26740403,0x8000180c2288064b,0x402300692baa600c,0x69484b00e0000000,0xc031004001ce2dc,0x480400000300c,0x451012d008c0495d,0x5300634a42120000,0xc03000001004b000,0x8001c05008031806,0x180e01890230900,0x191e038042408052,0xce02014a13100000,0x601880220002,0xd4004000e0195b01,0xc03116f201,0x5b554040195b5755,0xb6130042b6ad8a29,0xbc632c66b1b06f18,0xaf318cc320c63318,0x8373c6c195db05a1,0x8b1318af318d632b,0xa633126631934198,0x93198c42e6b6b126,0x59ccaed838400019,0x140180000080222c,0x2006401c052ba0,0x200c8f00c0300b50,0x194ae91807008481,0x652ce02014a14a]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x84000002000,0xbd1000002de0102c,0x20180000000d35e0,0x1016b00046008c01,0x19af6bc0459c4456,0xc04708166bdaf168,0x4200000017a00,0xbb00082100c200,0x1af0000230046008,0xcb788422115b201a,0xf104008400000200,0x5d880205840308,0xd78040b00023004,0x60034d7b5e022ce2,0x22b60238405adaf6,0xbc4d842118421184,0x610840108c210846,0x1084410846308463,0x7842e2dad582c622,0xb2210983020165bd,0x6f13600000000060,0x18802200055400d2,0xaa5c80d267404068,0x180b6914402ce,0x45b40692bb25b406,0x34a4b88a28340000,0x1806200800697,0x12e4000481a20000,0x18062288022da09,0x2bb25ac0634a4b88,0x8c00000010040004,0x100001808020002,0x1080301ce2dc0803,0x81a52e24018ca42b,0xeb2810a554045558,0xa52ce2940000c030,0x1004400c0301,0x2000210880180,0xe716e0301c0d1963,0x52e24601c052be02,0x200642fea5540455,0x58c280ca59d58195]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x4,0x2118461184610842,0x84611846118421,0x882308c2309825b,0x40802ce2308c2609,0x6d020062094a1363,0x18c631986418de31,0x8dc360de3198b6a1,0x67c195d5742a8000,0x840008403080600,0x115b01342058,0x40300000034d7804,0x300023000b889af,0x6bc0459c4a008166,0xbdaf15e000060180,0xd000401340b00c0,0xd0008003446bc9a0,0x39e05540aa996302,0xaaaa972032dee6ad,0xee69155565990716,0xf57c045541c5557f,0x5bdcd5bdcd1cc000,0x60001a02aa02008,0x1800000bb011af,0x20000554c002aa6f,0x2deb7b0163115902,0xde05548ac838b7ad,0xee68ac8842118c21,0x1842301021184230,0x84210882108c6f08,0xc2109590201c1184,0x215959a01862094a,0x12710846108c2308,0x4210042308c61184,0x257c4411846118de,0x1184212ce0403823,0x8c260acb6b12061,0x882528528c6350c6,0x3598861989318d63,0x2ce631acd5b1caaa,0xdbe62b2aaab360d2]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x4201800011c20,0xc1101401018201,0x8002004073c40300,0xe0008022e602384,0x5cc02510022104d,0x8421084210b40b01,0x82308c23084af888,0x2308c23084210002,0x308c260b00618861,0x2942122108c21184,0x6108420084610971,0x110461184212ce04,0x382308c260acb6b,0x120e2ce412942300,0x1080000040017e20,0x35e0102c20180003,0x5e0101cf00046008,0xc0069af6bc0459c4,0x456c047080b9b5ed,0x78a5000001b40068,0x80d1159000c30000,0x6d780aa8080d1159,0x3000000842001a0,0x28806188052b0244,0x420180020006,0x2800618000208403,0x80400806001c001,0x840004a108440f5,0x18a0d00c3000000,0x10040016701b402f,0x41a22be459c8ac81,0x67000da58c05d808,0x459c8ac817302e20,0x52ba4030c40294b3,0x8c0983a5574aae95,0xfd2b3a59f4cf97fa,0x57d675656773d552,0xe55557dbb5674b0f,0x9595555f57d99127]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x2108c230842108,0x52108c23084b6884,0xc1096d0284b688c2,0x5b4de11a4b6b3a25,0xb44b7adaa12dab6b,0x3229296792da25b4,0x5dc42108c9108421,0x8421095b1084020,0x81e18c630c96598a,0xfb18ca596db31897,0x2ceb698ec57d936e,0xd6d6658afaceafd9,0x930fa10842108d21,0x842308421084210,0x8c21184200842108,0x42108c250841ae21,0x842108c23085210,0x96d108cb6f84612d,0xab698e29096d1084,0x6118425b40a12da2,0x62b6b6a84b6f3c26,0x495d51a425b45dc4,0x210842108429084b,0x6ada638842108d21,0x8421084b580425b,0x44c56d6d5096d132,0x4aeaa425b44b0001,0x806000047080000,0x62880a0080c000,0x1a100c0038002100,0x47080b9880600080,0x1016b00944008841,0x4a00840300002384,0xc31000203040,0x308040080c100c00,0x38002008b9808e10,0x16b009440088412c]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x1210a5214a4,0xa1095b90a4a14982,0x51a4a90842091949,0x6f56d5b92b7256d9,0x232b7256d5b5755b,0x92e2adc95b6496d5,0x6e4b8adee6adeadb,0x3ab7995f58d6f5b6,0x4adb07256d9d60db,0xb9195b92e2adb3aa,0xdadaadadab68fcaa,0x4212b6ad997252b7,0x25084adab6292852,0x609469295b1082e4,0xcd574cb575835758,0x3575835759d5c583,0x575835759360d717,0x3d836ed5f60dbb57,0xd835c5836ed8360d,0xab6ac5524a908523,0x2b729484a52a4ae8,0x94a5be425084a62a,0x421082d24214a4a9,0x84292df21494293,0x14ac495210841222,0x1084211842108423,0x2442108421084230,0x84612b6210804108,0x30c4210852108461,0x842130421084210,0x8c214842110420aa]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x8c2308c21084210,0x8021184611846130,0x580204611846108c,0x2100061184433042,0x208ca508c18c6318,0xcc320c6f1bc63330,0x872d6b1995958dbb,0x5acd832c6afabe1a,0x4a5284251a4a52a5,0x25495d1294a52bb2,0x949429308a849525,0x84a6114e7a94250,0x8421095284251a4a,0x9284a92842531529,0x488a80a4c22a1222,0x9675284a10841aea,0xdc9421494212de21,0x23294a1094694a4,0xa919a25494212984,0x539f29488a80a4c2,0x2a12229675284a10,0x841f4a9084b7c94b,0x7ab6b7996256e4a1,0x9cf56d5b1494293,0x4a3494ad88420e1,0x56d5210a4656e4a5,0x2a4ae884a1095b90,0x9461484a908420b4]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0xc0310044000e001c,0x38069008e00000,0x300c451006968046,0xd25754c018d290,0x9101c00000001806,0x20088001ce614000,0x1c033a402000001,0x80c2288003806752,0x5a011803495d5300,0x634a429400000000,0xc0310044000e719,0xe00000e01a407100,0xc03114404b40,0x2300692baa600c69,0x4849c0e00000000c,0x310044000e55585,0x1da2dc069399d3,0x3c00000c06114403,0x25a011803495d530,0x634a428aa529835,0x2b729594c92a4aca,0x94b8aa4a92e2a649,0x5254952b29925555,0x252e325c55b56d6d,0x52ab257d4b3b1635,0x2aab5c97190c3294,0xa60d4adca4651a4a,0x9294b8aa4a92e2a3,0x4952549523299254,0x9525c55b56d6d549,0x5d52ceca29555ae4,0xb8c8564000380000,0x1c03480401800000,0x60208a22000d000,0x60188a5748804973,0x11803495f530063,0x4a42620001c00000,0x20088001c00000e,0x480400000019045,0x1000019d492b6460,0xd25754031a5211d]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0xd01c001004d0000,0x680e001c4910165,0x6d5501180b2b6cec,0x971059cadb3b2059,0xcb1ab6ad89b00000,0x6800338802600070,0xcea1004000,0x114404b402301,0x2500c69483d40e03,0x8000000601880200,0x1a03a4ce81c4c01c,0xc0311440325a,0x118092baa600c69,0x484600e0380e0000,0x10040034070340,0x3389852e24c01c00,0x67508a201925c,0x4046024aea80634a,0x4262e72abad399dd,0x61dad69d4c2e3873,0x9ece972aaab2ddb9,0x9d6ed7172c6b1b3a,0xce87d00000000030,0xc40110003800d00,0xed30a0348040380,0x180c2288064b40,0x2300692baa600c69,0x484c6525bd5b56f9,0x2b2b7256e4adb9b2,0x56e4adf25656e5a5,0x6e4b8ab725c55b67,0x56f56d9d5bd6f5b6,0x4acab6c1c971b326,0xadb3ac1b772b4959,0x5ad5b6755b56d5b6,0x747d000000000180,0x620088001c00000e,0x1a4ce8080700003,0x18451012d008c01,0xa4aea98031a52122]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0x400000,0x2000d1100080000b,0x780405c400000001,0xe10006008cad8,0x80ac004032880268,0x4032b7213b000400,0x344004000e00,0x82008000000e100,0x6008cad884202b0,0x510800f00000e01,0x8000380a011c0600,0xc070000010847018,0xd00c0300ca57c96,0x52e6022e606114ac,0x91c06295952b229e,0x1c041004,0x7000070000701045,0x100c0681a03b45b8,0x1126754063a4aa80,0x8c0324afa9590311,0x290a500000000030,0xc40110003800001,0xc034804038000180,0xc2288064b4023006,0x92baa600c6948474,0x380e000002008,0xe0300e0380000104,0x511c060340d2aada,0xc99d52e325540455,0x58cc819257d40621,0x7f92e325c45a0000,0x18062008003,0x9c00000e01a40200,0x1806228809680,0x46024aea98031a52,0x10e0000000006018,0x802200003800700c,0x5b492202cb7aaa0,0x2300606b45b80cad,0xb3a0200ce58d5b67,0x64b680c656d5b168]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x31,0x8c63d8b5b2cc7318,0x6ab2ccb315d6596b,0xb2c2c58d595958f5,0xad8f62bab5abab2d,0x8424421184260842,0x1080213186a884c1,0x84a1096b12a0210,0x84c1188e80982509,0x48107f8842608426,0x8c21080212d6210,0x8561084ad8842808,0x4ac884afadeafad6,0x260c4c56d5d10983,0x1315bc2b6ada042b,0xc00200841a60301c,0x52be02200645000,0x180800084220060,0x1808038042608801,0x80e0194af918a564,0x45640652b2a80b9,0x100021069800e02,0x8082400600006020,0x21080018060380,0x4260800380652be4,0x600c652b202014a1,0x3b02000400000008,0x2000842ca0000c8,0xa01c021304800c00,0x190070084c120003,0x80a57c803194b380,0x805285280841a604,0x100000002008002,0x6400d10214af93,0x1914038042609,0x180e0295d200c8,0x52ce02014a14a000,0x645006018000100,0x401806018060000a,0x11004016d019562,0x300b680846110852,0xce022ce052cea140]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0x21098,0x2118462b64511502,0x2098564d92314b89,0x14af91582230c391,0x90354905114e22a0,0x45cf0e7a9712614a,0xe934c6254b391582,0x2e6ac62895407088,0x8213042308c56c8a,0x22884c2165213046,0x228a5c48a2615022,0x8c81aa46288a711,0x44c297122d6a5749,0xa62c644314b39144,0x561432a441104c10,0x8456c8a22884c2b2,0x6c910ad9ae442a04,0xc108c51144511735,0x2e2452ba4d110c56,0x8a22b0a14521098,0x210c432b64511442,0x61593648652e2452,0xbe4513043118a228,0x8a22e6a5c48652ba,0x4d3284431582288a,0xc2a02c64c1098210,0xc432b64511442616,0x73648a5c48a2614a,0xf908623144511445,0x2e243295d2699422,0x18ac114456142a8a,0xd88440024a56d6f3,0x5c4b7a96f5c40b7a,0xb6a56d711496b910,0x4935eadb9ead905,0x852b6b8804656d5b,0x12daad915b5624ad,0xab4456c9a9117356,0xd5ba2643c0adab62,0x1100056daf35d6f5,0x2deb8815b5bd4292,0xd622008456d5b209,0x6b52b6b8804656d5,0xb12d6a12b6452b6a,0xd108456c5dc4c130,0x4610982108420084,0xc61aa260ac260ac2,0x6295d1304c130561,0x84c540421098231,0x10c1304a1290214a]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0xe00000001,0xc020080038000208,0xa201c0000083524a,0x30cd797602008a5,0x64900325210e0200,0xc03000401000,0x420db001c0501048,0xc0300c04008420,0xe0194af9180319,0x5a0100a509880000,0xc0300040110030,0x10836c060380a57c,0x4400c8a00c04010,0x210880180e0194b,0x8918ad009a0194b3,0xaa02bc0400000180,0x6000802000842ca0,0x20064500e028082,0x4006018060200421,0x700ca57c8c018,0xcad008052853c080,0x2000000002008002,0x106d810a42beb281,0x480100018080108,0x40180e0295d200c6,0x5680402942620000,0x300c0010044000,0x841b60301c052be0,0x2010030180400842,0xc0700ca5748c01,0x8cad008032942800,0x4000001806000802,0x841b600380a02,0x90000c030100210,0x800380652ba4600c,0x65680402942584c1,0x982118462b64511,0x44261673648a5c48,0xa2614af9104640d5,0x231445388a2614b8,0x916b52ba4d316322,0x18a59c8a22b0a181]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x10000008020002,0x8000108a010042,0x1650380424090018,0x8021007014af900,0x6301c05549026959,0x61406429670100a5,0xbe08c2118461184,0x432cecc8846108c2,0x1084220842308c21,0x800e08c2108ccf0,0x1861184412842442,0x108c213042108460,0x84c631e21304210,0x9961284c1304c11b,0xa254042109823110,0xc1304a1290213110,0x846108c230842100,0x4230846118421088,0x21184212ce040382,0x608c6f0982b2dac4,0x838b5916d1288276,0x6318c63318841bc6,0xb2fec82286359904,0x2aeb6b3e6c195db0,0x5f084210842308c2,0x1000230846378461,0x2d62208c21184611,0x842201c23088c10a,0xc231102348424421,0x842308461184200,0x8461084611846108,0x8211842308c21000,0x26304c1100812d62,0x313007116b109b01,0xc000000038082008,0xc00680e0208a,0x20180d000e020d26,0x75406196f2f40401,0x20a564900225213b]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0x108,0x84030806001c,0x20000115b01342,0x2e2200000008007,0x46001c256c4052,0x22ce20180ac00,0x4032b72177020080,0x2000300c00100440,0xc03228062280701,0x481304441570190,0xc380c04000421100,0x301c03295d231580,0x1167019585406190,0x842155d435042114,0x76a18821cf716eaa,0xabeddab28a515f66,0x5555650afabe1ea0,0xc030155068002,0x9a058060680e02,0xd115b2680e781,0xcaab0a0554cb181c,0xaa96e032dee6adeb,0x6adeaaabeb281552,0x2aaacb320e23cb7a,0xaaafb32022aa0e21,0x7f5bdcd5bd9d2354,0x211445155d435055,0xd144510abbb50c41,0x57439ee37d5558d5,0xf6ed5964d5f66555,0x5659942feafb32af,0xb3e29e842288a2ab,0xa86a0aba288a2157,0x76a1882ae873dc67,0xaaab1abeddab2c9a,0xbeccaaaacb3285fd,0x5f6655f67c53c000,0x1806000002008801,0x8060180000084220,0x6038083501a0194,0xb8916d5200443165,0x19402380c52cea5,0x9c5500001800001c,0x2008001800001c0,0x228800010600106a,0x49406196f5540460,0x2405549003252122]) = true := by decide +kernel
theorem c304 : R 304 8 (p64 [0x10842108,0x4207150158561084,0x23084c0285c12d62,0xe099664c5c15950b,0x95f1095f1495f14,0x95f94a4af8a2884a,0x92b7212b725015b5,0x6dcf5bc52171425a,0xd6f5bc464adeb799,0x625bd6f5bd5b92a4,0xa56e4aeab6a59d6f,0x5bd7756d6f56d6f9,0xec6545610ac2b084,0x21084010b8210996,0x109963541a52b22e,0x96b1704cb31e2e0,0x99663d4acae225c4,0x42b0a4292e2290ac,0x2da0401004000000,0x80200080200e068,0x902609002000401c,0x213048000052ba4,0x18ca59c04029425,0x884210aaea1a8210,0x876a18821caaabed,0xdab28a515f665555,0x650afabe1b800000,0x680aa808020000,0xe0115b200005,0x54005556f5bc1632,0xdeaa815522b205bd,0x5502aa45641c5bd6,0xf159038000000030,0xc401100039c6f80,0x90080000060308,0xa2025a011803495d,0x5300634a42260401,0x40000000802000,0x8019007010481304,0x8010001914038042,0x60900180e0295d20,0xc652ce02014a145]) = true := by decide +kernel
theorem c312 : R 312 8 (p64 [0x7,0x80200000000e01,0x1440000800112501,0x865bd55011809015,0x5240129082084210,0x84210380608c2308,0x46108c210002308c,0x658c461184c1580c,0x308c22198cb884af,0x888234a426c0300c,0x10040300b,0x68106f01c6f00d25,0xac06239000200041,0x144701cade804d31,0x9f0495d011c04497,0x190af0000300c000,0x1c041004000c0300,0x1a03808228806034,0xd1bc0768b7020d4,0x933aab01865bd550,0x118092be05549003,0x10bfca430c000000,0x2aa401000000007,0x8a2000000106a4,0x9406196f55404010,0xaa920064a420800,0xd01c0300c401,0x681a03806018,0x92202cb7aaa02300,0xadb3a055498019cb,0x1ab6cecac03195b5,0x6c53c00018060000,0x200880180602000,0x4000421100301ce2,0xdc0e068cb1a97122,0xce042aab2814857d,0x6502955011556332,0x3296752ce32aa50,0x84ab295257482559,0x520288ac288a73c4,0xab294aec95b91158,0x911585495d229679,0xa44131523344a52,0x88a52eea52950181]) = true := by decide +kernel
theorem c320 : R 320 8 (p64 [0xe000,0x1c041004001c,0x3034822880639cf,0x680070106a499d5,0x1866bcbf0100482,0x9592400c439f290a,0x7810040000000040,0x1000d20db0215a57,0xd990209002000303,0x48210805cc1a0297,0x1201865680402942,0x6c441104c108456c,0x8a23944261593648,0x856ce52215026090,0x23144561ca22e787,0x3d4b8914ae934443,0x14b3914456142d00,0x420e302008000000,0x1004400c040108a0,0xe10214af9300021,0xab81c0213044416,0x50380a5c4803214b,0x3808b380ca59d4b3,0x8c30100000080200,0x200800211403804,0x240900180e029712,0xc60380aa9204d2,0xb2c280c873d4b380,0x80528514000380e0,0xe020802000e03,0x8000380822880603,0x4aab5726754b8818,0xe92aa02301257d4a,0xc81885fe5214a020,0x802000000040100,0x401007010481304,0x801000200e010982,0x4000028803194b38,0x805284890842155,0xd43504210ed43104,0x395557d594528afb,0x32aaab2857d5f0d2]) = true := by decide +kernel
theorem c328 : R 328 8 (p64 [0x40008000e,0xd200900010003804,0x260804000842ae07,0x845570c2920030,0x1c051006328c3010,0xa509d8000000020,0x38004115b20,0x40300007015b208,0x2b62100802003,0x8400400080010000,0x1000290001167000,0x7780003b4000080,0x10840080601082,0x284200899104260,0x8422b64511ca2130,0x859484c110ad9d64,0x5408481144561c45,0x130a2295d2688862,0x9672288ac2851408,0x40008000e7200900,0x100301c02130401,0x90e7810042157038,0x1a2408aae1852400,0x641d207014669006,0x328c10100a50bb80,0x34aa90040000,0x60000e0208ad900e,0x78155001c042de65,0xade0b196f5540401,0x200554900216f5bc,0x5141a42ca0403485,0x941a5695f5941a26,0x9596640801ce0000,0x1a55480200003000,0x42100e7834052ba4,0x30cade80402942d,0xa040100d21650680,0xaa83445640800000,0x15a71000030002,0x11c402aa0d014ae9,0xc32b402014a131]) = true := by decide +kernel
theorem c336 : R 336 8 (p64 [0xad8844000,0x1252b6b79ca25bd4,0xb7ae2056d6f5555b,0x52b6b88a478c8802,0x124d7ab6e7ab6416,0x14adae2056f4adab,0x625b55b22b6ac495,0xb5688ad934ad9173,0x56d5ba2644102108,0xc213042108460084,0xc61aa2158426584a,0x1304788950108426,0x8c47404c1284a40,0x844c004010838c06,0x380a5c404400c8a,0x301000108440,0xc03010070084c11,0x301c03295f22b2,0xa564045640652b2a,0x5645f00000000100,0x7088004000042de,0x101710000000040,0x38000180032b620,0x2b00100ca2009a10,0xcadc85000800000,0xad0080020000,0x680aa808ac800000,0x847100002880619,0x5a0100a507f83400,0x681a56804d2b2cc8,0x76800030155010,0x403000000842001,0xa028806195bd0080,0x5284740000040300,0x4c0007780076800,0x4108061008010000,0x1284210032000400,0x8000ef200900010,0x401004200e06890,0x2609002000301c02,0x13040180e0295d20,0xc6518a02014a14a]) = true := by decide +kernel
theorem c344 : R 344 8 (p64 [0x4210842,0x118461088012da21,0x846118422096d10,0x846118422096d12d,0xa223002b08c4400d,0x21093ab621100004,0x94adab6b79d62501,0x5b56d4adae2291ba,0x20109252b6b8ab64,0x1614adae2056f4ad,0xab625b55b22b6ac4,0x95b5688ad934ad91,0x7356d5ba2643ac00,0x100020060200a01,0x1003000030100010,0x84400c0300c07008,0x4c1100301c03295f,0x22b2a5cc045cc065,0x2b2a56458c42118d,0x4118421184637842,0x846118d4118c74,0x88c26088b3884611,0x8463099711898020,0x461184c1000e1305,0xc22ce0d117310c58,0x80600098100,0x73880a0080c100c,0x100206c2200000,0x1004a100022103d4,0x4210842118461088,0x12da21196df08c2,0x5b44412da212da23,0x9821100e12da223,0x2b08c4400d2109,0xd8000000c0300040,0x110002106d80c070,0x14b88080400c0601,0x21080301c03295,0xd2300632b40200ca,0x50a01084c1086219,0x5b2288a2130ac9b2,0x4329712295f22898,0x2188c51144511735,0x2e243295d2699422,0x18ac114456150163]) = true := by decide +kernel
theorem c352 : R 352 8 (p64 [0x80400,0x7a81405000a008,0x4476c90c91c321ee,0x40dd4bc91770c300,0x7a80005108002a,0xa052be0260005540,0xa57c04700802016b,0x65d7d59db359db35,0x9c355c57959d7714,0x108421084200842,0xb08421300410b8a2,0x2b2ac29555f57182,0x5552e5555e5553cd,0x7165c4381a000000,0x4011c06034b39,0xe600000050344d2b,0x2000004211c06001,0xc5116723904d2daa,0xc296713600000018,0x1004701805540,0x5540a5c404d019a,0x5840070004211c07,0x1c3288b391c826,0x96d5614b38a28842,0x31a8230842308c6f,0x840108c2308c211,0x84611844108c2308,0xc612d6231300408c,0x230982001c260b84,0x59c1a22d62177000,0x100c0011591000,0x1de20280203000,0x1000010806000801,0x16b009420004420,0x848000100c001302,0x768800101820,0x1840200406080000,0x4012840008840eb]) = true := by decide +kernel
theorem c360 : R 360 8 (p64 [0x842108421,0x95b1084ad884210,0x95b02b605f416580,0xbd01fa05e40e0ade,0xcb87800000000200,0xfd1000001f60000,0x80001af008160000,0xd7800022ce222b60,0x23840b2df2113108,0x421096f1084b7884,0x262b605f40f580bb,0x1f605e410fb5ecb,0x86680000000e0680,0x401340000000680a,0xd809a0000e000c65,0xbd6f26984c00c456,0xd6b2200656f80e09,0x6080001000101800,0x1ea0001442080002,0x80a0088be922124d,0xa470481fa97922ee,0x1f4000800200003d,0x4000280400000500,0xa0088be91d3251a,0x484481ea97922ee1,0xe00000040000a000,0xf50000a210405ac0,0xa0088be926d21f24,0x70481da97922ee1e,0x3800728982034,0x3d4000280400340,0x52ba4238040101c5,0x657da36a35661156,0x43957e3956577131]) = true := by decide +kernel
theorem c368 : R 368 8 (p64 [0x1070,0x6808280000008020,0xb383403f41a22b,0xe459c8ac818b3b8a,0x2cfa01f6021167,0x22b206000a22ce47,0x208b3815850be207,0xa5574aae95fd2b3a,0x59f4cfa03a57d675,0x6567715555555f56,0x5995658559559665,0x5557d9957c4c4000,0xd01550100440,0x7d808d791,0x1550015532de,0xb7b9a4d208ac80cb,0x7815522b2032deb7,0xe055084228842484,0x4010f52109092940,0x22b2a011590114be,0xa9b351fea10e51ca,0x97752ee212210842,0x1084000856158421,0x8c220042201cbeb,0x9b37367aa45d9bac,0xfd1873318ca32ccb,0x31cc630ec5cd9664,0x1965aecd5b1c85ad,0x8acaaaacac360d70,0x7000e201c4c0,0x1807000000140238,0x2d660680422d6,0x440180028847308e,0x2ac0b08e8000700,0x802380c02ce,0x680a57c0476199,0x30007181a0108b3,0x91c8030005108e61,0x1c0b2b167141614f]) = true := by decide +kernel
theorem c376 : R 376 8 (p64 [0x380000004011c060,0x1670034052e2023b,0xcc800e303402116,0x7239000288459d84,0x702cac59c5058500,0x40010405ac003d40,0xa0100a001401088e,0xd92ad251a442c827,0xa97922ee1c221084,0x2108421084210002,0x108001100be82110,0x43e0314083817922,0xee1b821084210840,0x10842b0840e00405,0xf40e182cb0186041,0x40bc91770cd10842,0x1084210840108561,0x8561080202d6011,0xbe81b302120304,0x81817922ee1fe21,0x8421084212de210,0x85c5bc421084c5bc,0xad817d036602fc0,0x8081790366d7b2e2,0x800001a00344068,0x8ac81804140001b4,0x554040688ac8180,0x421000028982,0x3904d014a11d0000,0x47080041c00,0x4140200000200040,0x80c000002100470,0x80aa900000884104]) = true := by decide +kernel
theorem c384 : R 384 8 (p64 [0x400000044c0a028,0x1088ed92192386,0x445482ea97922ee1,0x720001130000a210,0xd014af8098001c,0x5008020080b32eb,0xeacf67aced9ace2d,0xae2bcacebb891084,0x210842110021096b,0x10b8226842108446,0x56112c200b0bea,0xe6d1ae688ae6e1ae,0x62ce179127000003,0xc001c40388e70,0x1c0059600680a011,0xce06800d00843dc8,0xe4000a2115562c60,0x611c0b2b1663c161,0x54100041016b0034,0x1402000050140,0x1088ed92ad251a48,0x4482ba97922ee1d6,0x210842108440096b,0x1096b11302108422,0x3002b0896100585f,0x57368d7343d73c85,0x7314f0bc89100000,0x1980030007100e23,0x9c042400d0147f80,0x8ec32e0d001a0108,0x8591c80014422cec,0x4340c23816562ce2,0x82c2bc0000000198,0x101a23ac055400,0xd014af808e030000,0x842380c0200a21,0x1cc238165601611d]) = true := by decide +kernel
theorem c392 : R 392 8 (p64 [0x400080600,0x3400000002802111,0xdb255a4bfc92d906,0xb52f245dc3204214,0x8002014e5014adaa,0x48b81525740a92be,0xa56c041232422a0a,0x288a2285c200129,0x2958502ca5614440,0xa78800100c002260,0x5008050002111db2,0x55a4bfc88c906952,0xf245dc3348422884,0x9008898884212125,0x2804728045548020,0x88452faa6cd48ba8,0x679472ab754bb889,0x8800010001018002,0x2600014420800028,0x222fa4884936925,0xb20caa5e48bb8780,0x20000002260001,0x4020000028001117,0xd23a64b3c92d9063,0x52f245dc38400000,0x8000140022600014,0x4208060088be926d,0x259e496c830a9792,0x2ee1c200000e511c,0x4068089800050080,0x380a21004010165,0x657db3ea35665b56,0x45f57f335657711d]) = true := by decide +kernel
theorem c400 : R 400 8 (p64 [0x11525114a,0x2295b56d445116f5,0xf5b38256f32d6f8e,0x56f92d6f62d6f5dc,0x3854402a4a501445,0x108a9100a22dea02,0xde25294ac280c0aa,0x1044012440100a5,0x10125f6504ca0d5b,0xcc9953b292e5a585,0xc90842494a228842,0x488a231445554ada,0x144d295922959919,0x4ac91ccbafab8c12,0xb898eceaf2b8a36b,0x8e96294421140520,0x4424880110c42109,0x2528805204460002,0x110002088201081b,0x84210842494a2290,0x4611672499d22967,0x5c51b2290432cf42,0x1244511735208c52,0xb6c52ce45209a52c,0xf234a0b6a9ca82ce,0x2f84210842494a22,0x88459d6746c84248,0x8a21884911445cd4,0x452b6c52ce45134a,0x59e469416d52a0b3,0x89b0852000805394,0x5295b501405014a,0xd808245484541405,0x114450b840025252,0xb0a0594ac2888127]) = true := by decide +kernel
theorem c408 : R 408 8 (p64 [0x2000000c00008022,0x6021090810aaac,0xaa42e28f80004000,0x4211003001c32884,0x4215a0134c561501,0x402108c1908b5915,0xb9288a8110459c84,0x2288a229672208b3,0x914452aa45408852,0xb7c5ad445cd4b3aa,0xaa59d5b56f0b6a95,0x959d9b5406680002,0xa01100300,0x30000210880180,0x842200600386,0x5108842973011736,0x2b0a809388423084,0x6108421004230842,0x1084220842108420,0x2006108c610ac040,0xc230886629421c0,0x10001800010040,0x100000005008800,0x1084800c0070,0xca2110852b64600c,0xac2844c425100262,0x80a5494050152110,0x826280402a4b8914,0xa032e452b0a52b0a,0x2203c04212880131,0x4054a4a923a05495,0xf52a422104c50080,0x549712294065c8a5,0x614a561444089908,0x4210845100441084,0x82a4a011ca011c02,0x114bea9b3523aa33,0x5778e54c5a9770ff]) = true := by decide +kernel
theorem c416 : R 416 8 (p64 [0x60000401100301,0x200002804400c,0x20002108801800,0xe19442210ad009a6,0x2b0a809380003000,0x802380c001c0,0x200041144701800,0x68c0700d2511c85b,0xd5501155633325c4,0x470188a497192e2,0x2bca5297152deadc,0x9525495d5414a5c6,0x4a92b5252cf25755,0x92deb5ad7252cf2,0x5c5525c55592e2b7,0xc9715bd6f57d6d92,0xbeb8b3325764afc9,0x5d5c59f1d1000000,0x180001004400c040,0x80000a5c404400,0xc000004211003001,0xc328844215a0134c,0x5615012c00000018,0x1004400c04000,0x1402200600000,0x2108801800e19442,0x210ad009a62b0a80,0x8e81000000600004,0x100042121000000,0x2804800c00000421,0x18ca2110032b,0x402698a540474080,0x300002008801,0x80842ca000000500,0x8882ae0300000108,0x4400c0070ca21108,0x56804d3006561501,0x4a00000018000100,0x4400c04211f00000,0x2804400c0000042,0x11003001c3288442,0x15a0134c5615012c]) = true := by decide +kernel
theorem c424 : R 424 8 (p64 [0x40100,0x4000000080200080,0x200e0209022ce480,0xc8a000800084240,0x60016d510884296,0x70116762b0a14542,0x1085574b8ea08421,0x5776a0b3c11472aa,0xdaae2b3c18559571,0x3cd555659966d716,0x6571118108421084,0x2109501084210840,0x12a0210ac2102105,0x104ac880acd94400,0x8120f02108c19084,0x56e4a22904311672,0x108a2288a59c8621,0x144511482214adf1,0x445cd4b3aaaa59d5,0xb56f0b6ab0b3a982,0xc60001c000000200,0x8e03000700000208,0xa2380c0034aac944,0x7624aa808aab1999,0x2e2a0311492e325c,0x44ec000000600004,0x110030100020007,0x140220064500040,0x4211003001c328,0x844215a0134c5615,0x136108421084205,0x8061084610971110,0x46108c2108400084,0x630840400c230886,0x62941fe000100000,0x20088018004000,0x800084220060016b,0x55544222007016b5,0x2e24220064514aa8,0x8aab14aca959159]) = true := by decide +kernel
theorem c432 : R 432 8 (p64 [0x1004400c042,0xa01100300,0x1084400c00714,0x42210ad009a62b0a,0x808c000070000038,0x820080001c0001c,0x411440301a5564a,0x23b12554045558b1,0x824afa95923a0ab8,0x1125c64294210842,0x108401084c108423,0x82159445704ac1,0x1cbeba09716eaaaf,0x2e48d7162c3fc080,0x40110030,0x10848c000000a011,0x1000000210880180,0xe28844215a0134c,0x561501220000e000,0x70104010000380,0x3808228806034a,0xac9447616592aa02,0x2aac58e4b8a96723,0xa0abc97190a28000,0x70104011c06,0xe0000e0208a23,0x80c00352511d8596,0x4aa808aab19992e2,0xa59e4b8c97113b00,0x4001a20090018,0x80000001004800c,0x42100007144,0x2210ad009a62941f,0xe040100000000100,0x4400c0401007010a,0x5c40822200020002,0x108801800e288442,0x15a0134c56150131]) = true := by decide +kernel
theorem c440 : R 440 8 (p64 [0x56c02149401000,0x412b6ad808adab22,0x56d5b56c0ad93805,0xbddb6bf8b5bcd75b,0xd275bd795bdc15be,0x5914056d5b200125,0x2b6d7a4e256d6f52,0xdeb8815b56d6f910,0x42494adabe45015,0xb9015b22b6ac495b,0x5688ad93522395b5,0x6dcd90c080000010,0x500800009a01004,0x10062008c0188e0,0x417d85470357092b,0x6bcc18b0ff1084c,0x108421084a6084c6,0x24a2108581084a67,0x42309831298ae88,0x421194cb0a025114,0xc850424e26098260,0x8421084253042609,0x825744c1584c5315,0xd6044c108c257442,0x1314c57442108465,0x32c2809445321410,0xaf318c62d6cb315d,0x63d8c62bacb315d5,0xdd8b5b2cc58d5f63,0xd7f5ad8162bf8575,0x8f6057bb08c08421,0x84c12d621095b5a,0xc42108425744212b,0x78b8842608461096,0xb5bd6b5544b5898a,0xdabead896b1315b5,0x7d5b56dcd10be000,0x19040111c,0x2000d014ce80800,0x210803290023,0x69288c019400ff]) = true := by decide +kernel
theorem c448 : R 448 8 (p64 [0x10a020800,0x6804800800200821,0x8c01880200c444c,0x105f6151c12dc0ee,0xbbc73062c4614022,0xb722024a20044011,0x440497d95bb26cd5,0xb1d64bcca4b93161,0x9a4410982108ad91,0x44540882610b2908,0x46214b89144c2b10,0x220902288a711502,0x230b2a88a2695072,0x96722b0472b18615,0x5018122088260842,0x2b645114422b2442,0xb693910ac4165260,0x848288a228885114,0x4d2a0e5608ac1158,0xc284d81a0000002b,0x6020000700082008,0x20080e115901300,0xe13405657d59e095,0x64d95652b5dd7956,0x58b13626084c1084,0x56c8a229043130b3,0xa5642130a5c48a26,0x15857c8451144520,0x8851144d2a0e5608,0xac10cac614c15421,0x982108ad9144520,0x8622b2452e2452be,0x456086c50848288a,0x229044288a2698a8,0x395822b0432b1853,0x529405204a56e44,0x9400a00080211405,0x24edca199252ad8,0xdf25e64e1ca590e6]) = true := by decide +kernel
theorem c456 : R 456 8 (p64 [0x100000,0x80220060210,0x9880003200e02808,0x2220000100210880,0x18005108842b4026,0x80652b2a80a00100,0x80220060,0x210b280003200e02,0x8082220030000400,0x8422006001442210,0xad009a0194acaa02,0x9404010000000010,0x4001004290afaca,0x411105940800100,0x40084200c0028844,0x215a013405614258,0x2108421084010846,0x108c230800108801,0x3044c009c1217d44,0x12836d098aaabcac,0xec58870100000000,0x80220060210988,0x401c050104440,0x2004211003000,0xa2110856804d00ca,0xc2a026c000000300,0x2008801808001c,0x52be02200645000,0x4010021088018003,0x28844215a0134032,0xb0a809b130426084,0x22b6451150220985,0x9d2b2108cc297122,0x8985615f2408a229,0xc454088c2caa2289,0xa541ca59c8ac11ca,0xc618554060442108,0xc2130426084a6384,0xc625a21304257442,0x1298e130424a44a6,0x3842108ca6592f10,0x9151488a6428214a]) = true := by decide +kernel
theorem c464 : R 464 8 (p64 [0x842b084,0x21584c1080215842,0x10ac26084410ad61,0x7040d004261002b0,0x98cf01c05ad736ae,0x565b44c400038000,0x4011c0601c000,0x5008e030005ad,0x6b0680422ce472aa,0x40214422aac2396d,0x55c1652cf663c161,0x5e03800701ca7008,0xec2c20038000000a,0x11c0002c0d00842,0x180028847324e01,0x1c0558161181084c,0x1084210846530426,0x318f109821084cb0,0x94c1084612662531,0x5d108421194cb0a0,0x25114c8504276040,0x20088018,0x4180041a807008,0x4611080180051088,0x801c052be42220ab,0x80ca59c0459c0652,0xb2c66c0c16d00000,0x180001004400c04,0x3000a0110030,0xc00008422006038,0xa2314aa80880315,0x85404880e0000000,0x1c0410040000e003,0x40701045100c0000,0xe0224a2390b79fa0,0x25b602414ac92006,0x23d25c6428a07000,0xe01004001c0,0x1045100e000004,0x3a4a2390d79f6020,0x8a5649003252109]) = true := by decide +kernel
theorem c472 : R 472 8 (p64 [0x14a52a,0xd656d52549525778,0xa549525224a8495d,0x5424ceaa4a5664af,0xaa4aef24afaa4afa,0xa4afab125755d606,0x4aec95d92ba302a5,0x754a52b6a92a4a92,0xbaa8294aeda4c1aa,0x4a45a4a8592592bb,0xa92a4a8497154971,0xe49715495d549715,0x624aeabac0c95d92,0xbaaeb0325746cc42,0x1084260840508421,0x30426494213042e2,0xb6a9584695856d2f,0xba6cd55a47548e9b,0x3676dd1220200802,0x401000401,0x70344813048010,0x200e0109824000,0x28844214b380805,0x61424e84210aaea1,0xa8210876a18821ca,0xaabeacc15755d5f6,0x65555650afb32af8,0x7300000001a02aa0,0x2008000000038045,0x6c80001550015532,0xdeb793485bd5502a,0xa45640b7aaa05548,0xac816f5bc5640010,0x94a2280210004501,0x4093b7280e46eab6,0x99c979953f297432,0x80000040100010,0x400008401004216,0x5038042409001800,0x51088401c0554902,0x6959614900191452,0xce022ce052b2a172]) = true := by decide +kernel
theorem c480 : R 480 8 (p64 [0x8020,0x800000010040010,0x401c041204c1200,0x4000803804260900,0xa2110852ce020,0x14a1224210855750,0xd410843b50c410e5,0x555f5660abaaeafb,0x32aaab2857d5f0dc,0xe010040,0x1c02288000,0x1000224a2390b7aa,0xa02301202aa48025,0x21040000032d6000,0x4011dc00000400,0x82288e030080380,0xe049447315bd009a,0x6780c92be02380c9,0x2e20b0a280000000,0x70104011c06000e,0x34070104511c06,0x1a038083494472,0x16f554045558cc81,0x9257c0aa91d00311,0x25c64ae8be000000,0xaa900400000001,0xc0228800000041a4,0xa2390b7aaa020080,0x5549001a520ff000,0xe020802380,0xc001c00680e0208a,0x2380c00340701069,0x288e42deaa808aab,0x19992e205548e849,0x7192ba2c6a55aca5,0x595b52bb25495257,0x74a57d5260d52522,0xd2542c96c95dd495,0x254248eaa4b8f135,0x54248baa4aea95b6,0x5d5892baaeb03257,0x64aeabac0c95d1d1]) = true := by decide +kernel
theorem c488 : R 488 8 (p64 [0x220882608,0x422b64511ca21159,0x2215b4f4885620b2,0x93048120a22b0e51,0x11851144d2a0e52c,0xe45608ac62d350ac,0x810002109d800032,0xe0280822200000,0x1084400c0001c,0x21304400c002884,0x4214ac808ac80ca5,0x655014f020004000,0x802000842ca0,0x10803804260900,0x1800401c02130480,0xc0028844214b380,0x8b3814aca8528084,0x2760401000000020,0x880180845009c81,0xa57c98001080380,0x4260888000a21110,0x52ce022ce032b0a8,0xa78000000400272,0x200008001c000080,0x200000001580,0x80651004d080656,0xe41f400000040100,0x100400008020080,0x84200c07393700,0x34a211085215f594,0x852aa022aac52ce,0xa131000000200001,0x44000002000010,0x8440000418004288,0x44200e0280824006,0x52aa023006528488,0x1c00000000040110,0x39c9b801a00006,0xe480b691caa80000,0x11440180074b4023,0x69288801a52136]) = true := by decide +kernel
theorem c496 : R 496 8 (p64 [0x44109821,0x8ad914472884c21,0x652108856d4122b1,0x212045115871144,0xc288a26950729672,0x288ac618550a5010,0x800100027e401200,0x200803804260803,0x20080210ab81c0d1,0x2045570c29200321,0x97001442210a40c0,0x4b6c0ab4d42e4000,0xd2aa401000068,0x380822b640580,0x38085bd6f2690b,0x7aaa022aa02400aa,0x920042df69ade280,0xd21650201a42ca0,0xd2b4afaca0d134ac,0xb3204013f00000d2,0xaa40100003800210,0x806000a211c856f4,0x2680ac2858c0802,0x80680aa8344d2b,0x2cc81000000002b4,0xe200008000423880,0x4000a211c856804d,0x158509381000000,0x8020002008002100,0x70084812003000a2,0x11080380aa9204d2,0xb2c280c8a2967011,0x670296750a001c00,0x38082008003,0x80e069045100c700,0x7010e5964a2390,0xd7a02025b602414a,0xc9200623d25c6429,0x4040100000000100,0x40010042b4afb320,0x4135059408001c0d,0x2084201800288472,0x15a0134052cea131]) = true := by decide +kernel
theorem c504 : R 504 8 (p64 [0xe020802380,0xc001c0001c041144,0x7018006a4a23b125,0x54045558cc819257,0xd4ac818892e325c4,0x52808000000000ad,0x80020000680aa8,0x8ac800000084710,0x28847215a0100,0xa507f83400681a56,0x804d2b2cc800a180,0x30155010040300,0x84200005108e,0x42b7a01340528474,0x13020014,0x5001431000001000,0x2004060002000001,0x10819a0020004000,0xa290048000802008,0x200e06890260900,0x190cb80080380426,0x803000a21108520,0xe02600ac2853c004,0x8001432009000,0x1000380426080400,0x8401c021155c30a,0x4800c00288442148,0x28096d814a136000,0xe0010,0x456c82058000000e,0x2b6410000000040,0x100ad87080080010,0x20000200052000,0x22ce0001450000a1,0x8000000042104060,0x2104000004113]) = true := by decide +kernel
theorem c512 : R 512 8 (p64 [0x1084210,0x8421084210044102,0x790672087c077814,0x504aa4a142f84210,0x8421084010842108,0x13c82e906f203b40,0xa18255250a172000,0x84a5080012b62008,0x4ad815b02deedb5e,0xf5ade75adea0adeb,0xcadf8aadf2e87d00,0x66000c00180058e,0x40110e0200802008,0x3804230884000a2,0x111051c060380a47,0x4844419701948480,0x8cb80ca5658cd818,0x30c2108421084210,0x84010842110409e4,0xd982c701ce04fc1,0x2a92850cd56c0210,0x952528020000412b,0x7c56d5b0115b5644,0xadab6ad815b2700b,0x7bb6d7b66b79cab7,0xa7ab7af2b7b66b7c,0xba2c604000000000,0x2008801800418004,0x1a80700846110800,0x1442220e781c052e,0x242220aba9670116,0x70194acb19b03058,0xc000000802000200,0x8801800401004000,0x4211003000b5a884,0x441850380b5aaada,0xa97122ce44414aa8,0x8aab14aca959172]) = true := by decide +kernel
theorem c520 : R 520 8 (p64 [0x6019940008022,0x66010851c06038,0xa5c404441970180,0x60200e0108c22006,0x380652e24629670,0x1100b2b0a80bb98c,0x6318cc320d4378d6,0x4d4d053cc6f198c5,0x3508e21a681971b0,0x640000000c000080,0x22006020007014b8,0x8088019140010040,0x8422006000ca211,0x856804d00cac2a0,0x26c2108461098213,0x423298e13189688,0x4c1095d109961298,0xae898212962531c2,0x10846532ca68848c,0x8a445321410af108,0x4c108456c8a22904,0x31159229712295f2,0x2b04362842414451,0x148221445134c541,0xcac115821958c298,0x294a029025095b91,0x2500480a00080211,0x405024edcaad9296,0xad94325e6546ca5d,0xf50004254892d2a,0x40108002280a049d,0xb945723c55b5264b,0xcca9f94ba1ae2109,0x8210842108ca6084,0xc624a21304257442,0x6584a62ba21184a4,0x894c57442108ca65,0x8501288a64282145]) = true := by decide +kernel
theorem c528 : R 528 7 (p64 [0xc,0x6318c661906350c6,0x358d0350c663106a,0x2dacf9b06576c172,0x210842108460084c,0x10b8210942130401,0x8014a4e5f5cd1b,0x9c3d166e5e57154c,0x3fc0000006019940,0x80220066010002,0x60200a01100300,0xc0301c021184400c,0x700ca5c48c52aa0,0x220165615015e318,0xc63198641a86a18d,0x4358d031bc66312f,0x41b8b19a065c6c18,0x6a02902509402000,0x8042280a049db,0x940727ad5b2b64bc,0xca8d94ba1b86318c,0x6330c831bc6b3566,0x81a863318842aeb6,0xb3e6c195db05f084,0x2108421180217042,0xb094af884c100402,0x529397d7346ec8,0x7455b9795c5510ff]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (cs c56)))) (appendSafe (appendSafe (appendSafe (cs c64) (cs c72)) (appendSafe (cs c80) (cs c88))) (appendSafe (appendSafe (cs c96) (cs c104)) (appendSafe (cs c112) (cs c120))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c128) (cs c136)) (appendSafe (cs c144) (cs c152))) (appendSafe (appendSafe (cs c160) (cs c168)) (appendSafe (cs c176) (cs c184)))) (appendSafe (appendSafe (appendSafe (cs c192) (cs c200)) (appendSafe (cs c208) (cs c216))) (appendSafe (appendSafe (cs c224) (cs c232)) (appendSafe (cs c240) (appendSafe (cs c248) (cs c256))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c264) (cs c272)) (appendSafe (cs c280) (cs c288))) (appendSafe (appendSafe (cs c296) (cs c304)) (appendSafe (cs c312) (cs c320)))) (appendSafe (appendSafe (appendSafe (cs c328) (cs c336)) (appendSafe (cs c344) (cs c352))) (appendSafe (appendSafe (cs c360) (cs c368)) (appendSafe (cs c376) (appendSafe (cs c384) (cs c392)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c400) (cs c408)) (appendSafe (cs c416) (cs c424))) (appendSafe (appendSafe (cs c432) (cs c440)) (appendSafe (cs c448) (cs c456)))) (appendSafe (appendSafe (appendSafe (cs c464) (cs c472)) (appendSafe (cs c480) (cs c488))) (appendSafe (appendSafe (cs c496) (cs c504)) (appendSafe (cs c512) (appendSafe (cs c520) (cs c528))))))))
end Cp11u2d4
namespace Cp11u2d3
def R := chunk book p11u2d3 p11u2d4 535 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d3 i n := chunkSafe Cp11u2d4.safe ok
theorem c0 : R 0 8 (p64 [0x10de,0x1bc4b86e0661bc5d,0x86f1761bc5d86f10,0xe3dc7b02f0de33c3,0x78bb0de2ec37a47b,0x8cf12e2ec378ff17,0x625c5d8971ee2ec7,0xb87317621c5d8f73,0xb62ec5d90f1ee2ec,0x5d8b31ee2a91b4a5,0x202b2913286a04e5,0xde1aca1aca1aa24,0x69467943594358cf,0x286f0d633ca1aca1,0xae2468cfe91312e2,0x5c35944386b28cf0,0xd51234678c722661,0xca44ca44cc391268,0x6b176510e1cc7386,0xb17650e61aa22ec3,0x191a21c6386bc8ce,0x595084211063cc23,0xbc21bc21bc200462,0xd80f844f01b08870,0x86f086f08f31dc05,0xc21bc23cc438830d,0xe20c7986f0c620c7,0x986f13e1bc798ee3,0x602b584210ac2373,0xc2308528ba215842,0xe21584610a42b0,0xac2b0b82b08dcf08,0xd6a0b82b0342b084,0x2309821004286e23,0xa1b8a4a95a1b8d7,0x84210adc1184610,0xa248840244210b82,0xb080188c21449108,0x42e0ac230a238840,0x10a2388c288e2893,0x1244c88f0ec46b50,0x511c5606a24c4389,0x311e538ec5ad6b00,0x9b73d6a72d176d1b,0xc02db921e51801b5,0x3928ed176d21f91b,0xf9eb483e5b510e37,0xc7bb5237c7bb45d8,0x8717643c7b183100,0x71084210b82b08c2,0x30850d4428df1bc0,0x288568de2e08c214,0x35146f1085c15846,0x1584200851be37c7,0xb11851bc512637c8,0x5c8df21c46b5051b,0xc5686b176510e1ac,0x6f8ce43f6b5ac00e,0xdcf5a9cb6ad690f2,0x1c00db96e5a43c5d,0xb487e5b9eb46de5b,0x56e487b5237c7bb4,0x5d887c8b3c90f176,0x2df243c5d8f7c195]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x2108c23,0xa23884c13042108,0x2144f88a0e44614,0x4f10982608421284,0x288f11e558986a0a,0x2388ca80a2389826,0x842e300288e288f,0x11e55898288e286b,0x11e37aa27a881fde,0x8c7e87be91fe8c3e,0x6e0d7d0f7d28fd1,0x6fd18fd28e55c5b8,0xc723e67c3d8e70f6,0x4ac9511e543786ea,0x5435543792a51755,0x2428ca86ea901f54,0xa1baa4a86f2828d0,0xde8a05ea86f203aa,0x86f28baa86f28baa,0x86f2445d862a3437,0xf49525424a921468,0x6f494375495286f0,0xd4d2b43724052950,0xde1bc89544b92a51,0x7552428ca062a502,0xf543792a512d5254,0xa0a344ba480aaa4a,0x8830de3cc9512e48,0x51a25d2404e44c77,0x945d544186f1e651,0x75512e488bb0c551,0x3625833944b54952,0x897224d2b44b2848,0x6b0d644c3586b0de,0x53c4986b1261ac49,0x4435302d04b0d624,0xc358920761ac3789,0x20661ac4986b1261,0x9c3534a787b2261a,0xc8902722625c4986,0xb1de24c898928912,0x694f0f624ca78931,0x2624c4994f124d29,0xe1ec498bb1261cc4,0x98bb12621c49445d,0x863124d29e1ec498,0x8f29cd594a503154,0x37502f543705aa92,0xa4a92146543786f2,0x8cea94438bb1ed52,0x5443941468874946,0x75443945d544f86e,0x365175510e488bb,0xc54688749467544,0x3945d544f86e0ae5,0x175513e218299222,0xec3151a21d2510d5,0x254a21d2d34ad10c,0xb821bc3704f0dc12,0xc378bb0de2ec378b,0xb0c61bfa3381b86f,0x1763dcb302f0de2e,0xc378f71762dc37a4,0x7b8ab19e21c5d86e,0x8e2ec4304317618,0xc43a47b8ab1763dc,0x398bb10e2ec7b9db,0xf62ec878f64c320,0x3f294a24c3586a07,0x650de1aca1aca1aa,0x24694678ce06e50d,0x61bc3986b19e50d6,0x519e1ae2468cf0f6,0x1aca1ac67944b86b,0x28870d650d512346,0x7f4499db12624c91,0x94499db124d0d633,0xc5d8f728730d62ec,0xa21c35c45d8b7234,0x4387b0d637c672fd]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x2109104842,0x1220930a22984520,0x86204121184203f2,0x6244914456086262,0xa912a2441520868,0x83e9131063bc8b21,0xcc545d9130e550e,0x48688318d488730c,0x48688318e44c8991,0x330e44f091842118,0x4611846118461084,0x200846308c6a08c2,0x3085114441184635,0x46350461184c144,0xf02046118d4118d4,0x11846130513c0802,0x468de0dc4611844,0x3314a1ea318c6350,0xd431986418d48c60,0xf4d4346334450766,0x81a1e9a86a18cc89,0xe8444587b28c1a9a,0x91161e9a19c3d8f7,0x10e218ba9a86318d,0x4350c66190635280,0xf4c6352c681a86a1,0xa863318831bc687b,0x68b26a422d9a1ec4,0x587a68671ecd10ec,0x2bc210842b0ac210,0x842608c010a22c45,0x762158561084688,0xb210ac2b08421098,0x288e010a22c45946,0x2b0a22f22c88d6a0,0xa228851144689311,0x637ca21ca5094431,0xf121084240902114,0x4511482189021204,0x81092210c8240902,0x114a5114821a508b,0xb16c90943322a19d,0x95021a52886a84a2,0x18be98c6a18d4350,0xc661906350c6a1a8,0x6358d0318d463106,0xa1bc687ac876c8da,0x886268c711e319a2,0x9a21d8524421084,0xc130421084c11802,0x1304260982108426,0x8ca1098260842e3,0x211a22ca31304c,0xb43b119941184260,0x8ca65a520208e18e]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0x18c68c72,0xbc309bc68c663199,0x11510bcc17cde305,0xd318d11e37c4389e,0x68c718c2d9bd11e5,0x1c4795668c6688f1,0x1e55c418c7186209,0xa25c4b1b72630421,0x985114c8732548a,0x410d8f1304232198,0x472488a2615021b1,0x4205526090cc9854,0x4b26150e4985221c,0xc3121b1e2114a511,0x4821a58210cc94a5,0xde561f021098882,0x424415114c88720c,0x8a410d10631902b9,0x815498230922288,0xa810c4882452a1ba,0x891054821a20d091,0x498545d54375439,0x24415221cc31244d,0x8821665104843325,0x2944b9588f884205,0x7260815498211445,0x308a410c4c437230,0x2584524a2e914488,0x6a810d10e840824c,0x2a2eaa1baa1c9221,0xa910e61890d10e84,0x7e4c2a25aa1baa1,0xc9227c410a6a4439,0x8624644190728864,0x2199294a21cac513,0x8c051c433c45dc43,0x98f788730c71e867,0x1ec24843c45d9678,0x87388f70e62de291,0xee2a84fc45d86f0e,0x62184d8730c621c8,0x38bb1ee19c3387b1,0xee2ec5d8bb1ee2ec,0x8720924332108486,0x64c1219930a22984,0x5208624330961248,0x4c42249144866ac1,0xd0ce1e91846101f,0x930a86aa22904344,0x98671763d921990c,0xc89317490cd50e48,0x68670f55887316c8,0x68670f624c498933,0xb624c6f288604763,0x18c645dc5a3db21c,0xe191ec22843646f8,0xdf6645b762916d8c,0xb46fb31cc8df1bdc,0xc87b1edd0ce1ec7b,0x8ab24637c5d8ba31,0xf084210cf10df10d,0xe10de18c2908b70c,0x622ee21bc218e210,0xde1bc3784378630a,0x45d8f70ce1cc22ec,0x5d86f16e2ec87171]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0x1a1e98c631bc68,0x7a6f30c831a1e88b,0x112637a9114d0f61,0x99a1e98c60de6f32,0x37a0d0ce3d9a22ca,0x3343d8671ecd0f67,0x6ced187e7223f222,0xf222f222c6de7a2e,0xf237ca394621f911,0x79cf4a38bbc88fc8,0x8b11e22c6d88f2ae,0x2ec478bb1162ec7b,0x8bb17639c5d8f633,0x66f1bc6318c6330c,0x831bc214419bc687,0xa6f623d9bc6f18d0,0xf4dcf4a3c1bc6332,0x37a237e0d0de1b89,0xb63020710cf11771,0xe710e63de3d10e3,0xde219e22ee31e992,0x1b7117621c398870,0xe63dc438c70e619c,0x398f70ce1ec5d8bb,0x1ee1cc738bb1ec6c,0x4def07f378de318c,0x6330c831bc1f43d9,0xbc6f43d0f26f73d2,0x8c3b9bc6f0750e66,0x343d370dec7a6498,0xcc8de889f8343786,0xe302631a3198c687,0xa68c66f30c831838,0x98c6306f37a23983,0x698d18e8c88f2ad0,0x68c71064599928e2,0x3cab446134639873,0xc5dd8c6318cb32d,0x1ed9e731928d8c64,0x4565a36b3d1758c6,0x44790b1b5d11e2eb,0x22ec5d743f8bb1ec,0x4b035c4588f18e22,0xfa2386988b11e22c,0x4788b13622c6f0cf,0x28c32c45f46f0c71,0x1637c4588f1be21c,0x6f88f2ae23fa25c7,0x388f2ae23cab88f1,0x1e42c6d89711e55c,0x4b88f12e3fc4b22a]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x1bc6f18c6318,0xcc320c6f0ad1566f,0x1a1e9bd88f66f1bc,0x631b9e360de31991,0xbd11bf0686f0dc49,0x4c6318c6347b3798,0x6418d28cc631a319,0xbd114d174c633223,0xc6d8c6888ec94668,0x7b18e2e99928e22c,0x5991f15510fe23ca,0xb8bb17466054c458,0x8f18e22fa238a788,0xb11e22c4788b1362,0x2c6f14b28c51c45f,0x46f14311637c4588,0xf1be21c6f88f2ae2,0x3fa25c7388f2ae23,0xc4788f0ee23c4b88,0xf2ae25c478971e62,0x590f9bde318c6f30,0xde449531bc6343d3,0x70d8378c264de343,0xd37991b4de447b37,0x8c6606b41b0686f0,0xdc4d4c637a3198d1,0x8d868c689026309b,0x3184c9bc63447308,0x131a3199911c34a0,0xd18cd18cde647b88,0xe27d11862689d882,0x689712c620c6309b,0x378c264de3198641,0x8de90e611668df28,0xcd10cc1d4c1c4de6,0x4a38de18d11ecc17,0x4c1bcde646d8de25,0xd11ee27895886688,0x710c6a3de127e87b,0xe8f7e8f7e87a227d,0x28c43fa3df839891,0xf4a311f1ec46c7b8,0x7b1ee3d8819bc6f1,0x8c6318cc320c687a,0x6f72519bd88e66f1,0xbd21cc6e1b063199,0x11506c1a1bc3710b]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x322,0x8030100019140180,0x8000040100602103,0xc06350084500602,0x237c8301948b500c,0x21140180840c100,0x1c05010442011bc0,0x65588c0380424088,0x42a2780913c0a89e,0xa215318d18cc631a,0x319bcc88a885e617,0xe6350c6f1a911e37,0x8bd8de6350de3522,0x3c47882688f18e55,0x85b344135223c598,0x8f1b620c73346398,0x711c6f8c637a578b,0xb318c6f1991150e3,0x78c631bc688f1bf0,0xe31a911e23c478c6,0x6882688f11e36e21,0x89a33c4714617382,0x1085c1184613046e,0x78117442e0851144,0x2e08c2b08d217042,0xdc5c14451704688b,0x18c46e784c88b0ec,0x46e7812445c10846,0x10a91304c0084634,0x85286e286f286f28,0x6e436210b9c10a23,0x88c23098234478c6,0x922210b91085b8b,0x8210a2388c2b08d2,0x10a238846144788e,0x29c4c13223c6d00a,0x238a238b8234458f,0x6288f11e55899116,0x1d89911e368226aa,0x2588c690a512c511,0xe512e512ca3c4210,0xb917042dc5c10846,0x1184c11802173828,0xde2146f88b28c461,0x5a22c5911a428de2,0x8de2e08d116518a3,0x7c6f142264458762,0x646f90608ba28de2,0x8de2e08d116318a3,0x7c6f16a264458762,0x646f90608baa8862,0x31a429443146f944,0x394432e6e7059f22,0x2f222c7be7a22c3b,0xe7a2ef222cabe445,0x9472ac57f3d1162c,0xcab983ca45de4a38,0xdfc88b28e378b188,0xb0ee37c838bb10e2,0x2c3d87b17622c5d8,0xf71be3dc5d8f7176,0x3d914f3911f91179,0x11631f3d11791779,0x1be51ca315fc88bc,0x88bca4a38bbc88fc,0x88b18e23cab88b11,0xe2ec4788b28e22c3,0xd87b17622c459471,0x162cc8f8ab17639c,0x6f8f71763dc5d21f]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0xa52a0,0xa82a1baa1aaa4a92,0xa4e53150de1b8d35,0x4150dd525494a63a,0x1a8cb54250dd50de,0x50de1bc5b5321bc6,0xd92a50df12543793,0x94c86f1b6510d525,0x4a1baa23ca1bca50,0xde562251a3116238,0xcf88b11e22c6988f,0x18e22fa23c4589b1,0x16378cd88b1be22c,0x6f90f116911e378c,0xb8df11e23c3b88fe,0x88f1b623c8f88f29,0xe23cab88f2ae23c6,0xd94f25623c479572,0x3e67c478db29e39c,0x4719329c05c47298,0x42108421c882210c,0x514443f46a59a21b,0xa218c218a290c62a,0xa10e74210fe2dc21,0x8a290c62ac5d8f68,0x87288431443d8bba,0x8431d4871a042108,0x421c882210c51444,0x314211a443744314,0x21ce84218c5d8f68,0x87288431443d8bba,0x8431d487134a5283,0x1e9ea485a0c5a529,0x2be57c3b8d30c640,0xf85dd21dc699eb0c,0x692ac30caf9172be,0x45c85128318d4350,0xd4318cc62106a1a8,0x6f1ad21590450d4a,0x455350de352d0ed9,0x20e116d030cde359,0x920e10c4d1bc2f9a,0x219a21d85f8c6352,0x831cd4350c633188,0x41a86a50de35a2cb,0x208182617e6a5a2c,0xb2419bc6b3241c21,0x8a23785d34433443,0xb0ad908484062920,0x4810845114452088,0x2409024084248844,0x2082f490945d5437,0x2608a54375421baa,0x10de1890d2886451,0x15021a52542561a3]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0x2108,0x4263042130460084,0xc108426098210982,0x328421098260b8c0,0x8461098232842b0,0x98265a1d88cca01c,0x264491010288e308,0xc6318c6598e6321d,0xb18ce32d0ed9486e,0xc632d6876e64458f,0x6cb43b643d8bac8b,0xbc7431c49f129131,0x82308c2608426084,0x7084c60e91184c1,0xac210942608cca0,0x8cca098c1b6260ac,0x260ac23325781c26,0x86888ca80982109,0x8c00982152250950,0x10e8b18c65223b23,0x6d98e992c60e78d2,0x3858c1b6cb32cc86,0xec88e33d90dd91b6,0xd11ed0ed8e8831e6,0x238a7643788f0de3,0xcd85e44211846144,0x7109961080210e58,0x8a37c4610d910842,0xb0982143510a2388,0xc288e68c6261a90d,0x6198a238842b0982,0xe300288e288e286a,0x21584c038511e1ac,0x7710fbb074b234b2,0x8ca3073b072b2cc7,0x31920e418d76469b,0x4876483b48564838,0x6e34d920d920e915,0x591b6d21d94b4596,0x48386f16d920eccb,0x43b639920e378a56,0x43789f0dc08d8864,0x71c698da386348df,0x8d321634c9f8d320,0xc6bc6990f20e42c8,0x31bb20e43c6990b3,0x6e34c958db436558,0xa38db2541cc9501f,0x2146318c6519460d,0xb60d96598e63241c,0x831aeca5a43b2d16,0x590dd920e378cd65,0x21bc5b6483b46fb4,0x3b63a278d58de285,0x90de27c3701b619e]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0xc637,0x8c631bc6a30c831a,0x1e98de353dc9466c,0x1bc637a86f1a9e8a,0xacb21c3d63787130,0x413321dda41a2189,0x878c67e0b798c6f1,0x8c6378d461906378,0xc6370d8378c6a32c,0x837a3786f303f332,0x1dda41a218b879c6,0x7e0901084c108426,0x905114452086260,0x84213048435210c8,0x2420a9289852086c,0x7a9686d2288ac10c,0xa86f2872a86e4829,0x10de1890d0a43586,0xaac435e0e418c68c,0x66350d4319911508,0x30f131a86a18d11d,0x1041a86a18d11e23,0xc23198d18cd0f623,0xca388f1b623c6334,0x418c668730e4614d,0x4350d4350c631986,0x418d4a0ed350de35,0x2d214de80eb350d4,0xa455350de37ad164,0xd4845b350d433188,0x373c6c1a21d85d29,0x4a521efa42fa18fa,0x83b69ef485f0eff7,0xa77d21dc6d863491,0xf33e1ec7387b22e4,0x288598c6a1a86318,0xcc320c6a50769a86,0xf1ad164d0352d48b,0x3154d4845b350d43,0x3188473c6c1a21d8,0x4b48424090210845,0x11445208624203ac,0x9024084248843225,0x8bb16c905437241,0x5086f16c86850908,0x294a2290434b0451,0x15021a52542561aa]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x687a6318d,0xf4de343d3798641,0x8d0f48490531a1e9,0xa86f1a9114d0ccc6,0xf1a86f1a8c8de88d,0xf1161eca30f2687b,0xce3d9a91161eca3,0xee687b0ce399a1e,0xced8de3f948ab4a5,0x21efa1dfa18d2915,0x483903a43da459a4,0x5ba7a90ee41c3190,0x728c85c3d8f70f63,0xdc8712da529487be,0x877e8634a4559ea4,0x690f6916691562d,0xd3d48771b618d251,0x87787b1ee1ec7b90,0xe24e6a18d4350d43,0x18cc320c6a1a9435,0x8490735a91667a9,0x8de35190ed920d10,0xc50304de331920d1,0xc511bc3a9a219a2,0x1d85ee915694a43d,0xf43bf431a43d8aa4,0x1481d22cc5598240,0x69ef43b9070c47fc,0xa30e70f63dc3d8f7,0x21c4d0d487a3f4c6,0x318c6f1986418d0f,0x7c3ecc687a6a4458,0x7a6318de33237a1d,0x1161e9a19c5b3445,0x343dc43134678de2,0xca6318d18cc6a798,0x6443f31bc6318de3,0x70d8318d4a18d4f4,0x556590e1f311e319,0xa2099968da834630,0x2bc145318c631a31,0xb0c831bc6318de35,0x386c18c665906f44,0x78c668826643bb46,0xd443170f7027c11c]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x8,0x4210867886f886f0,0x86f0c614c111845d,0x967085218e310de1,0xbc3785c986f0c614,0x8bb1ee19c3984378,0xb7087b1762ec378b,0x7176438ce9304210,0x8426090511445208,0x6263044484843386,0xa421b042130482a4,0xa229043449866455,0x88ac10d0f4358ba4,0x866a86e43421eab1,0xde2d90d0a43586a,0xac435e0fa1084812,0x481084511445208,0x8240902408424884,0x4209824150dd50dd,0x50dc902608a54375,0x43722a10de18ca21,0x9144540869495095,0x8674842109024084,0x5114452086240848,0x1204812442190481,0x2042294a2290434a,0x11762d920a86e484,0xa19915622a19da18,0xca4a86728de33b6b,0x5ac43edcf5a9cb6a,0xd690f6e5b921ed4e,0x487b45db487e5b9e,0xb46de5b568df1eed,0x48df1eed17621c5d,0x8b7c90b1763df05f,0xe94a521efa1dfa18,0xd2915690f47ed22c,0xd22dd3d487720e18,0xd25187f87b1ee1ec,0x7b90e222631a86a1,0xa86a18cc320c6a1a,0x86a1a86f1ac6818d,0xe37990ed920d10c5,0x14378d4643b646d4,0x43140c38de1f4d10,0x4d10ec2f14a5290f,0x7d0efd0c6948ab4f,0xfba459a45ba7bd0,0xee41c3121b28c3dc,0x3d8e70f63dc87111]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0x6318c63,0x78d0f4de61906343,0xd318d4378d488b0f,0x4d0ccd0f4c6378d4,0x646f446f88b0f4d0,0xf619c7b344587b23,0xe679a1ec338f6687,0xb3b6378db4210843,0x3c437c4378437863,0xa422dc219c22ec5,0xb84378522dc378b7,0xa45b8ab8c43786f,0xde10de18c291763,0xdc3387308731ee10,0xf62ec5d90f1764ac,0x5d90e3dc42121021,0x89a88a86e452086,0x2408481204248843,0x209822950dd44829,0x434284c130a86ea,0x86ea86e482910de1,0x891108c321024511,0x5021a52542561d12,0x108426219a88a229,0x431219908426090,0x8924219042130482,0xa1aa88a410d12619,0x9144543321950dc9,0xcd50dc905221bc3,0x121a10f624c49543,0x389243c77898845b,0x24098845b242588b,0xb16c985621cc7b24,0x15886f16c8685098,0x210899098866a228,0x8a410c4c10849108,0x64108a5288a410d0,0xd7045115821a5256,0x2561e62409024090,0x243326150e490562,0x1bc5b21a14210842,0x1258c288a710c4c1,0x84910864108a528,0x8a41192c11445608,0x694950ce56190421,0x8421ce84110c508,0x46910dd10c50873a,0x8843145248c7b44,0x3944218a21ec5dd4,0x218ea43894908481,0x204812042288a229,0x431210260928ce4,0x21904c120a86ea86,0xea86e482910de189,0xd0a1304c2a1baa1,0xbaa1b9110b92a443,0x7862434292886451,0x15021a525425620b]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x1a1e98c,0x6350d431986418d0,0xf49192131a86a18d,0x114d087a6350d431,0x9913d08343d87b15,0x4d0f622c3d94647c,0xd488b0f4d0ce1ec7,0xb3443886374631a8,0x6a1a86a18cc320c6,0xa1a86a1a86a1ac68,0x18de35190ed920d1,0xc4d4378de643b64,0x6d443135223c6334,0x413443b0b95294a4,0x3df43bf431a522ad,0x3d3be9166916e9ef,0x43b9070c631c8f99,0xf0f639c3d8f721c4,0x444210856e084260,0x8c010a22c4523621,0x85c1584688b1244,0x210b82b084260a23,0x804288a2144511a2,0x4885c1584ce43b11,0xad40685116248191,0x449866222e3c2476,0x2c91b8b323e2cc8f,0x8b32ce2cca394723,0xe43d6b91f21c6bcb,0x32332ac57c8591f3,0x642cb30772cc0bc,0xa396728c8a8bb5ad,0x6b117b73d6a72d17,0x6d690f21c8ada37d,0xb921ed4e5a43c5d9,0xf6e46fe7ad1b796,0xd44b8df1eed48df1,0xeed17621f243c598,0xabc90b17643c7be0,0xe418c6a1a86a1a86,0x330c831a86a1a86a,0x18d68b2681a86f1b,0xcc876c9068862ca1,0xbc6a321db241a218,0xb236c6f15a688668,0x876183a529487be8,0x77e8634a455a7a91,0x6660d22dd22afbd0,0xee41c3190728c55c,0x3d8f70f63dc8711c]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x6318d0f4,0xc6a7986412f31bc6,0x31bd431a9e8aac32,0xd0f4c63199641a2,0x2c3d343308e6e1b0,0x687a07c038a318c6,0x318d0f586418de31,0x8dc360de318de351,0x9641a22c3d343333,0x21d9a1ea2189a1e8,0x1de08e0982108421,0x304c118c01098c25,0x6213182109823284,0xc1084c1304213046,0x8461098232a2e8,0x85c1304cb43b1199,0x454371321a880816,0x86a408412f001000,0x80200021b8042,0x9480084000a0208,0x80191e0000802000,0x2008801808029968,0xf6022006045d0215,0xdc0822210c40644,0x3d86b0d488070790,0xde378c6318de3518,0x6418d4f72519a1ee,0x889a1e98de378d4,0x6590e88b0f4d0ce3,0xd9b9164d0f7116cd,0xf633c6f162378de,0x378c6318cc320c68,0x7a6f1a1e9a9e6469,0xb487443f378c6f50,0xc6a7a77b2c8712d8,0xde22cc12c229b916,0x4d831238cf1bc61b,0xde8c70f61ef895c3,0xd2530f61ec3db8b0,0xf7c3b634c8787e49,0xe558898c612421c6,0x3947306319258c64,0x840d80515e260842,0x1084c120a2288a41,0xc4c60929098c435,0x2289821098241525,0x114821a24c33229c,0x486b17490cc86843,0xd86b0d55886bc18c]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x37a9154d43,0x50d4343d37b11ecd,0x4318c631adef38c6,0x87a6b459360de319,0x8c8c68883cf1b068,0x6f6134443142218a,0x10873a1486282528,0xd4b3443744318431,0x45218c55421ce842,0x10c5148bb1ed10e6,0x3da210c510f62ec5,0xd8431d48718c318d,0xe318c6f1a8c320c6,0x87a6e4a3360de37a,0x8cb21c4ce3789130,0x4f3321dda41a218b,0x8a4c67e09698c6a1,0xa86318cc320c6a78,0x769a86f43db8a6e4,0xa3360dee7a2ccf53,0x53116cd437a8c8de,0x889fcf1b068871bc,0x5558c65194614761,0x45659918dcc64839,0x635d94b48765a41,0xc87ad6c86ec9071b,0xca1b290de2db241d,0xa37da1dc3b744f26,0x31bc58b21bc4f86e,0x8ec38a842108439,0x1044218a28887e8d,0x4b344374431421ce,0x843f8b71763da21c,0xa210c510f62eea10,0xc7521c4ed08450a0,0x93f45104f504ec9c,0xc220c11e451141ff,0x155c49d110c8ca21,0x72503fc9b9354522,0x1c5989f20dc4ce27,0xc227931843f8b710,0xc46c4f886135110c,0x10c431f2318c6318,0xde35186418def18c,0x6a1bc6a70d8318d4,0x378d46590688b0f4,0xd0ce3d9b9164d0f7,0x116cd0f633c47154]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x1,0x846118461184611,0x84210802118d4118,0x46308c6f085c1104,0x6118d4118d411ad2,0xc4624046118de11,0x84c146f02046118d,0xe13051bc08044d11,0x84412843bec6328c,0xa30b1b0b0b2cc8c6,0xe63241c83a1aca32,0x41b2ccb48390ac86,0xec906c90748aac8d,0xb1bcafb290de2db2,0x36d9968770ed8e64,0x838de2d590de27c3,0x705761ed00006450,0x602008020080008,0x200c0300c8a0108,0x380a88602200802,0xd4020d4046f0195,0x62300e02090244f2,0x2210fc0803811349,0x244f22210fd513c,0x489e0544f5106a1,0x8a15d2b68a20aca,0x226c2f842f823c8a,0x22882ae8712d4443,0x442e4a1043691551,0x489a555148871662,0x7c6d70f5442278d5,0x843f8b6888625626,0xc410a688860a6219,0x218c6a50c6296c3,0x221898de3588e9a0,0x6a1bc6630a3a104f,0x4de37990ed90f641,0x9534431443d2a253,0xc5989330513027b0,0xba18c631bd0f5864,0x18d18cc6f1a91148,0xd9a199a1e98c6f1a,0x8c28a82771161e9a,0x199990ecd0f510c4,0xd0f41280915b37a9,0x154d437a9154d4b7,0xa2cc5537b1e8f653,0x4d4378c6296637a1,0xeb0c831a1e9ad164,0xd8378c663104e79e,0x360d0dec2dec6318,0xc65bde75984ad9c9,0x1ecb43b6521bb21d,0xb196b5a1db28e844,0x58f6cb43b643d8ba,0xc8bbc7431e47b149]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0xf175f46,0x32e7e87be8b3e8c3,0xe2d2537d0f7d167d,0x1efd18fd16636c73,0x8c723e67c3d8e70f,0x64ac85134378d437,0x8d6f1b1e92a5d4c6,0xf18d0f4d6360de31,0x6531a1e9986418c6,0x63106e78d83437b0,0x8c9a3198d18cd4b4,0x6334418c71ecb998,0xc59cc62ca631ac62,0x266346333191b506,0x8c668c6663111362,0x3c633441344bb0b6,0x2218a104bd1a4437,0x443182290c510c50,0x8439d085218c1148,0x631550873a088222,0xec95443992a88221,0xec5d8bb0d0b218c6,0x35286316761910c4,0xc6a1a94378d68b26,0x81a86a1a948aa6f1,0xbcc876c906886282,0xe26f198c2c684159,0x17226cc15cc0c6c3,0x146318d4318b2b0c,0x88626350c6f1ac68,0x1a86f198c1b68350,0xde37990ed90f6419,0x6f4431443d2da5ac,0x5b8993055302fb0b,0x90842308c2308c23,0x184200846308c211,0x8461445110461184,0x6118de118d413043,0x6408118461184637,0x8463504c11610201,0x1344611042608c04,0x8c0b443ac231a82,0x308c6a08c6a08c6a,0x8c6a08d6a08c434,0x432d22308c2118c5,0x9c46118c59446118,0xc2100423184610ac,0x2208c2308c260980,0x408c2308c2609804,0x21788c22094220d]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x60,0x1808020002008801,0x8084183018084181,0x200e02a21808801,0x9116406020080200,0x210880180e717d0,0x381a343d5443244f,0x5221cc3f02150bc0,0x485ec8d6a89ea89e,0x4420400000180602,0x80008020008418,0x3001082fe0401c05,0x104800c0300c040,0x10001084001ce2f6,0x41a807034687aa8,0x86488e0319488730,0xfc08542f01217b14,0xa89e408040000018,0x602008000802200,0x6021060400420bf8,0xc00214022006478,0x601808020002108,0x80180e717b020d40,0x381a343d54432300,0xe02150e40822210f,0xc064459542f01217,0xb23580ca89eac12d,0x842308461184611,0x8421080211842308,0xc2308c210844108c,0x6a08c23084289e04,0xc231bc231a8230,0x8c687a260b91162c,0x80c611a25c611184,0x6110cc5287840002,0x300c040100010,0x4400c0400080180,0x8020005008801806,0x4500600104211003,0x23c071bc041a8070,0xca8864601c04120,0x486644421880c890,0xaa89a0244d019513,0xd5821e739ce85fad,0x79d48cfac461738b,0xebb4ed17b75233bb,0xed3b5e753110f0e,0x8cf1d617c338e6e8,0x7b19e4ac438dae87,0xb0f633c6718c350d,0xe318c631ade338c6,0xa1a86a1a8687a6f6,0x23d9a86f18c6b78d,0x8378c663257a19cf,0x1b0686f613042114,0x9032951442226c2f,0x842f843f92e84179,0x45105c50e444b441,0x1e4511489a5dd148,0x971ee20c6d70f944,0x220c79843f444b13,0xb13620a225c4b1c8]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x1b306806c41a01,0x806000802380c06b,0x89f13cd180c033,0x6054390122781913,0xeb280d13cc980da9,0x2e031e0d121c9227,0x91d0ce3581913ea6,0x80d136318227ea4b,0x80c58344882489e4,0x74338d6092313654,0x822180ca886489e4,0x89e0b2a27aa2797d,0xeb46bf50bcd6ebd0,0xbf50e750ce35ea1d,0xc2f8d71fcd0ebd0b,0xcccea1cc8bd4338d,0x7a8771aeb2c4f357,0xa92e6a750e627c33,0x8d713e54c2f30f0b,0xe1ec398f70ce35c3,0x38d70be2cc398d70,0xe63592868d3e8d2e,0xa17c63d7a17ea1ce,0xa19ea27c6b346687,0x50bccbea1cea35c3,0x3917a87713e31ea5,0x598dd43989f0ce27,0xc2f30b0be1ec398f,0x70ce55ea1dfa19c2,0xf8730e6359041bc6,0xf18c6318cc320c6f,0x19f33a6f1a1e9bdc,0x91e6f63d1ecde318,0xdc363c6f18cc8de8,0x89f8343786e27408,0x5e00000601800d02,0x17834401340b0217,0x99b3320042f89a65,0xc06069112410bc90,0xbc1685f164060180,0x18b06894b49a05,0x810bc10bcd0f410b,0xe17985042f343d89,0x33b624ced242f867,0x1ac1c8930e410bc9,0xbe19c6b07217c59,0x8933b624ced2f531,0x8c654c68c66f18cc,0x320c632663463378,0xc689668866318933,0x220c7f447389b1b4,0xd18cd0f591b620c9,0x38fe64626c6d8c71,0x4d12e258d480008,0x9a00180600217822,0x6834401340b00c78,0x63406000062c1a,0x912024710580689a,0x62406044d41244cc,0x32681689b2141134,0x1134d18c1134d18c,0x10bcd18e44cc3913,0x30c913620c7f0709,0xe644ca726a19c9f,0x7226c8591330e44,0xcc32dfd6a26ea17e,0xa17c63d7a33ea19c,0x61d44330fa85fa85,0xe6175e8cfa867a89,0xba89b18f518e33c4,0x386713619c7385f0,0xf633c958cf2ae17c,0x3d87b19e33cb31dc]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0x6318c6519e,0x386cb321cb194907,0x3bd948de6fd96907,0x21cddb21cb241b28,0xca5a37d992bdd13e,0x379b7643d87320e3,0xdc6f8d6c87313e1c,0xc83b4831c4350c63,0x1a86a18cc320c6a5,0x27798de359920e11,0xe586a1a863318861,0xbc687b68b2c8db08,0xb6ca46f8d6686668,0x73616411c1108423,0x8c210ac26085210,0xa37c6f37e211a37f,0x846132378a378a42,0x8de2308c210ac260,0x851bc02146f11851,0xbcde130d0f651be3,0x38a378a24c6f50a3,0x7c6f8d6264a1caa2,0x7ca378a37926b18c,0x63186f5966439632,0x41c83376c63291bd,0x90e58c6599664637,0x32379b564399071e,0xe37c6b643989f0e6,0xd20c574dcc4588f1,0x1623c4588fe88be8,0x8f11653c458de6de,0x22c6f8df1bfd1be9,0x1bcdac6f8cf1be23,0xc4788fe88f488f11,0xe55c6788f11e55c4,0x78db29e4ac4388f2,0xae47ccf88f1b633c,0x958870f633c47956,0x4ca0d680001806d7,0x800d101a23a19c73,0x301a00350bcd380,0xc085e05009a03350,0xec06c41a01a17c63,0x1b5e042f0689104,0x1a23a19c6b03350e,0xc06018002108e030,0x1a01950dc9826816,0x561582490001a89a,0x300d13631801134,0x8089a4744f992060,0xd98006c41a01a50,0x180050091440c01a,0x2699501811340424,0x412380c89b1b4068,0x9b18c1137527c113,0x41a2439244123a19,0xc9f044789b69c113,0x406544b2441244d0,0x5951055104b18c63,0x18c664458ea8903a,0x876635a63463378c,0x6872686663463346,0x3319911d06346334,0x3d646d88f1cf50ef,0xd0ce319a1cc39182]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x14a51db,0x543751d954373aea,0x92a4c51a4a543786,0xf28cea945d54a21c,0x5d8f6a349510e519,0xd510e517550de4c8,0xbb0ed4c86f20e517,0x5510e519d510e517,0x550de4c8bb0ed4c8,0x6f20e5175513e21c,0xa9944354a21a8d25,0x4a21cad2b58b121b,0xc373ab0dce9c378b,0xb0de2ec3b86f48bb,0xde339cd86f17659,0xc378bb1ee599c986,0xf48bb0de3dc67887,0x1761bc5d8770de41,0xc5d8872a62ec7b87,0x31763dc3987b1762,0x1c5d8f717643c5d9,0xf21c97247465294,0x4986b0d4e7ca1bc3,0x59435648d0d6528c,0xf19ce6ca1ac37873,0xd650d633c8d0d65,0x19e1aca1ac67944b,0x86b286ac95a1aca2,0x4ced8930d633c493,0x43987b12637ca1ac,0x5d943986b19e2ec7,0xb91a1cd21ac5d944,0x386b19e1ac6f86b1,0xbe37979c3786f12e,0x1b9cb86f1761bc5d,0x8770de91761bc438,0xf71ece4c378cf0de,0x2ec378f71761bc67,0x8971761bc5d8770d,0xe36c5d8971763dc3,0x98bb1ee1cc3d8bb1,0xe2ec7b8bb17643c,0x8722b94a471e5226,0x50d4e2ca1bc35943,0x5648d0d6528cf286,0xb286b19e50de1aca,0x1ac6791a1aca44c4,0xb8970d650d59288f,0xd6519e44cc39435,0x8cf224d22650d62e,0xca1cc35645d87728,0x8f0e636c358bb287,0x30d633c35e435e70,0xaa84c60842308c21,0x3042543910982119,0x9411847044260942,0x60982608cca08ccf,0xac260ac2601c260,0x8c2308421180211b,0x91194c86e2c09445,0x304c1c6318c63198,0xca2218b0d431a86a,0x18d6340c6a1a8633,0x18831bc687ac876c,0x8da8862ca4478e66,0x8666873614410842,0x11846132c2144910,0x8e18846118421584,0xc11bd1449108c230,0x842b098214470085,0x11c4614473784c34,0x3d89311e538a238a,0x24c4914471300e89,0x313e24c471447208]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x14,0xa5394e5477543594,0xaca64952882a5443,0x88679d4e54435495,0x2886a64952543594,0xea74a21c673caa63,0xa92c2a21c952b299,0x286f1364a8872887,0xd61ac6f544d944b,0x544f6463544d88f2,0x88722560000e71e3,0x380e00000301040,0x11000380e0380000,0x1c0648040300e89a,0x7840e03b5e019d49,0x467544306800700c,0xea11510c8ec4a268,0x8c01a512d4c018d,0x290f68842308c230,0x8c2308c210840108,0xc6118d41184631df,0x10a228882308c6a0,0x8c6a08c230982c01,0x2308c6a08c6f08c,0x230982c010089a23,0x5a82310d10c46110,0xc232944046318c6a,0x1bc6330c831a918e,0x779a8687b18cee9a,0x22c8b3433343d353,0xd154de31998444f8,0x8b0f62cc55343d86,0x70f63dc4587a6867,0xf4d0f61cc391cd3,0x43d318c6318cc320,0xc687a77cee98d18c,0xd488a6c1a86f18c6,0x6610688b0f4d0ce1,0xec7b88a6c1a1ec39,0x87229ea86f0dd4a8,0x6aa86f25498a3437,0xa4a2ea950dd523a2,0xa92a50dd4692a1ba,0x8ecaa1bc8e7aa1bc,0xa2eaa1bc991761da,0x8d0de928baa86f25,0x49526299254a1baa,0x50dd4692a50de569,0x5ac468a52a1bc379,0x12a89725498a3437,0xa4a2ea9476d4a3b2,0xa86f254952896a34,0x95238ea92a1bc98a,0x64378db2544b91c5,0x9131de517550de4c,0x8bb0ed51061bc799,0x45d544b944b54a25,0xa8d254a25cad2b58,0x99e1ac359130d61a,0xc3794f1261ac4964,0x35344986a75ce9c3,0x58930d6249cf86b0,0xde24c3589272e1a9,0xa24c359130d6449c,0x591312e24c35892c,0x86b11e24c8989329,0xe24c4994f124d126,0x24c498bb1261cc49,0x645d877124d0e691,0x262ec4988712653c,0x4988f12623c4732a]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x4,0xa52944986b0d792b,0x4359435c49d0d676,0xca519e339f394359,0x4358cf2b49d19e1a,0xca1aca1af25686b2,0x86b8944386b286b1,0x9e24c358cf12617c,0x498df28670d62eca,0x21da41c358cf1763,0xdc9d690728671161,0xac6786b0d710d633,0x96201c0700000000,0x300c401100039c7,0xc40e042f0380ed47,0x5019d42600e03800,0x1c0349d19c8070,0x3018451012d00,0x8c01a50dd4c018d2,0x90dc108421084c12,0xa22b045608e2608,0x4213048435211d82,0x1098241525115823,0xa1ac3322ac472b04,0x74358bb287247408,0xe8521ac355621ac6,0x71b3039c7bc0e038,0x300c40110,0x39d1d40e03a179,0xed0380ed17b019d4,0x93a339eb0380e71e,0x9003400380675240,0x711d8000060308a2,0x192d008c01a50dd,0x4c018d291088000d,0x680e0180620,0x88003400001a038,0x1a01a1a8080039c0,0x300ce8c649101a91,0x313404600c036bc0,0x36a3193128864c00,0xce8c70d633cac031,0xa1ac351eb0001a00,0x300c0d01c4011,0xc006800003403034,0x743501000001c8f,0x1244043589a02300,0xc86b19e56030c4c4,0xa1bc4392a0b3a31c,0x3586a35e631bc631,0x8de35186418de318,0xc6f1a9c360c6332c,0x874458c668826643,0xbb43b8d3155d18e3,0x1c5de09b10842108,0x46118a22b0472a04,0x2608421304643522,0xb047288421184b4a,0x1bc4d5121ac6722b,0x485eab1110d62ec,0xacac5a1d91d68da4,0x4321ac355609a1d3]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0xc6318,0xc66590e378c631bc,0x6a70d8318c6f1a8c,0xb20d11e319a19999,0xeed1b5d0f61ec67,0xe08d8000701c0701,0xc0000c0310044000,0xe7034003b47e4069,0x4670100e0680e01b,0x5e019d4261510c98,0x381a06806d780c7,0x483261510c98031d,0x2a6510c04600d288,0x6a600c6948855ce7,0x3a17eb5e75233eb1,0x145da402ed1fb3fe,0x7ddd48ce7cdd871e,0x9d6b5e7483c443c3,0xa54c6730f0be19c7,0xb743d8cf1ee21c83,0x743d87b19e338df8,0x1c07000000000300,0xc4011000680e03b4,0x80c06752519c0e26,0xe039c0001c0348,0x400000300c45101,0x2d008c01a50dd4c0,0x18d290cc03400000,0x680e0180620088,0x35a4020039c0d0,0xda87b0d40406800,0x680e01806248808,0x930bc04600c0d68b,0xd80da87b0d633821,0x7930033a1ec358cf,0x28de031a1ac35213,0x680000000d01c0d,0x1c40134006b47fc,0x1da8bf0d4040,0xd01c0d01c491,0x10d617808c05a1a,0xc679443059d0d633,0xca2182ce87b0d61a,0x8e0b8feb9ce85fad,0x79d48cfac39c7ecf,0xc9f7769d19dd8769,0xdaf3a98887874673,0xb0be19c7b74678f,0x710e36ba1ec3d8cf,0x19c5f40e03800000,0x180620088001c,0xe3ea07034074a338,0x1c4c01c07001a001,0xda8bf20100e00006,0x308a2025a011803,0x4a1ba98031a5219e]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x380e0000e0208,0x2380c039c8240e0,0x68007690281128ce,0x2380c75fd0380e0,0xe0208a2380c06,0xa17ca39467544394,0x2f01217b23581928,0x72a86606222cca21,0xca2190e81c00000e,0x3800038082008e0,0x1ce412006800701,0xe87f2038980300e,0x380003808228800,0x681a85f21c0ed17b,0x21d0fe519d510c0,0xc74a17808c03250e,0x550cc0c44a441c07,0x1c000000000c031,0x44000e72070381,0xa03a519c0e23b007,0x38069008e03,0x8000180c2288064b,0x4023006943753006,0x34a4330070000038,0xe0000e020802380,0xc039c81400701c00,0x480470180701c000,0x1c04114470180d03,0x50be51ca33aa21ca,0x178090bd91ac0c94,0x3954330311166510,0xe510c7dc00038007,0x1c0000c03100440,0xe001c070000700,0xd201000d0006021d,0x422a21930060340d,0x42f90e036bc043a3,0x930ac44392a063a,0x513404600d2896a6,0xc69487f0000380,0x300c0001c041004,0x701807000e018000,0x38089008e0300603,0x8002288e0301a01a,0x517556944d012268,0x18482a10ce1f8188,0x90b2873286e38a07,0x380000340300cea1,0x446228800e0034,0x3b47f406900807,0x1c070340d00daf0,0xcea1300d1300700,0x300c451012d008,0xc01a50dd4c018d29,0xe500007380089a0,0x300cea1004462408,0xe001c070000700,0xd201000d0006d780,0x622a3b900e0681a0,0x1b5e021d18498544,0x32600e944d011803,0x4a25a98031a521e7]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x84,0x210ca1085d147222,0x5a21145144211444,0x6192324610ce10c5,0x12bd14451c82d108,0x671ae10c51471e39,0x232be25c8b8831b6,0x25c7f92313e3fa24,0x3c4b8ff12e3c8fd0,0x4010040006020,0x20088018080200,0x842150200e02a258,0x880191402110fc0,0x8021140211403808,0x2409822210fc0644,0xa9020064500e0109,0x822210c406038065,0x443231513c0489e0,0x32a27aa04c400010,0x8432040100018080,0x80220060200840,0x1084260401c05439,0x1100322548108a0,0x107810a8724c0100,0x4221881c02130444,0x21880c0700ca8864,0x62a2780913c06544,0xf54088c080010842,0xe040100018080008,0x200084215020084,0x213001c050104800,0xc0422803228041a0,0x42a1c9300400c8a0,0x1c0213044400e019,0x512c8c0190a89e02,0x14a1f6018060000,0x6450060200001004,0x180845008421101,0x811bc065580c2220,0x400c04000050088,0x2011bc065588c03,0x8042408842a27809,0x13c0a89ea1c8318d,0x431a86a18cc320c6,0xa18d4350c6b1a063,0x78cc64794431450d,0xe343d643b67a34c5,0x5452912e3f9a209a,0x25d857800044d000,0xc085e00022683440,0x134088a041e0020d,0x46f020007011124,0x48e20886089a030,0x8038082489244d,0x580e89a7840603a,0x26f810bcd0f624cc,0x389311e24c4d8731,0xfc0489a0e23d1261,0xcc49866489b0ce3a,0x838890b12661c498,0xee5da0001ce41600,0x180e0000e0100470,0x1807000e03800038,0x12011c0601cef000,0x89281a0181a020d1,0x8e519d511e44c4d0,0x12268184543323a1,0xc40c944394431e1]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x844,0x2100401082210802,0x422121a8080208,0x826104c892220980,0x1447010040288454,0x44115001111261,0xa909a002238bc130,0x4c1104413042308c,0x86a4511502209889,0xe8bc9826219a2d23,0x3120d510c9854392,0x615887314488c481,0x26110fc9826219a2,0x723114544322150e,0x49856210fc88c481,0x23208848c5114e22,0xa0446240aa21930a,0x86e4d3257aa27915,0x82491563158d5030,0x3c6220c73c4338db,0x88d329f10e710e63,0xce21fc4f45f88668,0xc7120e21e21ce21c,0xc51c4818831fe3ca,0x1fc4698870ce25c9,0xfc4398e710630c73,0x9ef10cf3c338e70e,0x64ac338eb1b65cc4,0xb8ff0ce1cc7389f1,0x461cc738e758e1cc,0x792c421088220982,0x118464352288a811,0x4c61179104c4334,0x56462a219150e48a,0xc11189024c433452,0x462290d512910ac4,0x21f911890246410e,0x920a229c45409247,0x12a5510c98543726,0x992bd513c8ac1248,0xab18ac6a81489304,0x220882608461190d,0x48a22884c6116910,0x4c44f45645443228,0x9854392209886689,0xc8c4521aa2322150,0x2608c821d2314456,0x1ca261510c911d50,0xdc9a64632218a89e,0x4511585116631106,0x39e219d31494f887,0x38873889e8a710cd,0x13e2910f10e710e7,0x1106988db10e20c4,0xbc439883186219e5,0x8670f61cc958671d,0x634c55c4618db12e,0x39c3387313e1cc73,0x8731e48b61ac3591,0x329e1ac4988f0d62,0x2c4986b88931361a,0xea24c358931de1ac,0x39a5a8961ac49447,0xd637c4986b12621,0xc35444986b12638c,0x3588722661c77437,0xd623c899138912e,0x91310644ca786b12,0x653c8989729e45c4,0x994f12619c478e71,0x2621ca73cb12617c,0x478c712653c4994f,0x11e55c4994f12619,0xc4994f0e639c498e,0xf12653c398eb1261,0x9c4994f0ce3ac498,0xef13ea6c4994f29e,0xb1c498ee97ac6328,0xc646d64776598e63,0x110c5b43ec621d65,0x99664376477436c8,0x6f16d968836876c8,0xc310630c6d8971fd,0x90de27c378c36189]) = true := by decide +kernel
theorem c224 : R 224 8 (p64 [0x300c,0x7000003804011c0,0x601c0301c00000e0,0x480470180d00c030,0x10e8c728ceab000e,0x40008743f22a1981,0x8e90b22626809134,0xc22b04742188192,0x88728723f4631bc6,0x318de330c831bc63,0x18de370d8318d0f6,0x86353d155968d2e8,0xd318e61989344133,0x2d1cd10c5d0ee33f,0x56c000200030100,0x4010001004400c04,0x8020080200050,0x880180801808020,0x210880180e7780,0xe01950e490cc1134,0x854392433544d01,0x22680ca866a8663d,0x204010040100000c,0x300040110030108,0x4760401084720323,0xc07010a8960d1110,0x8a20322804221f81,0x4211980c8f01c0,0xd2a1c81044421f80,0xc8a00c0301002108,0x80180e019510c8c5,0x6804d00ca89ea813,0xb210842288f42fd4,0x4bd4218a21ea11da,0x108f51e76a25ea11,0x4510ed14451d1851,0x88308628a3a3ac2,0xf87b12e45c418db1,0x2e3ac2f8671d5116,0x625c7f8971e47a40,0x20080000601800,0x2008801808423b02,0x842370180e02a1,0xc80880191402108d,0x406451488730fc08,0x22210fc064500602,0x801084400c0700,0xca886462b4026806,0x544f540880080010,0x40000300c001004,0x10847204010846,0xe00380a068900180,0x84233019145221cc,0x3f02090020060180,0x841084001c032a25,0x91803195a0100a50,0xeba10842288a42fd,0x44bd4218a108d508,0x4668a39112d10422,0x88a3a30a2110608a,0x3a3ac2f87b12e4ac,0x418da8a5225c7585,0xf0cd116625c4b1ab]) = true := by decide +kernel
theorem c232 : R 232 8 (p64 [0x14a5291,0x8e1ec3b8d30c618d,0x123d3d0f642c838b,0x70c7d490b1b62dd2,0x77cab9ab18e39c63,0x92b2144bcc6350d4,0x318c663108352891,0xcd4378d68b2c8228,0x648a6a5a2c9a90a4,0x3131acc82218c6f9,0x2e6c1a1bd8510c63,0x18c6378d46445438,0xc914c631bc6a4478,0xdf88de6350de3522,0x3c47c1a31c478c66,0x8671ccd11e2c9a31,0xe2189a1ec6788e30,0xa0000c033bc0044d,0x10e2008ec45f03,0xe001c030000702,0x402380c019de0380,0x4200043a1f91447,0x18eb4e0d00c071b,0xc0348e3aad226268,0x91340c22a1991c0,0x62242ca28ca1b919,0xc03001134,0x802380c03800700c,0x1c04480470180,0x33bc030004511c06,0x3a1d8340301c6f01,0xe87f238aab48989,0xa0244d0309054332,0x3a10c40c42439451,0x943720f0000e000c,0x3000070104011c0,0x601ce48203034003,0x80874a33808e031d,0xec067780e003480,0x3808743f2288e031,0xd2a41a0180e37808,0x343f946755a9698f,0x1238818482a1991,0xd08620622a6ca21c,0xa1b93881c0038003,0xc0001c04100400,0x1ce4820068007691,0xf811203898030067,0x7806021045100e06,0x806038de020d4946,0x75580c352d31a020,0x905433240089487,0x840003800300c000,0x1c04100470180700,0xe723f018009008e,0x31d0ec067780600,0x104511c063a1d834,0x301c6f010e87f28,0xceab52d316024710,0x3090543323a10c40,0xc44a99443943722e]) = true := by decide +kernel
theorem c240 : R 240 8 (p64 [0x3,0x18c6a50c649ac322,0x1898d431a8631ac6,0x818c6a522a9bc663,0x23ca218a21e9bc66,0x33d1a62aa2948966,0x54d104d12ec2de21,0x8c211846118c210,0x423084611842118,0x46108821184231bc,0x230851dc08058461,0x1846378463504c17,0x222c59058c230882,0x130460204691221c,0x1118d41184635046,0x118d4118de11ad41,0x18868831fc461184,0x2319268846118463,0x840108c21184610,0x842208461084c020,0xc11846130466780,0xc308c2209421e831,0x8d431a86a18cc320,0xc6a1a94378d69166,0x81a86a1a948aa6f1,0x98c4968862887a6f,0x1a1eb21db3d1a62a,0xa29488664cd10cd1,0xec326631a86350d,0x431986418d431a86,0xb1a06378cc621d44,0x3141bc687ac876cf,0x4698aa887a30e23c,0x6334413443b0ab10,0x8481090240845114,0x4520862408481204,0x248843209822950d,0xd50dc885221bc312,0x2098243354375621,0xcc5b222044429288,0x645115021a525425,0x61cb318de318c6f1,0xa9c320c6f18c6378,0xd461b0631a30b234,0xd910fdd18e27a493,0x4413321dda49ba31,0xc63883c14c350d43,0x50d4318c66310835,0x2891cd4378d4b485,0x6483845b44313529,0x154d4378deb45965,0x210c51431acc81a9,0x1be4b9b0686f618c]) = true := by decide +kernel
theorem c248 : R 248 8 (p64 [0x443f421,0x8a2290bf50d4218,0xa28887e9752ba110,0xfd147221ca210fd1,0x4451120dc886210c,0x51205c98e17c3d87,0x31ee19c838731ae1,0x7c338d688b30e635,0xc3992e3e6842108a,0x2290bf50d4218a28,0x887f1ad2aa110fd1,0x47221ca21fc21fa2,0x88a228e443108628,0xa38f5c2f87b0e63d,0xc339070e635c2f86,0x71ad11661cc6b873,0x25c79c0800100401,0x1806000802200,0x602008401084c204,0x25f4ba05221cc6b0,0xc8a0108a01c041,0x204c111086203225,0x480c04221881c021,0x3044421880c0700c,0xa886462a2780913c,0x6544f54093110fd,0x842288a42fd4350,0x8628a221fc614b70,0xbe1fa594ae88730f,0xe45a5542288862ed,0x43108628952e3d30,0xbe1ec398f70ce41c,0x398d70be19c6b445,0x98731ae1cc972020,0x21c94c00000c0300,0x700802380c0391,0x184007392881c044,0x9c00180e0000e011,0x4470180d0106a034,0x41a1eca33aa37c4,0x985e0242f643f032,0x4085e47421881928,0x8728864360001000,0x1806020080008022,0x6021093c060200,0x8401c0544b011003,0x23c030108a010042,0x21f81c0212044421,0x880c0700ca886460,0x1c085e481350ce2f,0x80c8a2a2780913c0,0x6544f5608ec08001,0x1806020080008,0x20008424f001004,0x221f81c050104800,0xc030108a01c02120,0x4800c041a804221f,0x81c032a259180318,0xe042f2409a86717,0xc0642a2780805288,0x400002000300c040,0x10001004400c0400,0x80180802804400c,0x30108a01c021204,0x4421880c0700ca88,0x64601c085e481350,0xce2f80c8952a89a0,0x244d019513d581ee]) = true := by decide +kernel
theorem c256 : R 256 8 (p64 [0xc03001a0,0x42f0688026816042,0xf00217c4d4ca0300,0x8038088930bc048,0x5e0b42f8b2030237,0x80007010486a4d02,0x21821782179a1e81,0xd0be3a82179a1ec4,0x99db12637c4985e0,0x85e485f0ce358391,0x2617c398ea085e48,0x5f0ce3583888b312,0x676c498ce63c887e,0x84210885fa86a084,0x43f4d299d10bd32a,0x211e50843b50c410,0xe85f0e63dc334529,0xe635c2f86688730,0xe455e1084220c338,0x6f0ce1bc21bc7984,0x21884378730de10d,0xe3cc311063bc4b84,0x31863087f16e2ac7,0x791710625c21bc79,0x84778ef0de3bc8b1,0xaa421084511485fa,0x86a10c514443f422,0x1fa28e4a68872884,0x3f45114451c88621,0xc51471ef85f0f61,0xcc7b86720e1cc6b8,0x5f0ce35a22cc398d,0x70e64b8e88000401,0x40100300c00100,0x4400c04010040100,0x400c040140220060,0x191402110c40e020,0x9026088843101914,0x191402114038082,0x409822210c40644a,0x9038065443231513,0x40489a032a27aa04,0xac842108a2290bf5,0xd4218a28887e844,0x3f451d18510e5108,0x7e8a2288862e4431,0x8628952e8eb0be1,0xec398f70ce41c398,0xeb0be19c75445987,0x31ae1cc971dd443f,0x42108a2290bf50d4,0x10887e9852da1c94,0x510e510fe11e5144,0x511472218821c5ee,0x17c3d8731ee19c6d,0x45290e635c2f8668,0x8730e469810bc000,0xc030217834085e,0xd1004d02c085e97,0xd2c8010bc0603808,0x38088920242f058,0x6046f0380803808,0x2435268110c0e85e,0x7b410bcd0f40e85e,0x5ec10bcd0f624ced,0x8931be24c2f8731a,0xc10bc90be19c6b07,0x11e8930be1cc6b04,0x2f242f8671d41c44,0x598933b624c67352]) = true := by decide +kernel
theorem c264 : R 264 8 (p64 [0x40,0x10040100300c0010,0x4400c0401004010,0x400c04014022006,0x1914019118c0e02,0x902608884310191,0x401914019118c0e0,0x6890260888431019,0x1403806544323151,0x340489a032a27aa0,0x4ac842108a2290bf,0x50d4218a28887e84,0x43f451d18510e510,0x87e8a22888c6ed43,0x1086288dae8eb0be,0x1ec398f70ce41c39,0x8eb0be19c7544598,0x731ae1cc971dd421,0x84511485fa86a10,0xc50887e8443f451d,0x18510e5104511445,0x1c886208747585f0,0xf61cc958671b514a,0x4398eb0be19a22cc,0x3987233e21084210,0x84260980e2a02b59,0x3788561584211ad2,0x10ac2b0842109826,0x42e0a228b8265a,0x41899c876265a8a8,0x5850e442872234a1,0xc8a50e65284a1c8e,0xd084a91010d65126,0x24a6d89229281126,0x24c84292890d61ac,0xa248a42e28511624,0xc4911bd893124e58,0x50be24c49044986,0xb25125002910d650,0xde1aaa27c4989314,0x61ac49242f86b126,0xaa92227187312d37,0xc398b29b61cc7787,0x31de1cc779170e62,0xdc434d70e63dc678,0x871de1cc3f8ef0e5,0x17c7791710e54c67,0x3e712e45c7796712,0xe3fc873771de45cb,0x339312e43c779171,0x2e3bc8b8971de45c,0x438a31de45c8b8a3,0x1de3dc779171de3d,0xc8baaa6040001004,0x100400c03000401,0x1003010040100401,0x84d203000a87202,0x2006450064500c44,0x830381a240982221,0xc406450064500c4,0x4830380824098222,0x10c4064463038065,0x443231513c0489e0,0x32a27aa04f884210,0x8a2290bf50d4218a,0x28887e8443f8c299,0xd147221cc8b4421f,0xa290fe2aa288906e,0xd43108628902e3e3,0xbe1ec398f70ce41,0xc398d70be19c6b44,0x598731ae1cc97209]) = true := by decide +kernel
theorem c272 : R 272 8 (p64 [0x1c0701c,0x1806000002008e,0x3006778067781a0,0x381a021c4c2a2191,0xd88be063a1d80c8a,0x1c002100021d184,0x8a2380c44a90681a,0x31df03b47e406946,0x7546fa5a66c048e2,0xc8e2064a1c808e03,0x11596510e510ca45,0xce727d743d89b0bf,0x4e9870bf1145d165,0xde727bd42f87fa72,0x3bc443c45f74a9d2,0x189b1fe319ddd20,0x54ea7ddd18e339cd,0x8866fe6199989b10,0x638c8b8e2e91f19e,0x45c4dc471748f4e7,0x59633c718cf5549e,0xe0380001806000,0xe020802000e7279,0x380874a33821793,0x63a2c80c030000,0x7010451000d0346f,0x1da2f6041a928ce,0xab01868930bc0460,0x250e410bc9003111,0x665220e0000e0380,0x800000700802380c,0x380e02000001c02,0x288e0301a02226c6,0x1068087461946754,0x43001080010e87f2,0x5018e8b322626809,0x13591840c9022691,0xd08c2064a21ca219,0x10b9cea3a26c2fd2,0x7774c385f873a8ed,0x3b48fdd8887876a2,0x6c61a69d187d1563,0x3c43745987b30ccb,0xc4d8831e5d19e26c,0x7fc479748f8cf19c,0x6d41a00000003407,0xc0310040035a4e,0xa003b50d40406800,0x680e01806248808,0x930bc046021ac670,0x42f26006743d86b1,0x9e56018d0d61a8d5,0x98c631a86a18cc32,0xc687a635231c553,0x50c688a6843d343d,0x353d154d43199842,0xd0f4d0f622c5934,0x3d843d8b71161e9a,0x19c3d343987235c0,0x4000001806020080,0x802200602109cc,0x400c0401000280,0x4400c03010040100,0x1084400c0738bd8,0x1c0d1a1eaa219227,0x8110be1f810a4439,0x87e042a178090bd9,0x1ac06544f544f239]) = true := by decide +kernel
theorem c280 : R 280 8 (p64 [0xc6350d4350d43,0x1986418d4350d435,0xc6b1a06a1bc6a32,0x1db241a218a1089b,0xc6f321db241a218a,0x291bccf9a219a21d,0x85e294a521efa1df,0xa18d291569ea459a,0x45ba455f7a1dc838,0x628465199d87b1ee,0x1ec7b90e2226318c,0x631bc6a30c831a1e,0x98c6a1bc6a445360,0xd0f4c6378d4646f4,0x46f88b0f4d0ce3d9,0xa22c59343dc45b34,0x3d8cf1bc5ce10842,0x19e21be21bc21bc3,0x1852116e18845d84,0x290c71086f0de1bc,0x21bc318522ec7b86,0x70e610de2dc21ec5,0xd8bb0de2dc5d90e3,0x220000c033a1e801,0xbc004388023b114,0x40c0380032280300,0x1a40008743f2008e,0x311164060180000,0x8a2380c0681a343,0xd03b47f40691d151,0xc18930bc0485ec8e,0x2064804701888b32,0x8a32aaa4a8230842,0x10846118420700c1,0x18c9f44231a82308,0xc610882308c23084,0x2308c210042308c6,0x87a231bc231a8260,0xac061846110cc8e2,0x214391189011a521,0xd500000018060021,0x79004701807000e7,0x277018009008e031,0xd0ec060180003808,0x2288e0301a0180e3,0x7808343d91cf55a2,0x4c2f012178184802,0x1791d086206222cc,0xa28ca1b90a81c070,0x300c0001c0410,0x4701807393c80ce,0x87a043a519c10bc8,0xec471031d1640603,0x800d01c041144701,0x80d034687a0768fd,0x810687b28cea8df1,0x26178090bd91ac0c,0x9439042f23a10fc0,0xc44599443944328b]) = true := by decide +kernel
theorem c288 : R 288 8 (p64 [0x854288,0x7e853e84214ea9b8,0x4418210a1d1487ee,0x482846f091713d15,0xc23ca109a11487f3,0xbdc8fe27c227a998,0x47944a971f989f10,0xe3dc4f452910cd1c,0x4f886888710c81d4,0xbc3f8c30fd4aa939,0x16a463cc3f50f0fd,0x23a8f51b22d45c79,0x5132a5429f78ff22,0xce4c7f87f1562ac8,0xb3431fe459839172,0x2c63008001000180,0x6020080008020008,0x4287001c05010480,0xc04228070084812,0x3806544323006,0x301c085e481350ce,0x2f80c8952a89e020,0x14a1ba03800001c0,0x7000070104010007,0x3942801a0480e260,0xc0380e0000e0208,0xa2001a85f21e519d,0x510c0c74a17808c0,0x4a1caa1981888b32,0x90d6800040100401,0x300c001004400c,0x401004010042141,0x80c002804400c8a0,0xc8a0108a01c0412,0x4c11108620322a6,0x80c8a01088620703,0x44813044421880c8,0xa01c032a21918a89,0xe0244f019513d502,0x6b421084511485fa,0x86a10c514443f422,0x1fc615028a3910e5,0x1087e8a43f8aa8a2,0x218bb50c4218a2a6,0xb903c2f87b0e63dc,0x339070e635c2f867,0x1ad11661cc6b8732,0x5c7f800000060180,0x38082008e0300e,0x1ce4fe03000803,0x8089008e031d1640,0x6046f0000e0208a2,0x380c0681a343d03b,0x51d408343d946754,0x6f8930bc0485ec8d,0x6064a1c821791d08,0x7e06222cca21ca21,0x937a21fa10842217,0xea1a82110fd41a81,0x4393fa21ca21fc21,0xfc79421c88620874,0x2f8730cd14a4398d,0x70be19a21cc39167]) = true := by decide +kernel
theorem c296 : R 296 8 (p64 [0x2108452,0x1fc2fd2a586a11e5,0x853e842290fe2ab,0x93bea1a54f08f28a,0x210e44310438fec2,0xf8730cd14a43934f,0xbe19a21cc3918b0,0x2000420060191400,0x15190048000842a1,0x10853e0401c050,0x104800c032280301,0xc021304020064500,0x844310381a240982,0x400803806544b230,0x6328d280805287e,0x8c6318c663110c50,0x6a18d4358d031a86,0xa18cc620c6f1a1eb,0x21db236a29488f18,0xcd0ccd0e6c24a085,0xe0000060181a85e4,0x100085ea754a801,0x13400744d4ee0444,0x9042f24410580601,0x8000380824352001,0xbc06038de020d48,0x9272e24c47058d12,0x617808024010bc90,0x2224c4922d06910,0xfc0806910fc08069,0x10fc06d795a8730f,0xc1a26a19c6b0201a,0xd2a5001518006018,0x1a85e401000d29b5,0x260042f0281a2433,0x300601800210800,0x680654372300c343,0x5d00805288d81a44,0x3f020080201a443f,0x1b5e042f06890cc,0x806800001803000,0xad388006a20a9100,0x2178140d12198180,0x3018001084003403,0x2a1b91806195a010,0xa50ef8100401004,0x100400c03000401,0x4221f81c042a2,0x18104800c8a00c8a,0xc8a01c041204c1,0x200400c8a00c8a01,0xc0d1204c12003225,0x481c032a21918031,0x9513c04029442488,0x7e887e842288a42f,0xd43504393ca21fc3,0x9916887f08f28a43,0xf8aa8a228ed43104,0x4a971fb85f0f61cc,0x7b86720d14a4398d,0x70be19a21cc391bd]) = true := by decide +kernel
theorem c304 : R 304 8 (p64 [0x380,0x300c0001c041004,0x701807394780c0d0,0x2519c047018e8760,0x33bc0703482288e0,0x31d2a41a0180e378,0x8743f946755a969,0xa901238818482a19,0x91d0862062254ca2,0x1ca1b91780004010,0xc030004011c0,0x6011a476040350bd,0x4680c0d42f87e054,0x430134066a1d8348,0x5660323cad4398d6,0x4135087e0622803,0x1c0d20842381244,0x1a019510c91bd5a0,0x1340b2a27aa2792a,0x108441104c108c23,0x21a914472a044131,0x845e441310cd4591,0x8a88645621cc3f22,0xb04462409310cd58,0x9188a43555e442b1,0x87e446240919055,0xa48288ac39502491,0xc4a9544326150dc9,0xa64af544f22b0492,0x2ac62b1aa054c000,0x1085560401000200,0x8000802200602008,0x443f0210a2408038,0xa88602200644a90,0x211402a902150e49,0x8020084431038042,0x6088843f038113d5,0x10c913d513c0489e,0x32a27aa2791b210,0x842288a42fd43504,0x221fc6b4221fa28e,0x4439441144511472,0x2188228e4070be1e,0xc398f70ce36a2948,0x731ae17c33443987,0x231c000000300c00,0x1c0410047018073,0x800700c00200e022,0x402380c018060010,0x70104511c060340,0xd1a1e81da406041a,0x1eca33aa23c4985e,0x242f646b03250e4,0x10bc8e843f031116,0x6510e510c94c0802,0x80010040000010,0x4400c0421278108,0x87e0401080380824,0x90cc88846101915,0x340802110fc00422,0x1f81c02121991108,0xc20301c089ea8864,0x89e070150e480322,0x8a89e0244f019513,0xd513c99108446144,0x3f42226c2f842f84,0x61443d4287443f42,0x21fba17c219c230a,0x254b904c4d8ff12e,0x45c418fee40b1362,0x5c8b882887b0fe2a,0xc4b8ff13620c7f44,0x518971fe25c7f216]) = true := by decide +kernel
theorem c312 : R 312 8 (p64 [0x42,0x6019140015b900,0x44421880c04214b8,0xc070149c404400c,0x8a00c8a010070084,0xc11003225480c8a0,0x1088620703448121,0x7e22f91108620321,0x5c81c0328ea918a3,0x5e02471019514550,0x257318c63198c443,0x1450d4350c9f4d64,0xde681a86a1a86331,0x8841bc687ac876c9,0x68a521c9ad34338,0xe268730e45580000,0x60181a85e40134,0xb0217c4d52a0302,0x26800e02224a6d01,0x21782d0be2c80c0d,0x7010486a4d02,0x54821780c071bc04,0x1a1ec493a7124e1c,0x4985e0242f070900,0x42f26a10c41c4459,0x89314624d5527e06,0x910fc0806910fc08,0x6910fc06d795a87,0x30fc1a26a19c6b03,0x1140680056e00180,0x606a17900470180d,0x42f5260302178150,0xe404d019a8760301,0xc001084702548340,0x32a1b9190d740268,0x165615026406910f,0xc080200806910fc0,0x6d7810bc1a26a19c,0x6b03114000000300,0x60015a7134060350,0xbd4880c085e05439,0x134066a1d80c080,0x42388e044d0680,0x654372315a01340b,0x2b0a811680004000,0x6018080200020088,0x180842870180e02,0xa2180880191e0211,0x4038042408884310,0x180e019510c8c038,0x10bc9026a19c5f01,0x912a5513c0489e03,0x2a27ab03f4631a86,0x350d431986418de3,0x59359a06a1bc6631,0x56a218a21e9bc687,0xac876cf4698aa887,0xa55e219ab3443344,0x3b0b12108a228846,0x9d08411445218a47,0x451c9ed10de3da21,0xc510c5cad51e86f,0x165148431862e742,0x1086288630de4beb,0x125d10de4bc3719f]) = true := by decide +kernel
theorem c320 : R 320 8 (p64 [0x2100300c8a000,0xb0c8022210c40602,0x8401085420301c,0x543901100322804,0x10887e032280422,0x1881c0d1204c1110,0x8620322d380c8a01,0x70084c11003225,0x481c0328ed918a36,0x6024710195145502,0x8300000400c03228,0x2c120088843101,0x8080010853e0301c,0x500880191401914,0x180e01098220064,0x5006450084431038,0x1a24090bf117c888,0x4310190b140e0194,0x7648c51b10123880,0xca8a2a812a800000,0x840000400000a744,0x2248040b08061,0xc00000e0010486,0xa026840b08060034,0xe0010486a02,0x684088e010046008,0xc75c400088001102,0x1a28c87c4004000,0x400080010002000,0x4080602900012278,0x8060000b0c0002c1,0x840000400000a6,0xc405004060806100,0xc001080238406080,0x6001c00108023840,0x88a0128400088421,0x2000060180802008,0x200020080300c8a,0xc04200e02a2180,0x8802008350083501,0x1bc0655806221007,0x104812044421881,0x701c4812044421,0x8810a89e0244f02a,0x27a8829084511442,0x34e84208a2290c67,0x7a28886287221ba2,0x10c510c510c69155,0x1472bf47a1bc5945,0x210c618b91084218,0xa218c3792fac4974,0x43792f0dc7208422,0x882608461190d48,0xa2395022098c4732,0x209821310cd4c918,0xa22b10e48ac11189,0x24c221f9304c433,0x8e6462290d55e910,0xac421f91188c2464,0x125918a22b0e22a0,0x446240aa21930a86,0xe4d3257aa2791582,0x491563158d502c20,0x842bb02008001,0x40004011003010,0x40100020080200a,0x11003010887e040,0x108a0226810a8724,0xc01004221881c021,0x3044421f80c07022,0x6aa219227aa26809,0x13406544f544f238]) = true := by decide +kernel
theorem c328 : R 328 8 (p64 [0x2d3d42f5a3a85,0xfa8738867a89ab37,0x513626c4b89b0ce2,0x6c2f8eba87325750,0xce2fea20c2f8670b,0xe47c718af236a3c7,0xf9371fc32c8b8a71,0xfe288e2000060180,0x59e0001442001136,0x26acd03011340a89,0x602600089a062a25,0x818089a0544b011c,0x2008088f1c65ac4,0xfa0b13e4dc4f91b1,0x3c31c438a713e288,0xf00842108c210856,0x13002144510a2288,0x5c88ab2c4c544b10,0x8561085615804170,0xca2441561510617c,0x5785f1f621cbb85e,0x61e17c5385eb1e21,0xc711c31704210842,0x10ac260042e44159,0x621084250b821084,0x2b09802085c51220,0xab0a8830be2bc2f9,0xbb10e62c2f30b0be,0x29c2f59310e388ce,0xeb513750be31ea17,0xea21ea19c9fd43b8,0x9eb1f50bf50bf510,0xf50ce28ea1dc4dd4,0x4dd44389f0ce4fc4,0xd8db0be17c8f87b1,0xe27cb386717e1fc,0x338eb1d621c73887,0x22c8240806800000,0xc0180056804d018,0x4010040100d221f,0x80daf02178344d43,0x38d6062280d001a8,0x5ea9c060015a0134,0x66a1d80c0600042,0x388e0201a01950dc,0x8c56804d02cac2a0,0x4520d0100d001a01,0xb5e56804d4338e60,0x6034006a17aa5018,0x10bc0a0134066a1d,0x8160800601810bc0,0x4011c0600c030004,0x211c06034032a1b9,0x190d740268165615,0x1f9044d00226810,0x89a0344d8c6a89a,0x244d89f1ac0c02c,0x300160800a8c0600,0x14025530300689a9,0x3406044d01098238,0xc89b1b406044d04,0x4d01084702238226,0x80ca8964648989a0,0x244d059510550264]) = true := by decide +kernel
theorem c336 : R 336 8 (p64 [0x1ce72e3769da76,0x1d893ee876e5c2e8,0x9eed3a25bb1145d0,0xef513631c63d2d97,0x6220c7fc4758c313,0x5d12e20c4193f187,0x127f516625c6b8ff,0x14751fc740421584,0x21084c1584c0084b,0x7c42e0856132d28b,0xa217042130c2b099,0x68760544b10982b0,0x992264481d2897a8,0xafa8fba91a63c38e,0xa29ea4dc678e239a,0x210842108425be21,0x8425b6210842e08,0x42912210a4488426,0x85610991254086a,0x8ae09ca098a031a,0x5ba08a609374b63,0x88c30842b0842109,0x82b098010ac212db,0x1085210b82108c05,0x44b10982b0b92264,0x481d2897a8afa8fb,0xa98a62c37ea29ea4,0x6c678e2314210842,0xe0842b0b82008421,0x704210b8286a210a,0xc2130d1262488563,0x856b43b04a1bc4b,0x8f2086b0e617c578,0x5f1f62698985eb66,0x17c5385f3c661c71,0x1d90004200080001,0x6b88005080c10180,0x2cf0000a2104088,0xe0128405000224b5,0x250524fb249b249b,0x206b545324511640,0x6380072890cc,0x8085e05aba5a2002,0xcf0000a0100085e0,0x5439002178150e48,0x47008020222c4196,0xb2b679c4193b1067,0x5c410d312e29c418,0xa239605ae0d01806,0x16a800051080044,0xd89ab341a044d044,0xd544b044d2433044,0xd044d643b042f044,0xd059512c0c260113,0x411340a896023804,0x10111e38c5789f2,0xb627c8d89f26e278,0x6788714e27c51261]) = true := by decide +kernel
theorem c344 : R 344 8 (p64 [0xb,0x5b96e5a1df2dab73,0x9cb7b96877a89711,0x6d1a622acbb4a794,0xf17639f23ac5791b,0x504cc8898eb14e3a,0xc7d9671c45984210,0x8461085c14451004,0x2108c21084b6c409,0x122144510a22da24,0xc4994e2144530851,0x16d0ee24c4974491,0x44589b15e75cc589,0xa65e26aeb89b14e2,0x6ce59871c47e174e,0x219e22ec37873887,0x3888388ef1061cc4,0x15cf0e620acd8970,0xce1cc338eb0e639c,0x338e315e46ce3916,0x21e59d1391714645,0xc5119a1084c1304c,0x13042108021304c1,0x304c144d10ac2260,0x42b0ac2b09807022,0x68ac2b0ac2601c08,0x9a21100e8aee8fae,0x936e91b13c42ba29,0xc4f8a237ec631966,0x598e6321db391d59,0x68b2cc47365ad663,0xa26f198d45f8af17,0xe3ec8d9771ac41c5,0xf8a71ae288a10842,0x1584265842b00561,0x584210ac21088210,0xacc109968762e080,0x85e211002b08008,0x8b0be9a8afa8fbac,0x53134cae971ea29c,0x418a2344210ac210,0x8561304200851344,0x2b09961704486621,0xacc1584cb43b170,0x40044d108801584c,0x38111e26c63d457,0xd47dd4bb89e64f4b,0x87514e27c511cd31,0x8d4318cce41068c6,0x631a239a0631a22c,0x45847988b11622c4,0xd87711626c45d0f1,0x5e40c7d9033c640a,0xe5926646ebc5317c]) = true := by decide +kernel
theorem c352 : R 352 8 (p64 [0x10,0x842e084ce085c00b,0x825f221099c1099c,0x876288a200b82108,0x42100021101a1704,0x4042f8af0bee5c9b,0x93b0bcd3c2f5e70b,0xe29c338a23562108,0x42109821084bec42,0x5f22108421085610,0x8021085610ac2100,0x10880045704e50,0x49d04eb01a502f10,0x453245116d12fb17,0x4be442108421004,0x289a2e0a26899c12,0xdf17010cc1134428,0x9bc1099c8d225b62,0x2268844044d144,0x1113008e315e27c9,0xb89f3e6279a389eb,0xbe28c5389f144829,0x7bf222f222f222f2,0x19f226f24fc4de49,0xf5ebc86713622c45,0x8670be3ac4559711,0x619c7385f1c62bc8,0xd9c71fcd0c7f5db1,0x4629c7f8a2353a5e,0x7a5e3a85fa85fa87,0x3a86727f50ee27c6,0xb5debb750bf5e8d7,0xbd75ea1cea35c33,0x8d722e27e96eea1c,0xc4f86727e27c9385,0xf0be1cc338d70ce2,0xfc3f8671ae17c598,0x731ae1cc6b235108,0x4c1304c130421080,0x21304c1304c144d1,0x84410ac260ac260,0x1c089a2b0ac2b098,0x70226884403a2bb,0xa3eba4dba46c4f33,0xee8a713e288dab18,0xc659966398c876ce,0x4756599865ad663a,0x26f198d45f8af17e,0x3ec8d9771accec5f,0x8a71ae288960ac2b,0xac2108426084010,0xb82b0b82b0b82658,0x1a544b11842118c2,0x132d0ec0a8962130,0x5104522644cb02d4,0x57d4ebd48d33622f,0x514f51f633c711c7]) = true := by decide +kernel
theorem c360 : R 360 8 (p64 [0x8,0x4213182130426004,0xc1304c6097d88561,0x13021304c643b158,0x561584c038110456,0x10ac200183884403,0xa2bba3eba75ba469,0xb3136e8a7146288e,0x842130426084c0,0x9826084be442b08,0x8215842b080059e2,0xb0b968c22b098070,0x3510585884403a2b,0xba3eba4eb9849b11,0x32e8a7146288d400,0x6018060e000144,0x201c089b1363a818,0x89a0044d02a2580,0x91361980113590ec,0x10bc113416544b03,0x11340a8960244d7,0x8020223c7196b1,0x3e82c4f91b13e4dc,0x4f12f10e29c4f8a2,0x48c21098c1098213,0x26097b88561117,0x4885610ac20017e8,0xac2e5a308ac2601c,0xd44160a21100e8a,0xee8fae91ae6066bc,0x49ba29c518a23482,0x108426584200b828,0x8a21584c17044866,0x2108561304200046,0x11002b09807035a8,0xafa8fba9770bcd6e,0x980ea89c338a22f0,0x210ac21085613042,0x8513442e089104,0x42b305c100113442,0x200561300e044789,0xb18f515f51f752ee,0x279abd2ffd45389f,0x14462c4215842108,0x4c1584c0084bd442,0xe0a51dc42e084c30,0x1512c4260ac2e489,0x912074a25ea2bea3,0xeea469a9123a8a7a,0x91b19e388c580006,0x1805fa000144201,0xc089b13566818089,0xa0544b01226c415c,0xe0044d059512c0c0,0x44d02a25809135c4,0x10111e38cb589f4,0x1627c8d89f236278,0x8f88714e27c51207]) = true := by decide +kernel
theorem c368 : R 368 8 (p64 [0x318c659966398c8,0x76ce4756599865ad,0x663a26f198d45f8a,0xf17e3ee39ceb1ac5,0x5c5f8a71ae288960,0x2100040000c5c4,0x28406080c00187,0x8000510820180250,0x8001125a9282927d,0x924d929a9054aa29,0x92288aa000003000,0x7288e20217818ae9,0x88800c3c00028040,0x3405439001c0510,0x8020080b44196b2b,0x679c4193b1069ac4,0x114f12e29c418a23,0x3c062e0d01806018,0xa800051080044d89,0xac341a044d044d54,0x4b044d2433044d04,0x4d643b042f0680c5,0x44b03098044d0380,0xa01004010168e315,0xe27cad89f6a627d3,0x589e29621c5389f1,0x448fd89ea17b11d4,0x2fd439c433d44d61,0xba89b13625c4d867,0x13617c5fd439d433,0x85f10617c3385f16,0x638c57b539b63fd3,0x58fe28e45c538ff1,0x446d0000300c030f,0xa2100089b135,0x868180d01512c04c,0x1a031512c0c038,0xa01004010168e32,0xd627d0589f26e27c,0x8d89e28621c5389f,0x1446e0000300c000,0x51090bc0088206,0x22080005008088e,0x602178217818a87,0x24602178150bc048,0x5e02008088b1065a,0xc439e710675c4193,0xb1044fc4b8a71062,0x88f7b9ce76b5e8d3,0xa76351d7127e4fb9,0x80ba17bb4e872ec4,0x71743bd3b4ec441c,0x49f746d85f185d0e,0x619c338bf1b7127f,0x51661cc73d4851a3]) = true := by decide +kernel
theorem c376 : R 376 8 (p64 [0x32,0x788312e20c4f8731,0xde1cc438731de18c,0x4187713d92c4f89f,0x13e33c4f886c8e27,0xc4386313e913e27c,0x7789f10e27c7f887,0xc627d221ca78d31,0xe4ac4f88717e27c,0x7588722e3bc3d8ef,0x1e64fc438bf10e3c,0xc8b2932108a10802,0x2308421244560445,0x4044213042494255,0x8047014801104908,0x463e00110401002,0x12a5aaa82aa75aa4,0x6a85cca29aa28aa2,0x88d6908a10802230,0x8491044112420118,0x7800441084849425,0x5804701480122690,0x40084a96aa9e6a9,0x3aa642a16f28a6a8,0xa2a8a230c0001806,0x18f800051080302,0x26c4d8ea06022680,0x11340a01100044d6,0x43b042f0680c544b,0x300e02804400802,0x2d1c65ac4fa0b13,0xeecc4fa6b13c5ac4,0x38a713e289011084,0x50840111849114c6,0x4445404490804636,0x11042121250956,0x11c05200489a401,0x212a5aaa82aa46,0xa98ea859ca29aa28,0xaa288d0000060180,0x636000144200c089,0xb13586818089a054,0x4b011110630801a0,0x31512c0c0380a011,0x20080b47196b13,0xe82c4fbb313e46c4,0xf16310e29c4f8a23,0xbcc6710cf11761bc,0x39c439c441c47788,0x30e620b0d8731063,0xc4b8670e639c338,0x730ce3ac398e7177,0xd0e639c398b71c62,0xbc8d9c722c57cb3a,0x2722edbc8b8a23d8,0x2109826098260842,0x1004260982609828,0x9a21088215856158,0x4c03811345615856,0x1300e044d1088074,0x57747d749b763989,0xe2b5d14e27c511b5]) = true := by decide +kernel
theorem c384 : R 384 8 (p64 [0x2100,0x8255851264402a4c,0xac42200921104c00,0x9840284a202515e5,0x1f652ee54de249c3,0x9453952595bb1411,0x88a010820184000,0x44084090882608,0x420944545754dd5,0x49d553751c194535,0x47d558d120210962,0x5884929445108c25,0x88452b4a2214489b,0x28eeab2a20da1d92,0xca8930bd51048a88,0x311e512e4a8830ce,0x3a9238c578875062,0x1d378866fe33c538,0x871f621d8d200011,0x4a65622008024880,0x2014a202515e53ce,0x583e539e249bd945,0x39525962b0f04210,0x885e8656882108a3,0xb5089b04463882ca,0x5110617c3387e886,0x71d5d1c62bc979c7,0x25e73c7f3778c6bb,0xc97cce2ce4211421,0x11842484a6088421,0x925094c1118a208,0x4000804208846015,0x15d51f553ed52754,0x6e6514d4c9d56ec5,0x5c84210849294c23,0x144244124a3b914c,0x8970ec865441896c,0xa4842488a6118a24,0x4d543542984d2a20,0x915106465441c43b,0x23a38c578871f621,0xcbb8866de33c5388,0x6c9621dbb21e2108,0x42124a5114424418,0x82ca4842488a2188,0x49114451226aa1aa,0x144d2a2091510646,0x544123a38c578873,0x7621cc58866d633c,0x53886c8e21e2b1c4]) = true := by decide +kernel
theorem c392 : R 392 8 (p64 [0x1140,0x1449892a244986b1,0x25978a4a2014a228,0x50d61a8944029022,0x1a24c578931f646c,0xbb89274e24c53893,0x49624c6589314461,0x550d48a0094c5108,0x422b001008451050,0xd54223142945794d,0xd949d91d189314e5,0x3ce519651444a140,0x1294a12880228841,0x435509440290221a,0x515e53ce5276473e,0x24c5396419465945,0x110e5294a8930d64,0xa92a4e5314a89728,0x6b892a20c95272a2,0xca24c33944b52a2,0xc4789329e24ca25,0xc49e4338b32872a9,0x44b8731cd4c8e315,0xe33d418ce73661c5,0x38cf2b633c658cf1,0xc48d88a00a1ac356,0x5ea24355100a5115,0xd61a89440290221,0xa24c578933ce44c9,0xd89272e24c538934,0x9624c65893144581,0x98e219e197e21ce2,0x1ce220e23cc4b883,0xe710e7118625c33,0x8730ce1fc398e70c,0xe1cc738671c62bc8,0xd9c722ce4c51a272,0x2e32c8b8a2352a51,0x1401298a52844210,0x8ac008a20a24a844,0x108e945794f394c,0x591c791314e52765,0x196514449d401294,0x4509402288414495,0x9440290426a515e,0x53ce5276471644c5,0x3932d9465945110e]) = true := by decide +kernel
theorem c400 : R 400 8 (p64 [0x842208824,0x7721223921ac9445,0x4088244f89ecf488,0x244f2108a2288a89,0xe4412279110d6539,0x10a89f08ea4444f8,0xc2489e45115889aa,0x8110a86bc88ea249,0x1544f89aa89f0d61,0xae237aa20c4f926a,0x813580004219d810,0x400060000401100,0x3010040100000005,0x88018084339022,0x26b375443244f000,0x21088843100223,0x99442210a89a0244,0xd62b0a80e6098260,0x9821084210802130,0x4c1584c1584c0381,0xa130461184213000,0x23042b0880209d15,0xdd8d5d235d7e7477,0xdd82e27deb17f631,0x8cb32cc73190ed9e,0xb5acc76a19c69672,0x3ab219c2f867693f,0x15e46d4193f7e63f,0x9dd93f82e3fdeb14,0x4210840088621084,0x5288ac0884260845,0x4944029002388451,0x220022104a8ae,0xa8faa9d6a91aa3b7,0x14629aa32aa288b8,0x9084008862114411,0x1440008821090549,0x402380a4008e0088,0x412a2baa79aa4ea9,0x9aa8ecc518a6a8ca,0xa8a229d0d54402a4,0xa2014014578fb26e,0x469d78a749632c51,0xa52108400886229,0x4453311108a20004,0x4108482a4a011c05,0x200470044209515d,0x51f552354ccd4756,0x28c5354655451168]) = true := by decide +kernel
theorem c408 : R 408 8 (p64 [0x3800000c00,0xe020802380c03,0x9cd3400700084480,0x4762288180000007,0x104511c06001a30,0x1c041a1ec9447222,0x4c2f01217b235ca2,0x1821791d087e0622,0x92887288641ea529,0x4a886a8930d64a94,0x1489437541510e21,0xb4b52952529110e5,0x10d5052a4a92a505,0x44f9437542512622,0xc4592a27ca21a912,0x8870be510e24ca21,0xc4985f1261cc6f94,0x398871ae50de50e6,0x10fe50de21c97285,0x200800000018000,0x1004400c0421a481,0x4010085e041110,0x8a20322804000800,0xa4443220060000,0x2108801800e1944,0x2210ad009a62b0a8,0xe09084212042114,0x4540885408824084,0x8109824884442189,0x842294a8110a811,0x426219c94a84375,0x4088943322a19da5,0xaa0444a21ca21aa,0x1288638c0421a381,0x40000018000100,0x4400c04223a81004,0x21a28110bda1a911,0xda081004219f800,0x14022210c4000,0x84220060038651,0x8842b402698ac2a,0x3c8000100018004,0x10001004400c040,0x200800140220,0x6021007008489e4,0x4421f80c00447328,0x844200e044785f2a,0xc9026a27c9522210,0xc40645151340489a,0xc544156083c00038,0x30000038082008,0xe0300e00000001c0,0x4480470180700084,0x1144742308180068,0xc0701068c72511c8,0x9131340489ac2415,0x13c8e84310311494,0x4394371ee2108423,0x842288a8110a811,0x481084212445408,0x8540882108456226,0xaa0441091159252a,0x442a0e944322a04,0x85ea873694399437,0x54210c48e746d1d0]) = true := by decide +kernel
theorem c416 : R 416 8 (p64 [0x10,0x80000602000d1004,0x4421880c04000800,0x1c05008801914020,0x8020080381a2401,0xa22210c406450000,0x84220060038651,0x8842b402698ac2a,0x39c000108018080,0x22690044421880c,0x400080200000140,0x2200602000700848,0xee4400c8a0100401,0xc0d120489e444218,0x80c88c6004473288,0x442151340489ac54,0x4154080cc6318c66,0x4454481450cd4cc6,0x318d10cd0318c633,0x223a0c6343d87ac8,0x8e887e8a4478c668,0x6718e3ac438862aa,0x10040100400c0,0x8022006021004,0xe02a218088019,0x1402008038082409,0x13c8884310191402,0x845d50381a2409,0x13c888431019118c,0x8de65108842a27,0x80913d8a89ea811b,0x2108421a9a217ea2,0x1ea10c5144351439,0xa6a221b4b44228a2,0x8cfe2aa11755da84,0x4f84314481742f94,0x70f621c4f845f87f,0x10d63c2f8671ae50,0xc438d710e4b8f601,0x40000000c00008,0x220060200803808,0x5443020888475019,0x14021000000a0110,0x3000001084400c0,0x70ca2110856804d,0x3158540684080000,0x400080200020088,0x180843510010803,0x80a0208884510180,0x20080008422006,0x222c2f51088801,0xc088b0be51aa2192,0x27911086203228a8,0x5e0242f62a19aa19,0x90d810040000000c,0x80220060210d,0x3c08038085443020,0x8884510200042000,0x5008801800400042,0x11003001c3288442,0x15a0134c561501a7]) = true := by decide +kernel
theorem c424 : R 424 8 (p64 [0x38004000,0x38082008e0300e,0x1c0448047,0x18000000701068c,0x64511c806912511d,0x88c3289a0244d647,0xf94435608e843194,0x43b4710587410844,0x314211a741d08628,0xa2218a1087221ba2,0x10c514421c884210,0xc62cb9d0e61093f0,0xee21c9fd624fc3b8,0x6f16e1dcef743b18,0xa21091748485e486,0xb254088510910484,0x2288a88244288488,0x2451150221511490,0xd750bd4489aa8830,0xd550cc9135d1a653,0xc578873e621d3588,0x679e53c53886cf62,0x1c6520c210917484,0x2435929843288488,0x2421144544121944,0x211445308851150d,0x74a244d544186aac,0x1226ba929e2bc439,0xbb10e62c433cb29e,0x29c436b310e328ec,0x8000001c00000e02,0x802380c03800d00,0xed357022519c047,0x18e8e2003800038,0x82288e0301a85f2,0x511d887f285e0242,0xf646b9443544f944,0x394431d303800001,0xc00000e020802380,0xc039cd5c00000120,0x11d88a2060000001,0xc0411447018006a1,0x7c94476250bc0485,0xec8d72886a89e062,0x292887288638e040,0x1000000030000200,0x8801808435502008,0x200e021510c0822,0x2114408001000380,0xa011003228000004,0x211003001c328844,0x215a0134c561501c,0x50000e000c00000e,0x20802380c038000,0x70112011c060,0x11447422c818,0x68d2511c8944d0,0x1226b09054227c73,0x3114944394371b0]) = true := by decide +kernel
theorem c432 : R 432 8 (p64 [0x4c1304c108,0x42108401098260ac,0x260ac23300e24411,0x982108466500410,0xaca22a20895823a2,0xbba75ba7cb8fcc51,0x8a6e6bf10e328cdb,0x18c6445e59912f8c,0x643bb72cca3a20da,0x22c7589710625acb,0x88b12e39c418e315,0xe46ce340a7de28c5,0x36cad7638c651730,0x380000000001c041,0x470180739b2800,0x24023b1144000,0xe0208a2380c00,0x352511d887f285e0,0x242f646b9443544f,0x944394431a443634,0x2108442fd443d421,0x8a2886c2d7daea10,0x872221a21145ada1,0xe44227c218a28e8,0x5f28e21c4f845f87,0xf10d64c2f8671ae5,0xc438d710e3c8e28,0x842108c21084c118,0x213042608561099,0x68d2232842130421,0x3046010563288ae0,0x958239d15dd1f5d2,0xedc7d617c5373558,0x871946554a544b54,0x4986b286ea849525,0x29512e4a94375424,0xae49510624c33867,0x25441944b54a25c4,0x9944b8932872a883,0x893f28970e639ab1,0x1c62bc679c719cf9,0xcc38a719da5c679c,0xf19e9891d8842108,0xc21084c118021304,0x26084213046544b1,0x8421098230082b1,0x9445704ac11ce8ae,0xe8fae976e3e30be2,0x9b9a4c438ca30c00,0x1c002000001c041,0x47018070000000,0xe022402380c001c,0x606800701068c645,0x44723900d224a23b,0x1289a0244d647f03,0x2512d5823a10c40c,0x47a510ed1c4161fd]) = true := by decide +kernel
theorem c440 : R 440 8 (p64 [0x7,0x3800001c041,0x470180739b6800,0x7381a001c043a1f,0xc80e23b000000070,0x104511c060350be4,0xa23b1285e0242f64,0x6b03250e550cc8e8,0x4310311e94439443,0x2091084211842109,0x82300426084c1084,0x2608ca1084c1084c,0x11804158ca22b825,0x608e745774dd74bb,0x720785f14dcd3e21,0xc651801084610842,0x10ac260042158426,0x84c1584c0285c30,0xac23495126228856,0xb36b15a512c52896,0xa883a8afaa83a403,0x13629ea3ee9a6c67,0x8ca3662608421084,0x2130460084c636b1,0x842128421084260,0x8c0208565115c12b,0x473a2bba6eba62b,0x8bdc2f8a6e6d310e,0x328b90842b084215,0x84c1080210ac210a,0xc26084c0285c88b2,0x54a228a512d51065,0x12d5a8afa9c7a3ff,0x13629e9abe9b3c67,0x9ce2ec0700000380,0x1c04100470180,0x739b380000000e02,0x1d0fe4023b000000,0x70104511c060350,0xbe4a23b10fe50bc0,0x485ec8d72886a89e,0x474218ca21ca218f,0x1084213042e08466,0x42608421084233,0x2801084210840208,0x565115c1288e8aee,0x9bae93ae3fb0be29,0xb9b1c518ca2c4260,0x9821084210982300,0x4260982b098a8962,0x6084c1084c118041,0xaca22b825608e74,0x5774fb74bb71fb85,0xf14dcd8621c65181]) = true := by decide +kernel
theorem c448 : R 448 8 (p64 [0x318c8dac632,0x23b2cc86f1b58c6e,0xf1a5bab18c86ecb3,0x21bc516319488edc,0xd90de36c8b88ecb3,0x231c4b8db27e23c7,0xf644bc4378db1fe7,0x7d86d5084210873a,0x90fe1a846192686e,0x28423488ce882108,0x7221106088971851,0x8b6887b19e21e23,0x6a21ec4b70a7a108,0x4211a7435086316d,0x10c50843910dd108,0x628a210e44210862,0x8a39d10e108bf0ee,0x21c9fd624fc3b86f,0x16dd0ec5a4421184,0x2108421180213042,0x608421304a109821,0x8ca108426080455,0x84a811d15dd9add2,0x35d9cf514dd75621,0xc651661084210842,0x318021084610ac22,0x44b1084610842000,0x423184233280010c,0x2511115d11f512ed,0xdc5114dcd4e21c6,0x516c108461084210,0x8460084c10ac2132,0xd0ec4a8962108ca1,0x842608045584a81,0x1d15dd9fdd235d23,0x7514dd75621c6516,0x8108421084213046,0x84c608421084c1,0x1942108421304601,0x42b288ae0958239,0xd15dd375d315c80e,0x17c53736f8871945,0xd842130421084260,0x8c01084c10982109,0x8230082e44551056,0x1704cb36b119512c,0x8a88a25433242f74,0x5774e37209736d89,0xb14dcd4621ce71ae]) = true := by decide +kernel
theorem c456 : R 456 8 (p64 [0x294a501481094c5,0x435912501294e055,0x25480a40a4c12992,0x1298a00800010445,0x14460252d654165,0x3ee53161a8d19453,0x949b953319b52a4a,0x87325221cc3f9299,0xe64a53815435549,0x5282a4a96a525224,0xa44950d54886b175,0x50d550ce50e64e94,0x3993a3bcb595b3ce,0x3bcc594e33e3bc53,0x8ef2763bd3320052,0x94e0552549489594,0xc92a1ab7f54a3baa,0x508ef1e546945d54,0xa2eca4a7498a4495,0xd55a86b1054c86a,0xa8832897274a25e2,0x1dc9d1c65ac67a0b,0x19e46a2519b19e29,0xc6793719e9991ac3,0x586b25004286b225,0xbfaa1ac492449882,0x286aa92a2ea80200,0x4143586a056890,0xd620894c86b0d550,0xce1a821a93808932,0xd624ce5a5b31624a,0x23892df624c53893,0x26e24d3322702008,0x180000100500800,0x20080234dec08260,0x824008000c04010,0x4c00804100401880,0x23006238108af095,0xb0af3044386ef146,0x29c2328d6a10846a,0x1fa21ca2084234de,0xd18441110510443d,0xc42fc469443d8671,0x7dd1e62bd67afb1e,0x50fc736eb14629c7,0x98ca2d40000c0000,0x802804001086f60,0x9a01000019517,0x404010062008c018,0x8e0425ac282c2fac,0x10ee1bcc778a70a6,0x62d0a52950d74a92,0x912e2a4a52a1ac5d,0x54952c2a4a929125,0x324a8670d64886b2,0x85f0d550ce50e64e,0x943993a3bcb59f73,0x763ba1b986dce3bc,0x538ef7d63bdf71e5]) = true := by decide +kernel
theorem c464 : R 464 8 (p64 [0x425008a538d1435,0x9101286a290942b0,0x46510022008a202,0x52d65416526e5236,0x1a8d9945395db953,0x31424210e3d0e438,0xd4411a70e8847944,0x22da1cdedd089b08,0x628883ac2231c416,0x1ae8e315e4bd3192,0xf235178d78a314e4,0xbc6518001800d000,0x380886a02001a3,0x43d000083034041a,0x848820203404000e,0x437b020802300401,0x1c2441068980711,0xf4913410ce2bc33,0x9f313e4dc3345b0c,0xdc5c518a70ce3290,0xe80c030340000008,0x6a020010bc0606a1,0x7b8701a1ab7f0180,0x700082008020080,0xe122080980709a04,0x3396b0ce4dc4fcc7,0xcd15c3371314629,0xc33a663a44c10882,0x209821090d48a22a,0x441318716441311,0x3dc49084661510c8,0xa261588724866444,0x356fa442b1087e44,0x623092045115872a,0x446230a88a26950,0x72a27915823958c4,0x935408bc00068000,0xc034350100085e,0x6a17b870189104,0x48660001c030104,0x10040101c412208,0x184c0388a1340867,0x15e19c7d89f2ee19,0xa29866e0e28c5386,0x71947c01a0034000,0x601a1a808006a2,0x6b870001a2441010,0x1a00006020802008,0x20384882061300e,0x2284d0219c578673,0x9627cf186689e19b,0x858a314e19c651da,0xc6220c73c433c4a7,0xc439c4398638a44f,0x7078867888788738,0x8731471488388db1,0xe20c4bc43986310,0x618c438670e619c7,0x58db0e63cc9f8971,0xce19c398e713e2cc,0x398e71ce1cc3b234]) = true := by decide +kernel
theorem c472 : R 472 8 (p64 [0x190040000428,0x820008019140210,0xe3c0803808240082,0x4006401000680480,0x800200401180200,0x803118b82115e13e,0xe151e126f03a628c,0x5384651d10200800,0xc00214041000421,0xc78100d010480104,0x8010040100d00900,0x1008020042118020,0x803118a82115e12,0xb6159e13af039e28,0xc5384651b8528425,0x8a538d54355494,0x49400a4494a15950,0xd4521104c008d252,0x88011004510128af,0x295b291b2a6b0d47,0x2ca29ca92ca328c6,0x8108020000214041,0x4001a01200200,0x8438f0200e02090,0x2090019118c0801,0x460080200c4626,0x84578547863f849,0xbc0e38a314e11946,0xe5087221fc39443f,0x8210e3d1a4411043,0xa1fba188469445dd,0x6110f619b1174798,0xaf59ebec799d71cc,0x70c51a271e6328b7,0xa94a872a92948849,0x4a71aa86aa92a505,0x224a943954952829,0x1288aa86aa9415a8,0x6aa867287329424e,0x8ef15e46d478ef4d,0x6538df8ef14e3bd2,0x58ef1947641a0034,0xe0221a80800,0x6a26b870011a2441,0x101a02000721bd8,0x1040118020080e12,0x208344c038887a48,0x9a086715e19cf989,0xf26e19a31866e4e2,0x8c53867194800000,0xc0021404100042,0x1c7801a012002001,0xa029c08008020842,0x3006200803118782,0x12d613ce12760e47,0x36e28c538533182]) = true := by decide +kernel
theorem c480 : R 480 8 (p64 [0x4610842108c2308,0x40108c67322118c2,0x6088230842308c23,0x800108801304c24,0x330209c1222ba272,0xa24ea11ea1cfc2f8,0xa713e328cd98c631,0x8d6639867326643b,0x6422db0c66798843,0x1910511061dda18c,0x578631f618cbb476,0x3b62fc5392f19453,0x44610842108c2308,0x40108c687a2108c6,0x118463504c110461,0x846118461000211,0x26098486604138,0x2445744e5449d423,0x9439d85f14e27c65,0x1be1184610842108,0x4200846118463399,0x118868670f446108,0xc211846100021100,0x2608980138244574,0x45144e34237439b8,0x5f7b627c6519c020,0x40100000000100,0x4400c0421ce81004,0x21cd80003200e028,0x1a222004010a4439,0x87e04111087e0322,0x8000108210880180,0x5108842b4026806,0x5441540798421084,0x6108c230840108c2,0x118ce64461304486,0x62108c2308c23080,0x109840098261300,0x413824457447d44b,0xb4235439585f14e2,0x7c651aa118421084,0x2308c210042319cc,0x884230982208c210,0x8c2308c200042200,0x4c130980209c1222,0xba272a24ea119a1c,0xbc2f8a713e328caa,0x1084228885fa897a,0x84314510e5508439,0x112d108a28a21147,0x46144220c218a28e,0x85f0f625c4184318,0x6312e3ac2f8671d5,0x1e8971ce25c791b7]) = true := by decide +kernel
theorem c488 : R 488 8 (p64 [0x63190ed8c672d68,0x76ca3acc876c632c,0xcb43b6521bb18c87,0x70eed16596877165,0xd08ff6b3a30fa25c,0x392159e8971ff82e,0x66318c63598841a1,0xe9990ecd08b66350,0xcc6210c6611893f6,0x86315e18c8d86323,0x61fa478a314e4bc6,0x5141108421084213,0x460084c10ac2132,0xd0ec46544b109821,0x982608c02084c13,0x465125612a02b3a,0x2bba3eba46b922ea,0x29bb19c438ca33e8,0x42108469d27e0e84,0x318b688628421c88,0x6e8843145110fd0e,0x7421086316dce65b,0x83a54523bc9fd62,0x4fc3b86f16dd0ec5,0xfc4c108421084260,0x8c01084c10982170,0x4c118041084c1194,0x415842608cc544b2,0x4495be202090bdd1,0x5dd695c905ce8e28,0xc53749b8871946b0,0xe001c0000000380,0x82008e0300e73a30,0x67034003b4e84,0x8901c47600e0010,0x82288e031d0ec000,0x38089288e452d5ba,0x247103090543323,0xa10c40c47a510e50,0xdc8204c108421084,0x2608021304260842,0x3008210846628821,0x84665144912b6c4,0x242f745774c5723,0xf73a18a314dd3e62,0x1c6517e739ce85fa,0xd45f763588bee73b,0x4ed45f745d7622fb,0xb5ad3a918e33c37c,0x4758d330d6cc2f86,0x71a5d0f710e636e2,0x18ba1ec5d8b3a198]) = true := by decide +kernel
theorem c496 : R 496 8 (p64 [0x2108862842,0x34e83a10c5144431,0x4210e87e886e8843,0x18d28451d17d1083,0x798431862e744384,0x254c3b88727f5893,0xe8f4378b70ee77ba,0x1d8d80842b084215,0x84c108021584210a,0xc26084410ad61704,0x44d00984001c26,0x33c070222c4d8c7a,0x8afa8fba9e313524,0xe9d6ea29c4f75e34,0x4842218a1087221b,0xa210c51444314211,0xa441108628a21118,0xdce8c718e116dd08,0x6318626a227bad44,0x249c3b9df889b88c,0x30ee20c93743b1b1,0x42108863a73ab83a,0x116d1444314210e4,0x43744218a1088db4,0x745f74211b610c51,0x473a25c210c61dc4,0xb5c7ac49f4437876,0xe87631e000340000,0xed1004d02c0d000,0xe0221a809a0,0x580031810bc00742,0xf8be0412511c9a40,0x701122644d321,0xae804d038480344d,0x42188388f4358bbc,0x90a0e0fd01c88620,0x401c88620401c886,0x20729d0de1881c47,0x623f8188a01c0039,0xceac00001da2008e,0x300e00000028047,0x180018c0d008461,0x1c80014423992700,0x8e05950b46905885,0x50844314211a741d,0x8628a21d3a1d17d,0x10de45a210c62dc5,0x1451088634745f74,0x20ea610c618a28e7,0x44384218c3b886b8,0x7588e28f4378b70e,0xe28ba1d8ed810002,0x10040004011,0x3010874e002100,0x70140411108a2030,0x83010041a80700,0x8461108001442220,0x701ca8964811108,0x6203228a89e0244f,0x1950cd92840c20b]) = true := by decide +kernel
theorem c504 : R 504 8 (p64 [0x461,0x1846108421084010,0x8c2308c230982e01,0xd0846108c26080,0xd084400844c0091,0x34488ae89368bde8,0x4d2877314629c4f8,0xca32a6318c63445e,0x2386318cce234c88,0xb0ce17b222c338e7,0xbe19c7588b1862b,0xe8d9c718533c6176,0xf14629c7f8ca2b82,0x108421085c144510,0x421084210982043,0x510a22885116d126,0x248851144288b126,0x24c4988a288b1262,0x28a22c4d96b3ae62,0xc4d4cb135dac4d8a,0x713713cc3ba63e88,0x87e84210885fa86a,0x8443f772edd0844,0x3f85eed51087f1e5,0x876a18821d0be1c,0xc3384318630e635c,0x2f86688731ae1c8b,0xf0ac215856158562,0x5842b08421584211,0x421584260b82000,0x42200561000c47a5,0x616aa9ead8eb2ac4,0xd49ba757aa5f8abe,0x2f40000c00000802,0x80401808443f0010,0x20040111000006,0x200853b30100401,0x880230062381096b,0xa0b0af304978753,0x14629c2ab8cd08c2,0x1084211846108021,0x8c6108c6a08c231,0xa1e8982001021100,0x2308c61304486601,0x3051140807217c59,0x244d1222ba271a12,0x7a1d8a1d3c518a71,0x3e328f0010002000,0x10040004011003,0x1087620000c8020,0x8443f0380a02088,0x8010803804240888,0x4310180051088401,0xc085e481350ce2f9,0x11086203228a89e0,0x244f019510558217]) = true := by decide +kernel
theorem c512 : R 512 8 (p64 [0x1c0000000000e,0x20802380c039cf0,0xc007000874804762,0x288000001c041144,0x701800680e020d0f,0x64a2391126178090,0xbd91ae510c10bc8e,0x843f944394371e74,0x210845110bf50d42,0x18a28887e84228e8,0xc288728843f45108,0x722188431451d0be,0x90e619c218c31873,0x1d617c338ea8f439,0x8e70e63c8d2a94a5,0x2956b43554952829,0x1286fc543786eefd,0x4a5494a443794375,0x414a92a4a9415094,0x37542519d5254339,0x43952250df92872a,0x943956a50e558943,0x786f16e50de50de1,0xc650ddd0ec8f490,0x810909120a22884c,0x1150dc8a21a0a222,0xe3c982433c47954,0x3754375437222118,0x550dc88846151144,0x42998914c648a812,0x1bc5786f2361bbc1,0x4e247628d1386f19,0x61bd312222109084,0x352288a21084c120,0xa22886511ca89645,0x1217aa199150dc90,0xcd50dc8e84615437,0x24150cc8a8664873,0x15e1cce38969be1c,0xbbf8a344e1cce787,0x34c47aa5286b2942,0x1bc359435943586b,0xd650d61bca10d65,0x686b271b12650d61,0xbca19c49932b892c,0xbe50d62ec3586b17,0x61ac3586f0d710d6,0x1bc35c4a78af2367,0x1a6d23729e89ca7a,0x4b29e32ca7b6e4b2,0x4c10842609086a45,0x11442620a8724510,0xd0511d06f6a2288e,0x544122a1b9220aa1,0xb91d087ea86e4742,0x1faa20915824398a,0xf0e671c434d70e5d,0xec518a70e632c39a,0x624106318c635988,0x418d4b3bb318d664,0x11c661108c368631,0x5e18c658632361fd,0x6bad78464bd31121]) = true := by decide +kernel
theorem c520 : R 520 8 (p64 [0x4c1304210,0x9821084010ac235b,0xc265a1d898a8962b,0x98c108c21180415,0x856132d0ec4a8964,0x86bc12b027457748,0xd748d727b85f14dd,0x1f621c651c6318c6,0x31acc430c6f63c63,0x1acc73b8cc6b1687,0xf15e1fdc593f2ee1,0xfdc58bf1f635c651,0x10108421304c1084,0xc118021098260982,0x1704c1180410b826,0x8cc51056172d0ec,0x4cb36b11994544b2,0x4224c4512a198a22,0xba2bbaa0b93cb9e3,0xc4d8a6e95b10e328,0xfa81c07000000000,0x70104011c0601ce7,0x8e0701c03380874a,0x33821791d8000000,0x38082288e03000d0,0x1c041a1ec9447222,0x4c2f01217b235819,0x2872085e47421f81,0x88f4a21ca1b91208,0x4210842144500842,0x1084213040208421,0x198a208421199451,0x224c451005115d15,0xdd275c9ddcf1626c,0x5376698a31945d40,0xe0380003804,0x11c060000701c00,0x1c02288e0300040,0x8749447623a834,0x444d8c20d010e8c,0x328cea8872262680,0x913591840c902269,0x1d08c2064a21ca21,0x903b9ce744d85fa7,0x8ae9870bf10fdce7,0x69da742ec443c43f,0x76a26c61d3a30c63,0x8cf10f11d630cc35,0xd713620c79743d8c,0xf1363fe23cba1ec6,0x78ce38421084210a,0xc260ac2600421584,0x2e0ac260ac260142,0x1704c3495126228a,0x512c5116512d58d4,0x57d541d27589b14f,0x52b74f0e33c65199]) = true := by decide +kernel
theorem c528 : R 528 8 (p64 [0x100000000200800,0x80220060210f540,0x1900421e981c05,0x104440000200800,0x8422006039cf440,0xd2884421488730f,0xc08542f01217b3ca,0x89eac0ea08c2308c,0x2108421080211846,0x11846130460201a1,0x8c21184c1001a10,0x88010880244d1222,0xba24da27ca141a1e,0x7c518a713e328c81,0x8c6318d11788e18c,0x633388d3222c3385,0xec88b0ce17c338eb,0x11630c57d0796e30,0xa818c2f3628c538f,0xf194544421084210,0x84c1004210842109,0x8201042308465104,0x23084651224c4512,0x85115d15dd315c9f,0xdcf2e26c5374e588,0x71945d110fd08421,0x10bf50d410887ef3,0xde6a1cf2d10e510f,0xe10fe3ccb1421c88,0x6208742f8730ce10,0xc618c398d70be19a,0x21cc3917e0380000,0x688a0001c04100,0x47700e73c9001c00,0x2112011c0623c000,0x70104511c0601,0x701c0449447321,0xae804d33c064a1c8,0x344742188188f4a2,0x182c3d621098c108,0x42008421304c108c,0x211804118561304a,0x20ac2b5a348ac260,0x1c48435e0950cc4e,0x8aeea82e4fae7930,0xbe29ba3ec438ca33,0x80000000000ab700,0x1000388a23816,0x1c089609288e04,0x4586bc01340e4a1b,0x808e07219c578679,0xe66192b86714e19c,0x7d8bb1c619c711b1]) = true := by decide +kernel
theorem c536 : R 536 8 (p64 [0xd221f8100d221f8,0x100d221f834ad439,0x87e0d1350ce35818,0x8a035a7f6003f900,0xd42f2008e0301,0xa7e2fa40001b4085,0xe050344d43300000,0x2108e030005108e4,0x435d009a05958540,0x8fc1a443f0200802,0x806810bc1a26a1,0x9c6b031140680000,0x2b4e2680c06a,0x20be700006d02178,0x140d1350cc000008,0x423808001442390a,0xd009a059585407a0,0x802008020080200,0x802200602110,0xfc08019007010a88,0x6041110020080380,0x82409822210c4064,0x500802110c40e068,0x9026088843101914,0x1442210a89e024,0x4f019513d5022e44,0x3f443f4210885fa8,0x6a10c51444614521,0xfb9e3a21fc399168,0x87f087f1e508862e,0xd43108628a3a17c3,0x986708630c61cc6b,0x85f0ce35a3d0e635,0xc3992e3be87ee887,0xe87ea8421f9bf184,0x418210ec510fdce8,0xd0e6e122e27b8984,0x79451eccb7422cec,0x3f73a189f089efbe,0x11e514744f88713e,0x10c618c435df13e2,0x1db544438d710c84,0xdf6c3f8c30fdf5be,0x9916f9e3cc3f7cb0,0xfecebe37c322defc,0x797b32ddb6c7f917,0x1fe3ccb196322d76,0xc7f9171c5eac8bb5,0xb22c6321084220c3,0x386f0ce1bc21bc79,0x8421884378730de1,0xde3cc311063bc4b,0x86f16e2dc21fc5b8,0xef22e20c4b84378f,0x308ef1de1bc77916,0x34a04000843dd020,0x80000001004400c,0x421ed81087b2000,0x1080380a02088801,0x8a01eb810a8724c,0x8038042608884,0x31001442220a89e0,0x244f0195105501e9]) = true := by decide +kernel
theorem c544 : R 544 8 (p64 [0x20000000040,0x10001004400c0422,0x8008401c050104,0x4422880004010001,0x84400c004455108,0x8845f038111617ca,0x35443244f22210c5,0x50bc0485ec543354,0x331f802008020000,0x100400040110030,0x100401087ca04221,0xf81c041204866444,0x23080c88a2002100,0x4010887e07008486,0x644423080c002884,0x4421881c089ea886,0x489ea89e0244f019,0x513d513c92908421,0x118510fe26c2f842,0xf8461443d4221fa1,0xf2a21fba17c219c2,0x30a228ba26c4b883,0x8c31e658b9ffc4d,0x8ff12e45c418ff12,0xe3fc4d8831fd1146,0x25c7f8971fc80008,0x10000008020002,0x880180843e5000,0x6401c0501044400,0x401c02120444218,0x80c0028844200e04,0x2f2409a86717c064,0x51513c0489e032a2,0x7ab03b2070000000,0x38082008e0300,0xe73ff0000e703409,0x1c4760000000e02,0x8a2380c00352511,0xd8942f01217b2358,0x192872a8660623d2,0x8872886380842110,0xfe17e9fdc3508f28,0xa21faa108a43f73c,0x5d434ff611e51442,0x1c886208742f8730,0xce10c618c395e70b,0xe19c714439872318,0x4000840008001fc,0x90044421880c0421,0xfb800843f5020003,0x200e028082220040,0xe0109822006450,0x80200e068902608,0x8843101911c40051,0x88429788091c406,0x544154086c10bc00,0xd42f2009a05,0x810bdf9beb000068,0x5e089a003a26bc50,0x222482179217c410,0x38082435268,0x160000e02224c492,0x691126178090bc1c,0x24010bc9a8431071,0x1e89314624c7724e]) = true := by decide +kernel
theorem c552 : R 552 8 (p64 [0x46,0x118461705c343d17,0x51145c108421084,0x2271821384240840,0x58422005c113002,0x7050be38c2f8e310,0x671c2f5230bdf3c2,0xfa270ce328d798c6,0x318dcb21cc360c63,0x32c87321df311e75,0x893fc87f15e1fc8d,0x91b2361fd9db3b97,0x635c651271304210,0x8421098230042609,0x8260982e18041084,0xc11990f544158426,0x8cca2a259244af5,0x1010485ee8aee91a,0xe51ee7c714629ba4,0x6c438ca36e2308c2,0x1084210840108c23,0xb86732231390ce3,0xa88c21584260b860,0x422005c1122080,0x9c142f8af0be28c4,0xf9c70bd46c2f7c30,0xbe89c4f8ca380030,0xc0d00000021a808,0xb021780c0d42f70,0xe0343580a0301007,0x10041004d308020,0x38488202601c244d,0x43396b0ce46c4f9,0x1b0cd45c337bf146,0x29c33aae3d823084,0x2108461184200846,0x308c6a0982001021,0x100260891040260a,0x228100e42f8b2489,0xa2445744e3428743,0xe544038a314e27c6,0x5199020004000002,0x80008022006021,0x100c004200e02808,0x2221144003010041,0xa807008461108001,0x4422212a40e03951,0xc9022210c5513c0,0x489e032a19b25081,0x83e6210842609821,0x982300421304c13,0x421304601042e28,0x82e4458eaa896488,0x2a88a25433242f74,0x5774e3728573ff89,0xb14dd00621c651a5]) = true := by decide +kernel
theorem c560 : R 560 8 (p64 [0x846108,0xc21184281a0108c2,0x1184260800d08463,0x8463784c1001117,0x5164422004c11004,0x5f224457449d45a5,0x429f43f58a314e28,0xc651a71084210842,0x108421098211810d,0x44210ac21098286a,0x21084286a2008115,0xc126c13e40a740fc,0xc114c149628c6516,0x108c21184230842,0x3084230844308428,0x1e210a0688421084,0x2108001084260802,0x2081144171c126c1,0x3e40a6c0fc414bc9,0x1946184211846108,0x4210802118461088,0x211846130460200e,0x108c210002608910,0x40489a24457448d4,0x65f448d459db3b14,0xe27c6518201800d0,0x21a8080b034,0x687a0000c0d00d0d,0x6058008001002009,0xa600802038401300,0xe12268219cb58677,0xbe27c9b866a6619b,0xef8a314e19d571d0,0x118c211842308501,0xc021184611846130,0x4006846118de1184,0x63784c170080445d,0x4591088013044662,0x22f71222ba246a2,0x4a14ba1f6c518a7,0x146328ea88421084,0x2e44500842e08561,0x84c11810d442130,0x4689312451144260,0x8d12597c49893114,0x4040a22c4d8af236,0x71c4d52b135f5c4d,0x8a713692c518ca3a,0xc2e1a1e88c2e1a1e,0x8b82e1a1e8b84e43,0x387a2e0a03884210,0x85c88a0108561098,0x21000211002e0898,0x435e0a17c5185f7,0x1e46ce385ea4e17b,0xe985f4be19c651f1]) = true := by decide +kernel
theorem c568 : R 568 8 (p64 [0x294a82aa92,0xa4a44aca6494c86b,0x15528eea9423bc7,0x951a512e3bbbb54a,0x9ca4a7498a449ca,0x86aad4358830d790,0xd55106512e4e944b,0xc43b93a38cb58cf4,0x1633c8d55e50e33c,0x538cf23633d3725b,0x600000401402,0xc0421bd8008013,0x22200000ca8260,0x2008031004600c47,0x212d6141615e60a,0xb7104628c5385571,0x7c4210842217ea1a,0x843145110fe35a10,0x8a3910e51087e8a2,0x114722188431451d,0xbe1cc3384318630,0xe635c2f8671ad1e8,0x731ae1cc791a0118,0x421084210844e084,0x61085c10b8288a21,0x84210800b084400,0x8440138285f2d617,0xe6f89f27617aa785,0xeff617c5386774c6,0x1908421088d3a743,0x5086327d10c50843,0xa1fa21ba210c634a,0x10e442108628a39d,0xe6108630ee1cc9f,0xd624fa3d0de2dba1,0xd8bf8b821705c170,0x5c2704281a210982,0x1305114401084210,0x8400084400b82202,0x1af050bea9c2fca3,0x8dee1c2f54b0bdfd,0xc2fa5f0ceaf8ce08,0x421084213042140f,0x10a06884210842b0,0x8401084211002055,0x305cb049d061302a,0x303f9052f255f13b,0x108c211842308503,0xc021184611846118,0x4630982e0100d084,0x6108c260800d0844,0x982260045f6244,0x5744eb44f942a143,0xf78a314e28c651b4]) = true := by decide +kernel
theorem c576 : R 576 8 (p64 [0x421084,0x2291a74e86a10c64,0xfa230a1cf2510ddd,0xfa210c514421ce84,0x210c514737174398,0x6708630ee1cb01d6,0x238a3d0de2dba1d8,0xca8982130461304c,0x2304280e21584480,0x85610ac200102170,0x5610006108805304,0xeaa6eb62e91aeb42,0xadca5ba97c2af8b6,0x210886284234e83a,0x10c514440343a2fa,0x21bbbd44218c5b8a,0x284431a3a2fba108,0x2308630c5ce88708,0x4a987710d7feb11c,0x51e86f16e1dc5174,0x3b1c710842108421,0x30460084c10ac213,0x2d0ec46544b10982,0x10ac2608c02084c1,0x30465125c12a02b3,0xa2bba3eba46b95ac,0x2f8a6e91b10e328d,0x28842108c2118461,0x80211842319cc88,0xc260891044211846,0x1184610002130801,0x304c26008270488a,0xe88fa89768566883,0x70be29c4f8ca3540,0x60010a020803,0x10871e006804800,0x888001a02a0a8008,0x208423006200803,0x118d8212d6161e15,0x9e1067051e28c538,0x557191109402114a,0x71a286b220152b43,0x51484a1580232880,0x508802288a03252d,0x65416523652361a9,0x45945395db953716,0x1a00000300d0,0xd40400217801a85e,0xe1c0624410121980,0x700c0410040100,0x407104882061300e,0x2284d0219c578671,0xf627cbb866ac619c,0x178a314e19c651f0]) = true := by decide +kernel
theorem c584 : R 584 8 (p64 [0x130426084c,0x1308c10982140d10,0xac22085610ac2001,0x217056100061088,0x5304eaa6eb62eb8,0x6eb42b04b2ba97c2,0xaf8b888421084210,0x982300426084c108,0x42608ca109821084,0xc1180410982608ca,0x24b8254056745774,0xdd74c572bf85f14d,0xd23621c6518f0000,0x300085010401808,0x443f001000680401,0x1100010040340542,0x5001002108c01880,0x200c463e084b5858,0x7856784ebc1638a3,0x14e155c6a8425008,0x452a1c8950d48054,0x942b2a1a8a4250ac,0x119440284401144,0x5019296b2a0b291b,0x2a6b0d4b0ca29cae,0xdca9b8b7a94a84aa,0x92a4a44aca6494c5,0x44b5435816a92a50,0x51a512d52766a92a,0x4c5224e543556a1a,0xc4186bc86aa88328,0x97274a25e21dc9d1,0xc65ac679bb19e62a,0xbd2bf19e29c6791b,0x19e9b91a18c6318d,0x6622c6a1991a4d08,0xf26350cc6410c621,0x108c3686315e18c7,0xd86308e1fe81c5f1,0x4e4bc6513b318c63,0x1986c18d18cd68b2,0x6443f318d6344184,0x266798888fab43f8,0xaf0fe3ec818cb0fe,0xfdc5f2a775e298a6,0xa10845218a110c74,0xeb43074218c5b440,0x943a2fa21bbc1442,0x18c5b8e2887e8745,0xf742106610c618b9,0xccce1083f0ee0ea2,0x8c7581eb11c51e86,0xf16e1dc51743b1f3]) = true := by decide +kernel
theorem c592 : R 592 4 (p64 [0x6318c,0x635988b1a86350cc,0x340c6a198c821864,0x221186d0c62bc318,0xfb0c616c3f93b8be,0x29c978ca2686318c,0x6330d8318c6f1ad1,0x64c8318d63441856,0x6678c836ad0fe2bc,0x3f8fb20632c3f93b,0x17cb7dd78a628084,0x211442218e9d6860,0xe84318b68862845a,0x543a2fa21ba210c6,0x2fa21fa1d17d1083,0x918431862e733584,0x214c3b84e8a32161,0x3ac47147a1bc5b87,0x73bdd0ec79c4c109,0x8230982611821304,0xc140f10ac2240426,0x98210ac20005610,0xac2001021100a609,0xd54dd6c5d3add235,0x61967752f855f18a]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24))) (appendSafe (appendSafe (cs c32) (cs c40)) (appendSafe (cs c48) (appendSafe (cs c56) (cs c64))))) (appendSafe (appendSafe (appendSafe (cs c72) (cs c80)) (appendSafe (cs c88) (cs c96))) (appendSafe (appendSafe (cs c104) (cs c112)) (appendSafe (cs c120) (appendSafe (cs c128) (cs c136)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c144) (cs c152)) (appendSafe (cs c160) (cs c168))) (appendSafe (appendSafe (cs c176) (cs c184)) (appendSafe (cs c192) (appendSafe (cs c200) (cs c208))))) (appendSafe (appendSafe (appendSafe (cs c216) (cs c224)) (appendSafe (cs c232) (appendSafe (cs c240) (cs c248)))) (appendSafe (appendSafe (cs c256) (cs c264)) (appendSafe (cs c272) (appendSafe (cs c280) (cs c288))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c296) (cs c304)) (appendSafe (cs c312) (cs c320))) (appendSafe (appendSafe (cs c328) (cs c336)) (appendSafe (cs c344) (appendSafe (cs c352) (cs c360))))) (appendSafe (appendSafe (appendSafe (cs c368) (cs c376)) (appendSafe (cs c384) (appendSafe (cs c392) (cs c400)))) (appendSafe (appendSafe (cs c408) (cs c416)) (appendSafe (cs c424) (appendSafe (cs c432) (cs c440)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c448) (cs c456)) (appendSafe (cs c464) (cs c472))) (appendSafe (appendSafe (cs c480) (cs c488)) (appendSafe (cs c496) (appendSafe (cs c504) (cs c512))))) (appendSafe (appendSafe (appendSafe (cs c520) (cs c528)) (appendSafe (cs c536) (appendSafe (cs c544) (cs c552)))) (appendSafe (appendSafe (cs c560) (cs c568)) (appendSafe (cs c576) (appendSafe (cs c584) (cs c592))))))))
end Cp11u2d3
namespace Cp11u2d2
def R := chunk book p11u2d2 p11u2d3 596 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d2 i n := chunkSafe Cp11u2d3.safe ok
theorem c0 : R 0 8 (p64 [0x9572ae55cab9f33b,0x66cd0f9ab2ae6ad3,0x195733e5587b9572,0xe655d4595743e55c,0xd50f32ae67cb9a23,0x3667ad11a3f4c696,0xd519f34167ccd5a6,0x33e699d2da5b3569,0x5d2db264374a528f,0xebf0ef499f4a3f4a,0x533765ace795736e,0x81d6933e81ce9e9b,0xb406c58710df4a43,0x6d28fd01aef3f6be,0xd290d74a033f6bed,0x11a3f4c6ca83fa53,0x56e94d5ba024081a,0x684867a1349684d2,0x5aa3426a4d25a774,0x26a4d2da1219431d,0x8fb7b426de861b1e,0x17eded77b1f33ea2,0xd8fb2b476de85db2,0xa16eded77b2b5f69,0x6d95a4b4ce99d2da,0x4b4b6a8d95aa34b6,0xa8d2daa24d0166a4,0x857a934cea4d51a9,0x3546a48550a61442,0x7d4909a12c248470,0x8b64421841aa20fe,0xa8d33aa35444fc1e,0xced0773b67cceda5,0xb3b682d519db4169,0x8ceda920e41bd4d0,0x6a0ce76d45a9b516,0xa6d450635366782f,0x9cb5167ad05ab741,0x698d5ba3f4b6a8cf,0x99f34cea8d2da5b4,0xb6a8d2db264632de,0x5bd2996f37699cb7,0x99f3765bd2596f3e,0xe5b82d0572de6e82,0x996f33e6ecb704f2,0xdc12cb7a5208e5bd,0x1fa532dc1081f9f3,0x4a692d33b920766e,0xd69a4b4ce6ecf9a6,0x7546a9d532310374,0x3c0cd0f02f43e96d,0xfa5b43e96d2ba1f,0x5240a813a9a046a6,0xd4501f536a2d4da5,0xb53ea6ccfaa39640,0x6d5ba8b3d405d2da,0xb74b695d5ba3f546,0xc2d2daa341696d53,0xa5b546a9d33a5b64,0xea892e8099ff4067,0xf8079ff476c8cff9,0x9f4767fd2d9ff604,0x2cff007606c7801,0x9ff33ec7d81a8b60,0x6c7d01a3b64680d7,0xda3b40696d01b2b5,0x4680d69b2b54680d,0x2daa74b6c9d5121b]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x269cd3a0,0x334c6ccd3a1334e8,0x4d6f9a733ea2cd3b,0x35debb8d79a763e,0x69cd399f5dea2cd3,0xb1f40684d01a135b,0xe80d7da8b406de86,0x19ff426bbcffa675,0x1413d4501f63ea2d,0x4fb1e3548f2933e9,0x33e94a525bfa5afa,0x55d2933c698d1a4c,0xf96e33e933e6a8cd,0xa4cfa4cfa4b7a4d3,0x99f5de6ad267fbd2,0xd6c5cabb1763c2fc,0xb7a9b2dea6d811ca,0x9ab35465cd519231,0xea28c5a1f356878c,0x39ab33c608bf9aa2,0xf66ad459ab35667e,0x47136246a287fa1e,0x1c68787917747ea2,0x849a2751412d0f06,0x22e699d45a8b43ea,0x7d4516e437499f33,0xc5ad267d267d2949,0x6fe96be9574a4cf1,0x662c6933e5bccf15,0xe2b6933e69ccfaee,0x2ae933e933c548a7,0xa4b714b49a7499f3,0x5667e47f7a5ad8b9,0x561bec784796f536,0x5bd4db02471ef785,0x1fa94cdd96e287d3,0x3e71cdd973ef09ff,0x4b7f4b713be99f63,0xfc26fd4a68fd1f9c,0x76065cd290d76542,0x2d2905f4a671d77b,0x35f65cd31a52264,0x6d8f1e9a52947e9,0x33e9496fea03e957,0xea097ad2256933e8,0x24e9ef501f091f50,0x1a3f4eec2d267d11,0xa9f4a3f4a68fd1fa,0x33f688d28ed9196,0xf3965bd5ba0239f2,0xd65acb596a23e69c,0xd39a734c46cb599f,0x3665acb5aef2d671,0xcb5a132d669d6f96,0xb33ea2cb59c74068,0xd6fadf36680dbd0,0xbb40669d77a034ce,0xa2821a8b4766cd2b,0xa3b64c86c45ce79f,0xb47e73ccf9fa2267,0x38879cf40673d439,0xcf62c42e5b10739e,0x67d8b10339ec0d8b,0xa0362c3fd8bb2a1f,0x67eccf9eb53e7ed7,0xdb033f680d6fadf3,0xd67ed7db2a16e7ec,0xf503f3d405d01252]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0x25acb596b2d692cd,0x39a7526c8cd99a72,0xd480cb51d72d684c,0xb59a75be5accfa8b,0x2d671d019a740669,0x88d96b47e6ccb5a4,0xb5467fcd3a773fe9,0x9d2da4b4b68ecd9a,0x57476a890dfa67fa,0x67cdda3fe99f2de9,0x9faa4cedaa3e99fe,0xf4ddf4b7f4d3a936,0x468cfa7e8fff4b7f,0x4d3f0c5f4ddf4d39,0xcf43e73d09a932de,0x76cb7a1f3fc70655,0x9199572aed9cab9f,0x736e6cd199ab33e9,0x5cab1fb2ac74caba,0x8b2ae87cab9aa30e,0x55ccf9732ae6cd43,0x9ab2ae6ad3195747,0xe96d519f7416a8cf,0xb9ab4c67dd33a5b4,0xb66ad2ba3764c8f2,0x94a117a4cfa115a4,0xcf2264465acfd957,0x4a4cfba7e1cb4b03,0x5de830682a7c27e8,0x24e5ad77b1620655,0x87ba073f09d21f64,0x65ad6fb164365587,0x921642432855b160,0xe416815b0245333e,0x6790799e41481901,0x1fe3f6678e71c733,0xebb8d799e2fe678a,0x71f63e6bb8f71ea3,0xcc31853cb60dc158,0x1300a2c1499f499f,0x4a5292dfd2d7d2ae,0x9e1e3499f34ebbd2,0x67cd5a9f499f499f,0x74fd49a749ab4f52,0x5ace79574b1e1465,0xbd4d96f5367f8c97,0x877fbde9bb2de5b8,0xedf4cf1d72dc74cb,0x7f0e71ca38fd2de6,0x7d69b1f2dc5ecb71,0x4b2dfd2dc4efabec,0xe3b032e7d6f427cd,0xd06a0ce6ed8faef3,0x772d8e10633746f8,0x1100642d499f499f,0x4a5292dfd2d7d2ae,0x9499e3746dd267cd,0x399f4eec2d267cd5,0xa9f499f499f496f3,0x3eb4cd3a4d5a7bd2,0xd6c5cab9bb426a4c,0xb79db2dea6d811d5]) = true := by decide +kernel
theorem c24 : R 24 8 (p64 [0xb2d0f2c743cb0d0,0xfa5b43e96d6fa1f3,0x3e96d0f2be576a69,0x5ba9b516a6d452b3,0x53667d45a9a55ead,0xd459eb516b7cf5af,0xb4b6add2daa34169,0x6d51a0b4ce96d53a,0x5b54696d93a5b64e,0xc99239559cf3f673,0xcfd2a739ea49519c,0xf40673d059cf62ca,0x7ce7b16536c5ccf2,0x9762ec0949b1744e,0xc5cfdafb3f68fd81,0x9fb4067edfda0b3f,0x6ca9479fb4ce82d7,0xdaa3656b1cfda0b5,0x4e82d7da035f4974,0xa2cef2873be86941,0x9df52686cefa0b3b,0xe7cd639df5549f93,0xdab35049dd592724,0xde77d13ab344e65d,0x59bbf4e49ad1bb36,0x4ce8dd13a733e6b1,0xd39b8f43498d0da6,0x7416a8cf9ac73e6b,0x1d0da77416b1d05a,0xc6512842108a5289,0x6e8a1a897331e54d,0x379530a3689a6825,0xe8412d44b7412b44,0xb97229ba2132d134,0xd04a514a5049d13e,0xdc885a3850d45017,0x50da1a495d43663d,0xd9bb4ce9bd53b47,0x54e9bd0da0b5c513,0x6e9bd0d98f2ee86c,0xf9ac74dea9d37aa6,0x5d9499f33e9496fe,0x23b2d7d2ac8cd293,0x3e9e1df49a749ab4,0x99f422b499fe1dbe,0xa932d6b7f891cab1,0x87499fea4b51172a,0xe81a42ccb707b2dc,0xd8091c9a52933e8,0xfd299ba46e5acdd9,0x576ce9422f4a115a,0x4cff5280d065d3c2,0x8e92d67e8899574a,0x3fe1434a6c8cb511,0xb3f6becaba633ec9,0x8670af4a41dd290,0x334047ca5bcb7a53,0x2de5bd49a674965b,0xcfb96e44c82cb79b,0xb2de6e8ed96f33c6,0xccb71932de94cb7a,0x5228694d1f11e21e,0x7cd29a4b4ce6ecf9,0x9bb4969dcdda673e,0xe98cdda6605c0390,0xdfaa4ccfb0be99f3,0x76a4d1fb0be99f34,0xea4d3bb0bea933b6,0xa4d5123fe99fe23b,0xe9ba46fd2dea4d33,0x9a7e9b7e22240fd2,0xdfd34fc31fd377d3,0x4e73ced9bb426a4c,0xb79db2de87cff22f]) = true := by decide +kernel
theorem c32 : R 32 8 (p64 [0xe738ecb9de77a85c,0xc7d1d774b9c4c7c4,0xd974b571d5738e9b,0xbda768e8ba5cd477,0x6275ba5abbc73ce6,0xba94d0b9f73ef14d,0xf1365d404d0e21d1,0x77a174a746565b97,0x374dba535c6a3957,0xa6f60730933a1732,0x675ba8ee289d379f,0x389b33ce98ba8e9c,0xbb8f51e75d47a9a6,0x7884227da25ca108,0xa23d2a752f750956,0x89ba839336ce3a25,0xca0e2a1070d1e76a,0x5eea132d12d513ee,0x7d9c14525cccf97b,0x3ee82d7144b984fb,0x9e75c5149f747d13,0xed14a173ee7dcbd9,0x9309f68a3a8dca99,0x6f2f6adcc99fb2f6,0x8dca995b46d134e5,0xed3997b444c7e108,0x4212d612d4dfcb39,0x632ce58d1384b996,0x335612ae144e10a2,0x7096b884f184b1a2,0x309732c689c255c2,0x5ac280e25ecbd9cb,0x50e58cd58511c171,0x98b44e78d4598b40,0x658d119a75be136e,0x80d7d9e344e5ecb1,0xa272f686cf1a2709,0x973c689cf19eb2c6,0x6acf3a5789eb50ec,0xd9a9e3189f789733,0x2672e256cfdc4e7a,0xcf89678967447136,0xf06f6769bbc4b9b4,0x66e712b4dbe2c5d3,0x7c4b3c4b39978b33,0x2b672cf936b89fb2,0xe68fd6736789732c,0xe72cf3ae389f7396,0xd2cc9a73444d8e27,0xed379932f672d439,0x6739664cfb9cb696,0x9b96f95b39659cf5,0x95b46e7edfd97b4e,0x656cb39cb68e65cb,0x39cb396eecb3a227,0xd484227dd9935e89,0x7289f68451136e85,0xcc784c784ab44dd4,0x1ad44b941ab420d4,0xa0d3b912f510b8e8,0xa4689f73ecd2d0b3,0x4689f72f689cc99c,0xa89f68a4b9a3ee34,0x2884c99cb09f73ce,0x98b8b6d0ba532f6a,0xdcc99fb2f69cd0b9,0x934e514065ed3997,0xb444c1dce739d435,0xd3be63ca9d50d74b,0x9a8f2a71435d425c,0x67dce33ae337a768,0xccba5cd4776275bb,0x3bb8cbba8de9da32,0xae9f78a6f8a1aec4,0x331e86d0db9351ea,0x9d37aa751e86cc79,0x774367cd637525a8,0xf4169bcf97525a1b,0x4eea3d53a8f54cb7,0xc9cef3233be86ce,0xfa1a63e77ccfaa73,0xbe7cccb9de634c59,0x8930f3bcc2983303,0x33cbf97d2f65e4bb,0xd1b2ea5ce8dd1f2e,0x25be7c96daa64c68,0x6cf9aa343699d53a,0xa354ebed0da674ce,0xa9d5325296f2de94,0xcb79bb5a65bd499b,0xb2de92cb79f72dcb,0x596996f376b4d91b,0xb2de67cdd2cf2de,0x89cb7a272de94d1f,0xb236165bccfa532d,0xe89ce59f34a692d3,0x3a776166ed339f34,0xcea8d25a673767cd,0x339bb4ce82d05294]) = true := by decide +kernel
theorem c40 : R 40 8 (p64 [0x112e512e5084,0x211445254ea1a84a,0xb45112e50fa1d44b,0x944b99b686d14973,0x33e59cb9a0b5c512,0xe612e679d714525c,0xccf44b94225ca292,0xa65ccdb966884b94,0x511444dd76a1884a,0xb44e774ef9532de5,0x9d4d95b62e59cef9,0x532b677a269cb3ab,0x32cea5983cb39672,0xf659cc54332ce69a,0x179673c659cf1a23,0x2ce5ccf1a272ce6a,0xd37a2744d0acb398,0xb44e59cd3a8f2ce5,0x9cb9a273c689cb39,0xab2f6adcb3a0351e,0x5ecf19673c688cb3,0xa733c689cbda2351,0xcbfcc5a273c6a2cc,0x5a83604a4cf1a275,0x14accc59b7606b8c,0xf1a2731678d1398b,0x43678d13a6f32e78,0xd13a2732e78d4d9e,0x344e79d719e35368,0x9dcf42b44b944b94,0x210845114953a86a,0x12ad1444b9426845,0x12e512e66dd71452,0x5cccf95283d12e61,0x2e679ccb4525cccf,0x44b94225ccdb41a8,0xa4a944b397344e12,0xe51497333d14458b,0x76a1884ab4599717,0xd9532de59d4d95b6,0x2e59d599532b6aca,0x269cb3ab32cea598,0xec21084279c26acb,0xb95b2c656cb19e70,0x9732c679c25cc279,0xc213ce88a0b84d5c,0x4278c212e679ddf8,0x1e584d5c4258cb39,0x633ce171e58cf384,0xfbc17b97744e78d4,0x598b44e12e66accf,0x9e344e5dcc5a2709,0x972c679c286cf1a2,0x73c689cb19e73c68,0x9980225ccb941289,0x7289728421144525,0x4ea1a84ab45112e5,0x3a0544b944b99b6,0x80e54cb94027fd12,0xe659cb9a267f512e,0x512e4fd9f94225ca,0x292e667b8fba259a,0x25cc25ccf3bbe8a2,0x255b910c4255a291,0xb8bcca996f2cea6c,0xadb172ceacca995b,0x565134e59d599675,0x2ccd50844fb42288,0xa227da25cd0b98f0,0x98f09728f20faa10,0x7cd1441f144b9722,0x5ea2132d1e44fb95,0x747dc73d10993446,0x12e66ad314529719,0x7a174e65ed5b9934,0xe5c65685d0d85119,0x9346e7cd7945299f,0x747e5ed39a173269,0xca265cbda732f69c,0x977d2943df4a51fa,0x4cf3da7ae5acf995,0x74a1e9a50f3d267f,0xa956e87969e39b3e,0xe5ad393632aea7cf,0xba3fe2e74e699cb5,0xadf4e4f1d87b0b3e,0xe8fd1fab64d69cd5,0xb25356ead90c5294,0xa3f499f4a5299bb2,0xd673cab95743c35a,0x4efd267d0eed3d37,0x680d8b9ab2ae949d,0xba4cfa034ee947e6,0xad1fa9f4a694067e,0xcd5a3f4a3f656cdd,0x299cb4a67ad01203]) = true := by decide +kernel
theorem c48 : R 48 8 (p64 [0x842147a25c,0xa146a25ca288a28b,0x513099309568a225,0xcd5942534c693d14,0x722f4537a26884cb,0x450fdddf450fa9e9,0x4525c9dd71d541c5,0x8513b466e612ae79,0xccb450d5dc7450f8,0x9e74287972a15c74,0x6d1d1b8511b46a0e,0x12ae79ccb4523503,0x48dc636d196ba6e5,0x7ed1d8ba6e4fed1d,0x379d689974de65d3,0x7a967712e65ca7f9,0x7336d3ecb999e9ed,0x3cd134ef3ce65cb9,0x99f36d28a6149b2e,0x667a3145b2e689a1,0x59733ce65cb999e7,0xe6efa754e72e538a,0x6f4db44d35cf3996,0x9a69199f317504b4,0xd132bb504a7d1327,0xb50689ceb25f32e8,0x9ccba2773cb2d12e,0x512e508421144525,0x4ea1a84ab45112e6,0x6da674525cccf726,0x544b996744d12e61,0x2e679d714525cccf,0x44b9ab289728a391,0x2cd109728a2288a3,0x910c4255a28e3132,0xa65bcb3a9b2b673c,0xb3ab32a656d5944d,0x396756659cf32be4,0x4db421089b689728,0x9b6897331e54c254,0xc26da25ba26da634,0xc2844b99b6905c8a,0x51315136e136e88c,0xcb44b741f344b941,0xf144b972212b6136,0xd171dc67663d4198,0xb44e5dd41719998f,0x43662d139773e512,0xde5cccf98b50663c,0xbba828997316a0cc,0x5a826272e52fcb94,0xbb2e66da5b97333d,0x2ca57a2695679cb9,0x4a694527a4d9728a,0xd13cb9a272e506cf,0x34172e667a4b3cf2,0xe6be9d338744cdbc,0xf3352924c1d41a67,0x44cacd41afb2e667,0xccfa264eea0d1325,0xb44e8993f225ca25,0xca10842288a4a9d4,0x3509568a225ca474,0x8a8972e48689732c,0xe82a25cc25ccf399,0x68972844b99b6905,0xc8966884b94525cc,0xcf45112adc886212,0xad171dc66e54cb79,0x6753656d8b967566,0x54cadab289a72cea,0xccb3a9656d499f49,0x9f4a5292dfd2d7d2,0xae9499e8fd1ed267,0xcb7477499f34e9dd,0x267cd599e8e6933e,0x92de934e935667d2,0x67fbd2d6c5cab34f,0x63c9ccb7a9b2dea6,0xd811e57237739ce4,0x6ae96f31e54e919b,0xa5cdef9538996e9a,0x6e4628bd16b9c8ad,0x14a2774b79532e66,0xdd4795389d6e9a67,0xdf3bbbcef69da3a2,0xea738a6f89b2e96b,0xa30f31ea0cdd2cfa,0x332894c1ba6dcdd4,0x4751cadd372977bc,0x9bcc79773ae89ceb,0x7509a8f44e63d41c,0x4eb9e732dd42510d,0xdfa8f3aea3dcf39c]) = true := by decide +kernel
theorem c56 : R 56 8 (p64 [0x1,0x52ca998f39e54cb5,0x98ea8e54cc795331,0x656cbb95342d50d1,0xb53f2a65ad0b53b2,0xa685d0b97b42e5dd,0xb98f43663ce798b,0x41663cb598f43663,0xcc5a0b31e5dd0da3,0x332663cbb98f4967,0x5d2fa4f5fe9cd15a,0x734569c841ab7336,0x9cccb2d6e7260f25,0xfcdde4bfe4bf9ffc,0x96b2f793254df25f,0xf25ff25fa99e4b59,0x7bc983c983c9833f,0xf939e5ecc997f426,0x5bcbd9934b65eced,0x97b41686cd1aeb55,0xeb2d3fa1a4c686cc,0xda1aa5ea9ceb2504,0x4b9972842288a4b9,0x99f2a74a4e1a84ab,0x9e732d1444b94225,0xccdb4be8a391ba25,0x9a212e51497333d0,0xa3512e5149b696d1,0x497333dc8cf53be1,0x4474a5612ae79ccb,0x4525cccf45114722,0x1884ab451c64e54c,0xb796659656955966,0x51654cad9d689a72,0xce65cb3b9e656842,0x25ccfb451149f747,0xe85cc7523098f095,0x752ed9a28851e842,0x8d44b9425d451c89,0x7a884cb451149f67,0xbd1471d944264ce5,0x84ab4527dd1f4527,0xdd1f44fb9734c5c7,0x5e85d1b851399339,0x612ae79d3145299f,0x7885c64685d2997a,0x58e64cfd97a50e85,0xcc99d68a032f665c,0xbda226c14a5294a6,0x6ecb59cf2aed9cb9,0x99f44fb4a25ba4cf,0x46b443349e74a51f,0xa51ff525acfd9574,0xf18fa534ce5ad6f9,0xfb5f65cccf99f414,0xa0d299f33ae94d05,0xa0a3d92a654d0b95,0x331e94ca996f2a67,0x7d0da7b2a65dd1b9,0x5334d45a7b95331d,0x2cca996f31e54cc7,0x4672a65ca179532e,0xe65ca99a742cf6ca,0x9a5342e54d0b3af4,0x2e7d9bfacf2ee86d,0xba0331e86cc79bb,0x31e86d2931f31e6d,0xcdda674f4b0d3d2a,0x34f686cc79774366,0x3d09a7b41663d0d9,0x7746e79d3198f426,0x86d3ba7b32e9edcf,0x3e9d4ef9735c752e,0x663cef9f75c752e6,0x54cef9b75c75e9df,0x52659cefa0b5c753,0xbe56cef9f358f52d,0x65cccfd293d4c752,0x3a9533775e9533be,0x86cb3d4ada33a96a,0xa253cea54a57d7a5,0x4ea59ea56ccbd4b5,0x98e7af537663ea59,0xe256cef98f39e54c,0xef9532de59d0f95b,0x39e90cef9532b677,0xca99a72ce76cb39e,0x676fa973a97331e7,0xdea5cca99df36eb8,0xebd3bea4ca9a1ba9,0xdf2b677cf9ac7a96,0xb2e667eb531f52a6,0x73ebd2a752ce77d4,0x395b3bf52d664a77,0xd4a94abaf4a9d4b3,0xd4ad997a96b31e7c,0xcc79cf31f52cf12e,0xe76cc79b72a677ca,0x996f2ce87cad9cf2,0xce77ca995b3be54c,0xd39673b659cf3365]) = true := by decide +kernel
theorem c64 : R 64 8 (p64 [0xe2c,0xfe2cde4bfe4bf9ff,0xc96b2ff92b7942e8,0xdacb593ce4b5a372,0xfd5ef256f28dd0be,0x50b9ffca86aaf92b,0x685cbf97f2b654d1,0xb97ea665fce395b3,0x9654d1b9d7346a0d,0x5fa2b45ea093ba82,0xb1e65ccda8332ca0,0x992d592d58c632cc,0xb31cc64b558ab0d9,0x2d6d34d92d713b59,0x2d592d59c96b46ec,0xcc32d6b31d42f8cc,0x6a6ccd19b349e6cc,0xf7a2b45eac9399b3,0x336acccb1deb4d3b,0x5adcb72d2d7934ed,0x2d756b4d3582afed,0x2fd5edad2d7d35ed,0x34f96e5b8aa6d2d7,0x52f65fda71cbf533,0x69c759eb3cd79cbc,0x9a73be68cefaaf59,0x69f93709f3be66ce,0xfa4f5167591ce312,0xef12b7135e58cb3c,0x4b3a33896b32672c,0xe5577895b89af8c4,0xb59cb2ef13c65dcb,0x39772ce8ccbba1b2,0xf656cb395b46e59c,0xe595b42675cd1a27,0x5b6add17a26136a2,0xccda2732e89ccb24,0x764b564b56318cb3,0x2cc73192d55cab76,0x4b5e50964b5b4d36,0x4b564b56728db2d3,0x4d9896b396d6b31d,0x42f8cc6a6cd2f9b3,0x49e6ccf7a2b45eac,0x84b9b3336acccb1f,0x4b5acad6dcb727fd,0xa5af2dab5959da85,0xdb93fed2d7969776,0x98339e73f153db53,0x1e86cc1b4bb98fc9,0xff69c7aa3331e92d,0xd5633ae68d279ef,0x4e6b5d3926b4e557,0xccb99b4e665914da,0xd69ff6e5b969c7c9,0xff696bab5956d955,0xdb96e2a9b4b59e36,0xe2a7b5a73fb53168,0x2cc1b4e7e4ffb4e7,0xa7b4f7539678d05a,0x37346bacf7a374fc,0x99845a373368dd15,0xb6b3ac875ce73b4e,0xd3b0ec4e574b574e,0x574ad769d2cdd8a3,0x2e96ba977a74bba1,0xb4665eba59cadc51,0x995b3be75cd1a273,0xdeadd17a2610ea2c,0xcda2732e89ccb1d2]) = true := by decide +kernel
theorem c72 : R 72 8 (p64 [0x2d6b5b96e5b9396d,0x2d756b4e5b4adb72,0xdc9ff696b2cedc97,0x7cb6a5dcdb9ff2f6,0xdc9ff2b677cb395b,0xa9cbc9a73ff53965,0x9cd59db33e75cd1a,0x273deadd17a26176,0xa2ccda27c0e89ccb,0x23e5db2a663ce795,0x32d663aeb95331e5,0x4cc595b2ee54d0b5,0xd346d73ca996b42d,0x72ca9a1742e5ed0b,0x97742e63cef98f39,0xe62d0598f2d663d0,0xd98f31663cbb9573,0x1e64cc797731e7fc,0xeba5f49ebfd39a2b,0x4e6d7d390b756e66,0xd39996596c96b2d5,0x8cb325ad992d5cc9,0x6ac96ace2cf65a69,0xb30c62dd64b5b4ff,0x64b5b4d364b57519,0x64b5b32cc72a5e33,0x1a9b33466ccf79b3,0x5d68ad1728a1666c,0xccd99732c7fd8c64,0xb59cf664e7b3273b,0x9939d8b7d8c5bac9,0x6ab359664bb6595a,0xb2d3fd8e98ea8ed3,0xfe60cffb4ff64b57,0x4e598eb8e60b25dc,0xc7a8734693cf7a87,0x45ea1d6528615ea1,0xccd99732c8d2d6b5,0xb92d669f2dae509b,0x2d7b4bfb727fda5a,0xf2d2b6dcb727fda7,0x3f2da98f2fe6eda5,0x6ca9e4ffb4e3d519,0x9533be8dcd1a4f3d,0xe8dd17a1a5068dae,0x1a376367cccb2026,0x318b7d92d58b7592,0xd6ccb31cc64b5a87,0x42d65b2cb0593267,0x2b2cacd950ecab59,0x2d5d39685a9db4ff,0xa1750ecaa592d5d4,0x6685adb992c99342,0xe75cd1a4f3de8ad1,0x5a0f41c9f8559973,0x3665ccb26096b2d5,0x6ccb55af2d669cb5,0x9cb2d68dac996b34,0xd5fcb59caaee5aad,0x5a86b4e5ace55a2a,0x6e71ce5a373ae68d,0x279ef41e9a93d0a7,0x32e66ccb996386c9,0x6ac96ac631966598,0xe6728db25ada69b2,0x5ae272b25ab25ad4,0x3e32ccc32ccb31d2,0xa78cc6a6ccd19b34,0x566cd6da8345eac8,0x519b3336acccb1bd]) = true := by decide +kernel
theorem c80 : R 80 8 (p64 [0x4210842254a1,0x84a20844fb9f6c1d,0x845254a264a1087,0x22088226ecc96028,0x9932a656cb944ada,0x36e9d7346a5d6da9,0x7a26a5d61a825275,0x5ccda97bd475982c,0xbb98b2ee64cb39e3,0x2ce5ecb59672d65e,0xcb3992c0e64cc999,0x338664cbd96b3269,0x2f580cc999332678,0xcc997b2d664d25ec,0xc99f32f690cb997b,0x42664cef97b43e64,0xcbda0b3c65bcbda0,0xb3b6aacc9a333ae6,0x8d75aaf6d69fd532,0x8f6d666db55ff6d7,0x1a98b931821084c4,0x952c556231482331,0x2d4982125692535c,0x8ac118a810c45f64,0xc125693129aea962,0xab4b39fe46625aa9,0x12ce55919896a424,0x88ab1176a9044288,0xac134ac1352b5a59,0xd2f9675b659d75a2,0xb45e598699af3365,0x9ccb96732cb44842,0x63042624a98aab11,0x8a41192ee73917e9,0x8bec982124454bb,0x2315021892ec929e,0x24558931e5daeb52,0x8897736c92ec989,0x4f154b155a59ce52,0x4c7977465489672a,0xc8897736d4454bb2,0x4c754bb24c795ad2,0xf697d27adb2f68bc,0xbdacb2f433ce199b,0x2f665cbd99667242,0x117e93045f64c109,0x252ac46290461318,0x24c924a709153265,0x9ce5231509673548,0x624c926253849325,0x56967394942e64ae,0x552259cab22264cf,0xb24c926253849325,0x569673fc942e64af,0x952259cab22264cf,0xb5115324942d5324,0x942e56b4eba5f4de,0xbfd37a2b4de83d37,0xcb51e66d37cf34d,0xe659cb630bdf12b7,0x135e58cb39cb896b,0x2ce55e25acad9f38,0x9af4b712ce72d055,0xe7896b2ce6ad05a9,0xf8a4c9c4e19932ce,0x72cc95eb2ce55cc9,0x9f72f656cb39cb2b,0x68dcb39cb2b68dcd,0x79a734e75d2fa274,0x9e83df3a2618ea2c,0xcda279e689ccb2db,0xc625de256e26bcb1,0x9673ff12d659e264,0xce59cabcf12b7135,0xf12cf149cb2ef13c,0x65dcb39ff2ee86cb,0x39772f656cb39cb2,0xb684cb395b46e59c,0xe59af34e69cb39cb,0x2ce6aced99f3ae68,0xd13adb56e8bd130c,0x351666d13e0b44e6,0x5962b25ab25ab18c,0x659966398c96abc5,0x77b25af284b25ada,0x69b25ab25ab3946d,0x966625ab2d6b31d4,0x2f8cc6a6cd2f9b34,0x9e6ccf7a2b45eac8,0x5f9b3336acccb1e3]) = true := by decide +kernel
theorem c88 : R 88 8 (p64 [0x6312ef,0x12b70c5f12cf12ce,0x55e2932672ce562b,0x895b897b896789cb,0x2ef12f65dcb3c4b3,0x95789b72f656cb39,0x5b2e659ce595b2ce,0x72cad9a73ae68d13,0xadb56e8bd132b332,0xe66d139bf44e6592,0x8294a626a52a81aa,0x4c455892a4e53152,0xf54a5495297aac49,0x5297aa62a5eaa81c,0xbb9772549ca9932a,0x72966a95aa9936a,0x74f55297b40f929,0x66a95b274b3956a9,0x932b68cceb9a351e,0xabd47a7f51cabe61,0x99b51e8ad479bf51,0xe759640108000060,0x3000428082000800,0xc8a00c09520230d,0x110002008019140,0x3112d40e02090020,0x9002006018002008,0x3118281840110c2,0x68109a309ef0aeb0,0xa2f0ba32b4aaccb9,0x9b0c0e47c6318c63,0x52cc42286a18d435,0xc6b1a06350d4319,0x8c420de34b764b56,0x4e344ab44db97ec9,0x5a895b3bed2ae68c,0xab9ef2ae8bcabba3,0x36ca9ccbbe344703,0x8ef294a52acab4c3,0x529109294c3d4ab2,0xad30d5254a0a4498,0x4a95655a4a92a505,0x224a97729e2ab4a6,0x4f25aa9169c730e6,0x1ca130e54cc39673,0x653165295b274e1,0x9a349e7bce1a2f38,0x6d8d3d2a338666ce,0x1b3f3871a94c2108,0x4228896b2a50c3d1,0x42293eeb4a292a6,0x86a264b0b4427dd1,0x160e84511476a142,0xe08a5332581a271c,0xc99532b65ccfd95b,0x46dd3ae68d4b9ef5,0x2e9ad4bba3504a7c,0xcb99b52f0391c1a8,0x6318d4350c6b310c,0x35295a4c634b764b,0x564112dcd4350c66,0x190834b734b764b5,0x64e384d544db6325,0x6a256d1bb4ab9a32,0xaeafcaba2f2af5cc,0xdb29b32e66d4b9be,0x414461a421096258,0x84929502214424c9,0x992c2c8464c996a4,0xb12649148952a992,0x42308c2114454088,0x51285ca70aaca993,0x696a445a71aa61ca,0x954c924a954c99d3,0x297b254c995b46c8,0xe9d73469bd57a6f4,0xfe9bdb1a6e52ea3c,0xcda6f49e9be072e9]) = true := by decide +kernel
theorem c96 : R 96 8 (p64 [0xc6318ca325a,0xd9966398ca4e7ad2,0xca4bfa1acb4e39fe,0xca592b67cb19496b,0x33d9eb72cc76a56c,0xe39ab33d938e5fd1,0xb96f2b654cad9c76,0xa333468ccf7a0f6e,0xe8cccba825a68cdf,0x1a8337c91d938d8c,0x631966598e63271b,0x2b652c64e7653937,0x592b58c96acb32cc,0x76a56ce36728db25,0x6ca995b6a333468c,0xd57d5fb4e8ce73a8,0x259e8ce11a839947,0x5098c10842625793,0xa2290436284c109,0x2b48a63a45115821,0x88c949824ad2614c,0x6c9854b326148967,0x2ac86c5084511445,0x20885108862b0456,0x9696734659d6d96,0x75d68ad179665966,0x5ccd96737e59ccb2,0x7621098c1098a064,0x976a229043628464,0xe423252608451144,0x54bb21892ec8a626,0x45130a411189b649,0x764c2988d039e2a9,0x664c2912ce559263,0xe28ca88443152ec8,0xa9764b4bd9a349eb,0x6cbda2f2f6b2cbd2,0xc732e66cbd9bf2f6,0x65960caf95f40e57,0xcc395f2bf148661c,0xaf987a95f6646c7e,0x57cc395f30e57cc3,0x6372bf130e57cc36,0x2f2bed40e57d0395,0xf40d88d0397730e5,0x7cc3d4af98b30e61,0xcc397b30e56cc396,0x730661d2198730e9,0xcc3e4c396730e56,0xcc3d4b395730f92b,0x7d4f668d27adb456,0x8bd3d2c34f666d3d,0xb3f4f66fd3d99674,0x4421193930464a4c,0x108c8c8a22904313,0x1824c922a5e9152c,0xc8a9932ce7290c49,0x924c2a5e9264aa59,0x930a44b395644627,0xd92649264e288aa5,0xe9264aa59930a44b,0x395644627da88443,0x153248a9924b4eb9,0xa34de7bd37a2b4de,0x83d372bf32e66d37,0x9bf4de6598f630c8,0x712b70c7f12cf12c,0xe55e292b67ce25eb,0x19c4b3a0b8967396,0x82b15c5264e288cb,0xd9932cf12ce55e27,0xdcbd95b2b65ccfd9,0x6739656cb39cb2b6,0x69ceb9a344e93d07,0xa6b44caeccb99b44,0xe6fd139964eca63a,0xa5294a9872be4c6d,0x5892a4e53152f65e,0xb1952a5eaa57e256,0xc95297aa6295254a,0x5eaa5dc95272a129,0x872b652f552b5532,0x674cc3acf30e52f6,0x61f256cd394b354a,0xd94bd9673954c95b,0xe9d7346a3d57a8f4,0xfea395bbdf336a3d,0x27a8f37ea3ceb305]) = true := by decide +kernel
theorem c104 : R 104 8 (p64 [0x21,0xac21184210ac260,0xac260042b0842108,0x5613056132421584,0x26305613193740a1,0x70c2b09869bb2550,0x3982215ad2d456b4,0xff039532652f558d,0x4d1d557d53fd177a,0x1733754574ccea3c,0xdf25110856109821,0x856130561300215,0x84210842b0982b09,0x9210842109869ba0,0x50b8c92a53045297,0xaac01ca84c99dba9,0xa3aaafaa7fa2eb42,0xe66e9a8e9afd479b,0xe3dec6325ab18ce5,0xad2d59475992d58c,0x6599696aca4b1631,0x9663a16b4b384bd9,0xffc74abc4ab9b333,0xe6ccd19b33de6cd3,0xf32a5ce8dccd9b2d,0x7687cdf1cd000000,0x2000001c04100470,0x180700000000e022,0x402380c000000380,0x85626083489288e0,0x3252f4047025fca5,0x9ab04742558188a3,0x389a38aaf8a7f82e,0x37be66e198d479bf,0x89d644e421184612,0x7890931c92be4a81,0x10a21264cc96b646,0x1264908451153248,0x851093248c95f484,0x8c54c997ad648865,0x93248a22a0442b1,0x30657ea63a8942d5,0x32657aa5d9285ba7,0x3d679a34deabd37a,0xcb4ded7d372df59e,0x66d3765f4df3896d,0x39ce73a86ba63ca9,0xd50d74efa8f2a714,0x35d425cd5dce769d,0xa6aae6a751dd8996,0xe9d6e769da6a2ea3,0x78a6f8a1ae9d731e,0x86d0da8f4df14367,0xcd71a8f43663cbba,0x1b3e6b1d47aa74de,0xa9d47aa751ea993a,0x34f9ded3677d0d69,0x73be86cefaa73be7,0xcccb9df33da4b476,0x8ad0da0b3f9decf5,0x9db39996cde67b35,0xa36cce8db3165f3e,0x665b2da3f43686dc,0x9a6754ea9cf9af35,0xc6a9a97a1b3e6b1d,0x97aa758ea9d9b273,0x1084c1304c130461,0x3042108021318233,0x28230a85884cb32b,0x1125688466504665,0x56130561300e068,0x4665046678561705,0x61300e0688c8504c,0x158c40118274d174,0xf77515750774cbb4,0x65add7c6d1cdf274]) = true := by decide +kernel
theorem c112 : R 112 8 (p64 [0x1304c,0x1084211842109823,0x42631be8982b09,0x8a97a26098213182,0x1098232842130421,0x3046010563288ae0,0x958239d345d5d5d5,0x5dd4fdc66e54ccd7,0x341a6f37c7d85610,0x842308421584c158,0x4c00856b37b10ac2,0x13182b09969a7210,0x84210ac260ac2601,0x42e1856130d2de4a,0x9872fc42b59bc8ad,0x69a7297a297f297a,0xa993a9a3aaafaa7f,0xa30f31e66ea93e99,0xfd479be4da2b0842,0x1584210ac260ac26,0x42b59bb8842108,0x4cb4e39084210856,0x130561300a1725fc,0x95297e294bd54c99,0x4bd54c9d4d1d557d,0x53fd18598f3374d5,0x74dd6a3cdf201637,0x36318c64bfe5a5ab,0x292f78c6e2dbdb6b,0x18cb325eb18cb32d,0x2d59474c9b4bfa37,0x2f664cbd5332fe5e,0xce599346675cd1ae,0xb55eb2d3f33260e6,0x5ccd6d6da675cdf2,0x81304c108421184,0x21098230042631b3,0x898260982b098a97,0xa26098213042b084,0xcb4e3508421084c1,0x1804158ca22b8256,0x8e74d1757574f77,0x53f7181953335cd4,0xe9bcdf2105294a54,0xbd54c395f2962a84,0x9527298a97b2f5b2,0xa94a92a52f550532,0x5ea95254a58aa125,0x49ca99330e56cad9,0x2a64ca5ea99297b3,0xe52f661cbf94b35,0x4c9c54394bd96739,0x54cc4b79d7346a3d,0x57a8f4fea397fbdf,0x336a3b3da8f37ea3,0xceb2e81304c10842,0x1184210982300426,0x31b189826098297e,0x260996a122332826,0x84c10842608ca64,0xbd10842130460105,0x63288ae0958239d3,0x45d5d5d3ddd4fdc5,0xf654ccd733ba6f93,0x48a842130423084c,0x13042130460084c1,0x842609821098232,0x8426305610982333,0xc024c9170ca20ac2,0xe4bfa12265a5a88c,0xc9ba0713532687aa,0x608952ec9a74d174,0xf7756b71977361a1,0x7335ccd69bcdf266]) = true := by decide +kernel
theorem c120 : R 120 8 (p64 [0x1318210,0x8c26085c13046650,0x213042608561099,0x66e6232842609826,0x982b0b8265a5a88,0xcca01c2e08421098,0x230082b19445704a,0xc11ce9a2e9eeeaea,0xea2ee3272a666b9a,0x7ccb9be46e21098c,0x1184c10a60898233,0x280109821304c108,0x42130465084c10ac,0x2132d2d446012788,0x98260ac2e099696a,0x23326e81c49922b1,0x94454c112a5d91ce,0x9a2e9eeea2eeacae,0x32342e66b9a6ccb9,0xbe4c06318c633194,0x96e8e19c398c631a,0xc697a6318c661913,0x1d8696f2dd8c96f4,0x2667a263cbb9ba69,0x7b3267dcd1a4f3de,0x7dd179f6e367dccd,0xa1ad2e65cdf1d963,0x18c6339677192d58,0xc6599696aca4b163,0x19665a5ab28e85ad,0x2f612f67ff1d2af1,0x4666ccd19b33de6c,0xd17a1a63e8dccd9b,0x2e2e65cdf1ac1084,0xc1304c1304610842,0x608c01098c13042b,0x84cb36f11952f44,0x260982b098265a5a,0x88cca01c49922609,0x8c7122b0b8265a5a,0x88cc9f60712648ac,0x651153244a992473,0xa68ba7bbab2ba83b,0x8c6ccb99ae6934de,0x6f94cb18c631c3b2,0x5ff2d2d59497bc63,0x81659bdb2cdc5bbb,0x6d6525eb656318e1,0x6dcb4b564fb74c99,0x7f46e5bcbd9932f5,0x4dcbf97b39664d43,0x9d7346bacf7a0f4d,0x4cf98b997335abb4,0x79d737c9144c1304,0x21084610842608c0,0x1098260ac2609967,0x623328a97a26098,0xc108421304650842,0x1084c11804158ca2,0x2b825608e74d1756,0x57557753f7189953,0x335cd169bcdf20a1,0x3042109821304c10,0x84c118021318e044,0x263056109823325b,0xa84c1084c1304213,0x460105c97ea20ac,0x2e4bfa122659bc88,0xcc96ea97a4992a97,0xe254ad24a974d175,0x5f756b719d737f98,0xf335cd0e9bcdf278]) = true := by decide +kernel
theorem c128 : R 128 8 (p64 [0x5,0x2956559531552529,0x109294eee59bb555,0x94ebd52bd5254a0a,0x44952be90aad29e2,0xab4a62f27fa916a4,0xa62aa4a9414894b1,0x9832bd5282b52bd5,0x2ee531652849d386,0x97d27aff3868ace1,0xb5f59c43ce199b38,0x72ace1b5a54e877e,0x89728a228877a872,0x1dda20844fb9f6eb,0x512e74ead13ee144,0x513ee13cd13ed13e,0xe933d136f4e8d148,0x511452135513edce,0x5d1044255a264eb0,0x8a5332574ba75cd1,0xa9749ea5d07a9745,0x4de885997336a5cd,0xf2957732e66dbb79,0x734665cbb59733ce,0x5ccfb75b2e5d9cfb,0xa233ee79cfba1ae5,0x65cd119733ce95cb,0x96b73be76cdba673,0xe573d199d734683d,0xc1b37454dd883997,0x336cdcdf21042114,0x4510ec50e43af441,0x89f73edd6a29a75,0x2885114426aa34e9,0x51497ae6d1473937,0x4285c255a264eb08,0xa5332572ba75d2fa,0x975fea5d15a9741c,0xdc881997336a5dad,0x21406800300c0d00,0x380895e02001a,0xd3ab0181aa16ea40,0x46893240406812a,0x40606a54ba3020d4,0x95ee640602000721,0xc981040134c20080,0xe12648344c03889b,0xa4a16095b4be56d5,0xf95b456d1d1595a6,0xde56ba799733656d,0xad2bcd6a63cefd4a,0x9d4a9f6a948752b7,0x542dd2ea54ea54ba,0x3d5264ea56ea63ea,0x6dcc7f6a6dcc998f,0x2ef532654cad9534,0x266dcc96b32a671c,0xad9db2a684cb999f,0x2ee77ca99f334693,0xcf7a735ae7c9b59f,0x2e8665ccd9f337ca,0x99cfcb398ae7659c,0xf19673c659cb99e3,0x3fe59cb59e32ce5e,0xb9b966e665ece196,0x738688cb3a4f197b,0x4f5c8cc59e331655,0xcf196b3166dcf1a1,0xf31690cc59df485a,0xccc59cf48662cf99,0xe341678d199e3416,0x76d559e346675d2f,0xaeb55edad3f3661f,0x6daccdb6b456dada,0xd33e4211e4211a9b,0x6898a88210e5e5cb,0x954211a7268c2208,0x4229315c8a264a20,0x89bb898f89ce89bb,0x2ee86ba88d2fa4f5,0xfe88e6fa226c69cb,0x8f99733688e711e4]) = true := by decide +kernel
theorem c136 : R 136 8 (p64 [0x29,0x4a53d2de69cb59e7,0x2d68f368f3e5acb5,0x96b3ce5afa92d6a4,0xd255cdba1338e7cc,0xdb9f355669d319a3,0x49e7bd31a2e71c4a,0xd7999b66e6f8d998,0xc6a1a86318d66398,0x6a51e69a86792664,0xb56426ab0cf14d48,0x526accf350c66798,0x8431932513265ada,0x55cd19573de55ccb,0x9574d4e28939b399,0xea5cdf1df1184230,0x8c210842308c2100,0x42319e588c2319e4,0x88463098220b8230,0x8c2319e188c6a10d,0x2b65b88c2108c230,0x8c6000422004c130,0x92ec08270489a28c,0x8a89968a2e838687,0x8f2a733da39be49e,0x6318c6a18de3525f,0xf25df0cf14c6319e,0x19a8c34bb318d437,0x8d464dd32263b25f,0xce397731d94265fc,0xe39773b663cdb977,0x4265fcfb9a349e7b,0xcfba2f3ece0cfb78,0x343666d399be4600,0x1da2009a0,0x581a00000001c044,0xaf01340b0000001c,0x44a58cc10000e02,0x261c89a04bf95fc0,0x1340e1200d135095,0x60e23d2b668cad9e,0xf2b68b9bf11f2b66,0x6cadb3f4866fcad9,0x96498842108469d0,0x72255a10872258a2,0x12ad14421ce84273,0xb9d2ce10956896f2,0xce72ea12af534e6a,0xcd19ab3de6ad17a2,0x623665ccda1f37e6,0xaccb1bd02100300c,0x400004280820008,0x43bf018080034024,0x4000c8a00c8a01,0x87620401c041200,0x4120032294834032,0x9cf80c0400802218,0x40100622ed04297c,0x2bfc2bac28ac28ae,0x45ccb99b0b5a4ae,0x8421147226dcc544,0xdb8210ef65cbb742,0x1d8a34882208d4ef,0x44c573a874db7425,0xdc273a278eb089bb,0x2ed75ba88d2fa4f5,0xb688d17a23596728,0x8999733688dad1f5]) = true := by decide +kernel
theorem c144 : R 144 8 (p64 [0x18c6318ce5a,0xd2d594d4bf63db63,0x19665a5ab292f58c,0x9fecb5a9696aca3a,0x64dad39ed42592de,0x5ecc99e33ff92f66,0xaf27fd1b9a35d6ab,0xd1ba7f434edd1b99,0xb46e8adb59be432c,0x63192d7969ff6652,0x5abacc96ac632ccb,0x4b564b163271b2d6,0xa7acca4b599ee85a,0xd696ac62709e33ff,0x8ec5199b33466ccf,0x79b34fcec8a3a373,0x366cd1799737c7dd,0x8c6318ce5a7fbacc,0x96ac632ccb4b5652,0x58b1938d96b3a16b,0x5a5ab25bb1184f19,0xffc74abc5199b334,0x66ccf79b345ceb8a,0x1a373366cbd99973,0x7c7218c64b56319c,0xb5a5ab28eb31ebb2,0xd34d9696aca4b596,0x33d58c9c6cb5a5af,0xad2d59496b33dd0b,0x5ad2d592de5ec270,0xaade3a55e2a1cd99,0xa33667bcd9a0e754,0x4fccb99b3668ad4d,0x9be47226084c1084,0x2609821098230042,0x631eb884c60ac213,0x2cf4c46509826084,0xc64e313046300821,0x98232882b0ac265,0xa5a88cca2a5e9216,0x9d55880824a974d1,0x755f753f71d373d5,0x997335d4569bcdf2,0x6563192d58c672d6,0x96aca3acc96ac63d,0x365992c58c9c6cb3,0x3ce85ad696ac96f2,0xf6138554f1d2af15,0xe6ccd19b33de6cd,0x3f3a227665ccd9b3,0x41ea6cdf1d86318c,0x64e364bfe5a71b1d,0xc631938d9665a71b,0x259b2dcb3293765e,0xe2dc9cfeb33d2d66,0x7bb13669eaa797ee,0x95b4668ccd1a333d,0xce79cda32f4665cc,0xda335ae75cdf2043,0x50d4350d4318c6b3,0x1cc3528f34d433cb,0x34b564b565213cd9,0x2d4d4a4cf350cf0c,0xde64b564b584d565,0xc6678c843193251,0x3265ada55cd19574,0x9e55d2795745ce48,0x979b3336a5cdf238]) = true := by decide +kernel
theorem c152 : R 152 8 (p64 [0x118423084211,0x8461184610802118,0xcfcc4231846118d2,0xdc4c11046118c230,0x8c6a098200102110,0x231bc231a5b8982,0xb125d81c260a5f81,0xe4a99a64a16244,0xd1455f456b41f343,0xf143e1997336d1cd,0xf274318de318c6f1,0xa9cb22c6f18c664b,0x7360c6351938cc87,0x39365a64b992d6d3,0x8d12add2d65cccf9,0x933ff92e668cb99e,0xf2e6b59f13cf2e5f,0x7d1b99b32e6f8f0b,0x18c96ac632ccb4b5,0x65258b192d58c671,0x9696aca398c64ddb,0x4dd9bae9b36982ca,0x16fb59a982e95730,0x692cd99a33667bcd,0x9ad775e6fd1b3c73,0x65f5e5199a3d4842,0x25ca10844b944ab9,0x53a86a12e51e44b9,0x421089728956e44b,0x34425ca3c89732e5,0xd46510c53984b99e,0x74c5da97b884fb96,0xb4c5d36754e61357,0x13669cbeb97b4e65,0x4cada72896f2ce9c,0xce3996e9c64e92ae,0x55cab7d32ae5ccab,0x7cef966acf99ab4c,0x655ccf956f8e55be,0x195736655d5b9573,0x5665cab99f2e67dd,0x1fa3f365e8cfb9ab,0x4e5c7cd5ae34c5b0,0xd39ab74e688d31a6,0x356d57d39ab73ae5,0xcd49ab732defccb9,0xb3554a7cd4350d43,0x50c631acc420d4a3,0xdd350d2dcd464b53,0x5213ccde352933cd,0x434b737992d4de84,0xd5350d4330c84319,0x8462a1da55cd1957,0x49e55d0795745e5c,0x9e1997336a5cdf21,0xaa5294f7a7fce395,0x72e68f7692dfd2d7,0xd3cfd376b4d25ad2,0x79cdba1339e76cdb,0x9db5e67fd319a341,0xee0d31a2f5c4efcc,0xb99b66e6f8d098c6,0xa1a86318d662106a,0x51ee9a8696e664b5,0x3426a998f6cd484d,0x5350d43318843198,0x462a1da55cd19573,0xde55ead95741e5c9,0xdd997336a5cdf1c3]) = true := by decide +kernel
theorem c160 : R 160 8 (p64 [0xc6350d435,0xd431acc430d4350,0xd4350cffccc3426a,0x98de37992d592d51,0x2ad13ecde37992d5,0x9444ab44fb63264a,0x264af1b4ab9a32ae,0x7bcaba2b2ae83a13,0x1a732e66d4b9be43,0xb4a529ea4d396b2a,0xe5ad267d25bbfda4,0xb5a4d5a9f4f7a5ac,0xb59573edb1ce39cb,0x3ee72aef9a74ae68,0xd2b9ef41e9aa111a,0x332e66d899be3596,0xb5adcb72d2d7934e,0xd2d756b4d3b4bf7f,0x76e5a9c96b6a4d79,0xa76e7396e4b5b535,0x2f65fda71cbfa136,0x9c759e5ecd79a7c9,0xa735e69cedaabc9a,0x73be97cefaaf5969,0xfa0f19f3be66cefa,0x4f517369311a5b98,0xc6318c697fc470d2,0xddffbfd318d2de5f,0xbfb318c633388d32,0x5fcad952c97f2b67,0x2ca995b46e5fcdba,0x5f36f50d15a2f36d,0x6cdb7f332e66d41,0xc9a3c46318de31a9,0xee59fba2c6f18c63,0x78cc360c637a8635,0x3d33d938ec874db6,0x5a5db992d6c874b5,0x97333e5dab5e4b99,0xa32e67bcb9d473ec,0xf7cb97d332e66ccb,0x9be3e8210b821085,0xc15856e0042e0842,0x170561084c11a578,0x856b0a5f884c97f3,0x8c4604a628842608,0xd40e42e0ac26725a,0x88d6a03529632ce6,0xacafe080817254cd,0x19533de54d6ba167,0xb654be795333654d,0x9f99737ca1c56378,0x46158de118563785,0x6158de132d2d496c,0x785615842b59fb88,0x421584c15b8010ac,0x210856130422084c,0x60b820010211002b,0x98070188f4ac2d4,0xcbd641d4f7d56b98,0xe7af4f9756a7137c,0x950c6378c631bc6a,0x72c8b19f998de353,0xcc9c66c4f9318dea,0x1bc6a7a67b271d90,0xe7eacb4c97325ada,0x71a255ba5acb999f,0x32559f25ccd19733,0xde5cd353ea7a65cb,0xe399733665cdf22a]) = true := by decide +kernel
theorem c168 : R 168 8 (p64 [0x2b0842108421584c,0x1584c00856b41110,0xac2132d21084210a,0xc260ac2601421704,0xc34b792a61cbf14a,0x5e8a5fca5eab1a9a,0x3aaafaa7fa44b31e,0x66ea93ea07d479be,0x4006318c6a1a8635,0x98861a5b98d49bb3,0x3cd434b79ba66325,0x6b0d4f4cf350c661,0x91a64d364e395b35,0x5938d92dd92b654c,0xad9c769b73466dcf,0x7a2b45e6dd279b68,0x8e8cccda8337c89c,0xc6350d4350d431ac,0xc430d4350d4350c6,0x678d031bc6f325ab,0x28895689f66f1bcc,0x96ac96a895689b6c,0x64c944c99cf69573,0x4655cf795745655d,0x1543e376a1ccda97,0x37c83294a53d49a7,0x2d655cb5a4cfa4b7,0xa4b5a9349ab4f7a5,0xacb59573ee84ce39,0xcb3ee72d559a74ae,0x68d2b9ef4568ba1d,0x1b75e666d899be34,0x26318c6a18de3525,0xff11c34b7318d434,0xb73519374d2b4c63,0x1bc6a30c8d325fd2,0x56ca9650997f38e5,0x6ced95336e56d099,0x7f36e68cdb9ef456,0x8bcdb43736e06d0d,0x99b5066f90f10842,0x121095e451148218,0x98c40721084c120a,0x210d821098241445,0x114823952f48a24a,0x954ad21952c492b5,0x52c48e84fb52258c,0xab21a1454ad22a56,0x9392ce68cb3adb2c,0xe8bcc54332ce05cc,0xbb1b2ce6fcb39965,0x1d294a52be5284b1,0x95f295fa95a535e6,0xbc0594c394af94af,0x963284ad35e57ca5,0x7ca57cb194257ca5,0x7ea531661ca57cb1,0x94ad987261330d8b,0xca5fcaf9af2be57c,0xd795fc95f2c657e2,0x57ea58cab95fcc7a,0x90cd1a435b6b3d17,0x42e36690ccda4367,0xe90cdfa4332cc9e0,0x4cd580f35602cd5a,0x1f35687cd5807396,0x7acf5a1f44600d0f,0xa22eb5b2cf9a0b44,0x583d0562b44682af,0x39db43ea7ced9d73,0x4683d5d42a35e65d,0x8daa337ea8dab1fa]) = true := by decide +kernel
theorem c176 : R 176 8 (p64 [0x9821,0x84c60842608c010,0x98c84621304261a5,0xb8982319421084c1,0x3042130460104615,0x84c1194415856b4e,0x3132d2d4466500e2,0x4257f04a95a2e3a6,0x8baabba8bb91aba1,0x2ca999aea4f4de6f,0x92a318c6319cb4d3,0x75992d58c82ecb5a,0x58b18cb32d2d5947,0x42d6b4b564b76370,0x9af34f8e957c9a73,0x6668cd99ef3668ba,0x331db3be66cd9d77,0x32e6f8e403400000,0xe03956e035a,0x8420053d0011a900,0x8e058000000e0388,0xa2380c001c097a04,0x49447025fcafe009,0xa07252c41a23a12a,0xc1cd7a56cd195b55,0xe56d3fbde3ae56cc,0xd95b49e6bceb95b3,0xac99592d592d58c6,0x3396b4b565356641,0xb64d3b525acb19eb,0x69a6c65ad2d6d2d5,0x94742d69c766e2c9,0x6f2f664cd79a7c96,0x3357934e6ccd19b3,0x5d66cdbb46239e77,0xccd9b349ea6cdf22,0x664b564b564b5631,0x9cb599ab3271b25a,0xda69b25ada69b292,0xd5d366144592dd96,0xb4b5f599496b5a5d,0xb5995d9b7b25ecc,0x99c2b0792c66af26,0xccd19b35966cd074,0x5e39665ccd9b33de,0xa6cdf25096b2d611,0xcd3a1334e69cb584,0x334e71c1f9a734e0,0xecd396af366cd116,0xf73fd94c116db3fd,0x8cb0ba5aafe84cf5,0xa9f42675cd1a0f6e,0xd168e399733693cf,0x79d737c7e84c1304,0x21084c1304213046,0x84c641b1304c60,0x8cc54bd14bf1084c,0x130421304601042e,0x9823325ba882b0b,0x9696a2659bc88cca,0x2a5e92130e5f8952,0xb452fdd345d5d5d4,0xfdc8add06663ccd7,0x527a6f37c9f18c63,0x192dd93065fda0bb,0x29ecbf63192dd966,0x59e9b1d326d3066e,0xd993767fcbd99369,0x83377d664dd96b33,0xe5ecc9a7aaf660cb,0xd98343675cd1acb4,0xfd14a2782b04e65c,0xcda4f57e75cdf246]) = true := by decide +kernel
theorem c184 : R 184 8 (p64 [0x982108421304c10,0x84c1180213191444,0x2630561284c1084c,0x130421304601042e,0x2882e4bfa36a97a4,0x992a97e254ad24a9,0x74d1755f756b7249,0x744798f335d13e9b,0xcdf20b44db421084,0x226da25ccc795309,0x5309b6896e89b713,0x625a112e66dba0aa,0x262a26dc26dd1199,0x6842224a25cb9109,0x5b09b68996e98f31,0x65dc26dcf3a56e88,0xf31ea0cc5a272eea,0xcc5a8331e5dd414,0x4cb98b50662d412a,0x9731165cc439733,0x6e5cc4187f44e1ec,0xf39972e667c3b873,0xde1acb99b72e667,0xc2783304e5cd1397,0x2fe679ccb866fc65,0xcbd578f44dd3cf39,0x970c6d2b7fa8344e,0xa0cf3a574ae89ac7,0xa8344e75c2fa7744,0xe65d13b3653e631a,0x86a1a86a18d66218,0x6a1a86a1a8685a66,0x1a06378d464b5351,0x12ad13ecde37992d,0x592d512ad13ed8c9,0x928992b16d2ae68c,0xab9ef2ae8acaba0e,0x91d1fccb99b52e6f,0x9095294a7a934e5a,0xcab96b499f496f0a,0xe92d693569ef4b59,0x6b2ae7db7d9c7396,0x7dce558734e95cd1,0xa573de83d3548a8f,0x665ccdb1337c6858,0xc6318ce5ad2d594d,0x59934d8c852cb5a9,0x696aca4bdb319665,0xa5ab28e9936b4e3b,0x50964b797b3266bc,0xd3e4bd9abc9a73be,0x68cefaaf5969fa43,0x4773be66cefa4f51,0x66f9099a5b98c631,0x8c697fc470d2de16,0xc2b332149a569a5b,0x98c6330c8d325fca,0xd952c97f2b654cad,0xa372fe6dcd19b757,0xe8ad179b69066dc2,0x7997336a0cdf1d76,0x318c9a7cb4d3b329,0x2d75664b56325bb2,0xd696beb3292d667b,0xacc6599663a16b4e,0x3b373631d61b35e6,0x9f258f26ccd19b35,0x5e6cd1746e3be77c,0xcd9b33de65cdf1f8]) = true := by decide +kernel
theorem c192 : R 192 8 (p64 [0x52fc421,0x842e0ac2e4bf008,0x52fe36c6310ad2fc,0x53044264c182e234,0xc314bf1085c15842,0x1304604af1084c11,0xa61cc314bf1584ce,0x4b511ad4986c5e61,0xcc59872fc4040a5f,0xcc79a331eafd15a2,0xf31d2ccc788331e6,0x6cc7b3f32e6f9678,0xb8696e230b8696e2,0x30b8696e2e0b8696,0xe26725a9392b65b8,0xb82e723a8851cc42,0x10ac260b92fc0217,0x235c611099c14bf1,0x105c108561304200,0x422005c13098022,0x57f052a665ca9c83,0x2a6afd15a2f2a52b,0xca987f2a6d4cad9b,0xe58c2e1a5b88c230,0x8c230b82e1a5b899,0xc96a297e2e0b8210,0x8421704c1089c60b,0x931e2f884ce0a5f8,0x882e0842b0902100,0x211002e0984c010,0x4e0a54ceb9533ae5,0x4d5f99345e54a559,0x530f654ccd95b37c,0x9bc4611846118461,0x1842118461080211,0x8d2dc46309823126,0x488c2308c231bc23,0x1a82608c04034230,0x8c6f08c6f08c6a09,0x82e0100d08440098,0x2612648104a16244,0xd145274515450742,0x53443b997336d1cd,0xf27a34b734b7318c,0x6378d497fc470d49,0x6ec836696f2b67c9,0xa5b98de378d46711,0xa64bf95b2a58dc65,0xfce395b39654cfb9,0x5b46e5fcdb9a336e,0x93d07a6b36d28cdb,0x87332e66d419be44,0xe68e2696e68de631,0x8c68db1ad131ccfc,0xcd2dcd154d496ec7,0xae679289f342dd49,0x8d1a65b98d496f5a,0x58f4e85a285c6765,0xb99342d8dbe85cc,0x99cb42e64acba173,0xae68d15a2b41eb9a,0x6349f1361bccb99b,0x32e6f94946596f37,0x65bcdd96f18e30cf,0x98bf1565bc5d8ab2,0xddeec5b8b33e62bb,0x81a1b3e686c516db,0x4367cb15a1b3e564,0xd0d9d734683d5d4c,0x293625c359973366,0x5cdf1ef118423084,0x2118461184610802,0x118d154423184c11,0x46108c231a82608,0x4084400982b126,0x481c260a5f8100e4,0xa99a64a16244d145,0x5f456b424b444944,0x53997336d1cdf218]) = true := by decide +kernel
theorem c200 : R 200 8 (p64 [0x18c64b56319cb5,0xa5ab28eb322db2d3,0x4d92c67ab1938d96,0x96be742d6b4b564b,0x797b09c2b4f8e957,0x8a8736668cd99ef3,0x6683a6f1f732e66c,0xd9a0f5366f8efb18,0xca328c659966398c,0xa4b579aca722cb2d,0x2d669c1d64c99eac,0xe48767a64cb59ab4,0xc594b5ad2d7cea17,0xc64c9a173265ada6,0xccd19b33de6cccba,0xf4d5368f99b3636,0xa6cdf21f42114451,0x12150e4483441137,0x513ee7dbad453515,0xd10a22884fba2300,0x51a9028a4bd8fe8a,0x3a3eba142e12ae55,0xcc9d6114a664af57,0x4eba5f52ebfd4ba0,0xf52e83a6b1ef32e6,0x6d4bba24766318c6,0x31bc6a4bfe238696,0xf46cc6350d2dcd46,0x1a5698c6a1bc6a30,0xc8d325fcad952c70,0x72fe71cad9cb2a66,0xdcada372fe6dcd19,0xb75b69cd179b699e,0x6dc7b997336a0cdf,0x2196318c63396b4b,0x56535664b596ac63,0x2d6a5a5ab292c6cc,0x65ad4b4b5651d0b5,0xa71d9c1b25bcbd99,0x335e69f258cd5e4d,0x39b33466cd579b34,0xfd328f19df3366cd,0x15a9b37c848c631a,0x5b98d496f2ff91d5,0x1c346f318d496e63,0x525bccf6417e2391,0xe4c63198646992fe,0x56ca9637397f2b65,0x4cad59f2fe6dcd19,0xb79168ad179b697e,0x6dc4599733665cdf,0x2161184231842308,0xc231a82147300846,0x3471108c68de2308,0xc61304411846108c,0x6f08c260800d08c2,0x308c6f08c6f0982e,0x100d08440098261,0x25d810459a244d14,0x55f45174565425d4,0x44399733665cdf26,0xc318c631bdcb2386,0xf18c664b7360c631,0xbc6a30c8732d2b5c,0xc96b69c68956e9b7,0x2b67ff25ccd19733,0xde5cd179b696e5cc,0x77a3733665cdf1b0]) = true := by decide +kernel
theorem c208 : R 208 8 (p64 [0x18c6a50c6a59923,0x50c34653325a9a10,0x24c6f1992d588448,0x5378d2dfd25592d5,0x92d512ad12de7dc9,0x363190a17bad9b4a,0xb9a32ae7bcaba0f2,0xae48a7f20f32e66c,0xcb9be41c6318c6a7,0xb96470d374c6f1a8,0xc8466c407318c6f1,0xa8cb21cc70f695b2,0xa592d6d38d12add3,0xee56ad7e4b99a32e,0x67bcb9a6b36d3ecb,0x991f32ef8ccb9be3,0xb96b5adcb5a5acd3,0xd5a5fc63b7284db9,0x2d6d49af016dce72,0xdc96b6a6a41cbfb7,0x25ada5bb1f61f35e,0x69f352af934e77cd,0x19df3de83d354f64,0x1677ccd9df67e65c,0xdf20164b5a4cf651,0x92d6933d94e4b596,0xf33d92d612d66acc,0xf64b564b563246b2,0xccb4b59a6e67230b,0x2d34d909aacb5acc,0x7238cc2258cb5b4d,0x999736675cd99ef4,0x1e9aa79207366d4c,0xd59be47e84210846,0x9d096b2d513e51a8,0x42896343d109568a,0x210e742109568a4b,0xd74b384255a25bcb,0x39cba84abd4d39ab,0x3466acf79ab7ce89,0x90199733687ccb9a,0xb32c7bd92d6933d9,0x465194e4b764b5b4,0xd364b56318ce32cc,0x84b596bc8becb4d3,0x6426ab2ceb31c89b,0xbc6611896b69b33a,0xe6cceb9b35fe88d3,0x54ee3fe6cd8d9ab3,0x7c7b0c6378c631bc,0x6a72c8b1a2a99938,0xcd8806637a8c9c76,0x43a3eb2d325cc96b,0x69c68956e96b2e66,0x7cc95abc9733465c,0xcf79734d53aa7397,0x322e65ccd99737c7,0xa0c6350d4318c6a7,0x2c871a9e7ba6a1bd,0x2de2e99907cd89ca,0x6648937b1354d437,0xa8cb21cc70bcc511,0xd62a1f25ccd19733,0xde5cd07a0f41e5ca,0x71997336accdf1ee]) = true := by decide +kernel
theorem c216 : R 216 8 (p64 [0x318c6a50c6a,0x5992850c350d4a1a,0x389992d4d09aa635,0xd4a4cf378de64b5,0x64b544ab44fb378c,0xc96ac4224db18c9d,0xbf56fda55cd1957,0x3de55d6595741d47,0x91799733665cdf22,0x4318c6a18d4b324f,0xa186a18d1bccc96a,0x6818de3325a99087,0x626f1a5bfa53b25a,0xb25aa255a25bcfb9,0x4ac632542fb5bb69,0x5734655cf795745e,0x55ca351a45665ccd,0x99737c8484215856,0x158561084cb0042b,0x5851b442e084c11a,0x535c42e0ac2e0ac2,0x6725a88d6a034a75,0xe2e0b82e0ac26725,0xa88d6a034a932210,0x982332354ac20205,0x6d4d1d4f7d515d50,0x751644f5337567e6,0x5cdf26e130d41184,0xc3504c3504c3504c,0x3504c3504c232141,0x304c1098c9422609,0x8c93e26084265802,0x131828d621584480,0x856130561300e020,0x56158561300e0204,0x22014c13a65ba75b,0xa7bba8aba83a8922,0x2eb5309be50e2108,0xc2308c2308c23084,0x610802118d411846,0x308c68d221304499,0x22118d4118d41304,0x624046118de1184c,0x11808038463784c1,0x58080384c1126480,0x942c489a289ee8a0,0xe8a2a8a0e850f32e,0x66da39be4e0631a8,0x6a18c635396438d4,0xf569350de31bd2dc,0xcc360c6f52679a8c,0x93a6f626a9a86f50,0xcc321cc713cc511d,0x62a1f25ccd19733d,0xe5cd07a2b45e5ca8,0x5997336accdf2051,0x8461184c1304c13,0x421080211994118,0x4c60a85884cb4b51,0x1264884c3504c350,0x461188c84fb11856,0x1304cb4b51300e05,0xb15856132d2d40e,0x50b108802304e9a,0x2e9eee996ea2aea0,0xf68c87bac6da39be,0x506842288a224da1,0xc893288226ea27dc,0xfbae28a227da3519,0xd104427dcf34227d,0xd267a26dea77a292,0xf64ba28e7ea88221,0x2ae55a264eb08a53,0x3257cba75d2fa975,0xfea5d07a97455419,0xd997336a5dd1269]) = true := by decide +kernel
theorem c224 : R 224 4 (p64 [0x65192d58c,0x6338cb3212d58ca3,0x28ca329c96ec96b6,0x9a6c96ac96ace479,0x6599096acb22cc72,0x294f1984625ada6c,0xd2f9b35d66cd6da9,0x745d4a9239b33366,0xae6d1f49572ae55c,0xab9732e667d87a37,0x4666acef9ab4c6ea,0xcab91f2ae6dcab84,0xb2ae05cab9ab3ae5,0x5ccf9732ae6ccab9,0xab4466ad3195747e,0x86b8da874167ccf3,0xa575be82ae1a3739,0x675cb9a773d6a7cd,0x9ade4e6c96aca325,0xab392d592d612d58,0xc96ace47565a69b2,0xc649f659969a6c7,0x32ccb31c8e330896,0x32d6d366e6cd99ef,0x366baeb1c7aa4c8e,0xcd9b53356ec8e932,0x73b1939d9498339d,0x939e139d8c942c64,0x9f647365990659fb,0xb2d3fd8e44dbb4c1,0xb4ff639130592ed1,0x31673daa1dcddff8,0xaea1d17a87595489,0x1ba876a688dd91fb]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0) (appendSafe (cs c8) (cs c16))) (appendSafe (appendSafe (cs c24) (cs c32)) (appendSafe (cs c40) (cs c48)))) (appendSafe (appendSafe (cs c56) (appendSafe (cs c64) (cs c72))) (appendSafe (appendSafe (cs c80) (cs c88)) (appendSafe (cs c96) (cs c104))))) (appendSafe (appendSafe (appendSafe (cs c112) (appendSafe (cs c120) (cs c128))) (appendSafe (appendSafe (cs c136) (cs c144)) (appendSafe (cs c152) (cs c160)))) (appendSafe (appendSafe (appendSafe (cs c168) (cs c176)) (appendSafe (cs c184) (cs c192))) (appendSafe (appendSafe (cs c200) (cs c208)) (appendSafe (cs c216) (cs c224))))))
end Cp11u2d2
namespace Cp11u2d1
def R := chunk book p11u2d1 p11u2d2 228 10
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d1 i n := chunkSafe Cp11u2d2.safe ok
theorem c0 : R 0 8 (p64 [0x3fd148fd4529,0x147da2948a8a5228,0xf94527bd39a291ee,0x3d4798f11de3b514,0x8eb1d239cf78e51c,0x63851e8df47a3746,0xda3d47e3646ba455,0x6e94d39a734e61f5,0x22a735069cd7aa0b,0x3e2a553ba854be11,0x4219eb3da35469a0,0xb3fe58080d01a1d4,0x681d44a034ea885,0x1a1f406865018d1,0x19e80d03a8951ea9,0x5019ef60680d0f8c,0xd40698501a1d47ea,0x3d52a033debdd0ea,0x214069851da1954e,0x9bd52a0754e9155b,0xa534328b50caa743,0xebd4f8a4742e8d51,0xbaf53d6cb420af56,0x22cb4ff9810cb41a,0x32506a1941a31d06,0xa2541a89528a0d3d,0xe31461a794c29e46,0xa794669e5198bf4,0xf27bd2ca0517a965,0x19a0546694502ac5,0x4e68650ca9153a89,0x541a1944aa0d0ca5,0xb4167c523a8d46a8,0xdd6f83f3d67b56f9,0xff5be7acad45d9fb,0x4367ed0d8b93f69d,0x5169fb16e7ed189f,0xb5722d4fdab9166a,0xe4f7b035722c55ca,0x6b15eae50dac5436,0x8fd7ba1b4d686d18,0xa1b63a9ec56a1b54,0xe9cd16a19522a750,0xcab74c682cf8a474,0x2ec551bb155e2cb4,0x1e9eb3dac5593965,0x8ab41a2a506a1941,0xa93517a255068353,0xaa254de8353a8a71,0x4a9e530a794ca9e5,0x198a34f228519aa9,0x4f27bd2ca055aa96,0x51989f4b227519aa,0x94b2b1539a1944aa,0xd0cab744aa0d0ca,0xb749a96d2da0b49e,0x91d46a3546eb7c05,0xb9f3dab7dccadf3d,0x660426d3a8994ea2,0x5d3aa5b4eaa0d3a8,0x951262444788d116,0x9d44488710abd441,0xa8f1021fc3eaa750,0x6add059f148e85d1,0xaa37076024f59ed3,0xd67ac70c3da910f2,0xa4562877522a943a,0x8735be1c55d9eb52,0x2a943786d0d61a43,0x38650c61842f85d0,0xb6164f58575fe154,0x29b290a213c2684b,0x92aecf58475ce11,0x421b2d082b7c1fb2,0xd07ab7c1db2d5be8,0x2c1c9eb5be7ad6fa,0xef2aa06ea941aaa5,0x660c41782d056a9,0x41482704a08c1081,0xf03a06c0c81702a0,0x4c0880f01a02c04b,0xe300e01401801160]) = true := by decide +kernel
theorem c8 : R 8 8 (p64 [0x3ea7d51,0x89f52aa7d4a99f54,0x5e7d517a513ea7bd,0x35aa9552544faa61,0x3ea9b4fa9f53deaa,0x52ca314da8c517a3,0x145e94518ac51ca9,0x8519a6b15e8cc5fa,0x6b4a68cc51a0d45e,0xaa506a5b4167c58f,0xa8d6fe8dc2e81f3d,0x67b58f9ff63e7acb,0x5a87be87be94a53d,0x43e6754e59d5a1ef,0x29e53687bceba53a,0x1ef3e652e87be87b,0xe875ca4d0f9d0fa9,0xef553ef1d53aa72d,0x5c8e34069e55ca79,0x1427cd25a4f49691,0xd25a1746a8dc2d81,0xd3d67b5acb8d26af,0x7bc51fc75fc75d58,0xf8f794528676516f,0x8a0f89ff8eb93df1,0xef407e4b3e4928fd,0x1fa03246924ecaf7,0x2023857ba595ee80,0xc6daf754e76528af,0x7276a4552a5910ab,0xdd059f148e85d1aa,0x8b0aa14c9c9373d6,0x7b4f59ff2a4a5288,0xfe87be94f7910a07,0x3967ee84d544933a,0x1efa131a1d7f1d5f,0x231f22125f43de8c,0x537d11fa4947e8fd,0x10d118a1b47a8750,0x2a1b40abd510ad33,0xe291d0bad346ab4d,0x1bb290a27acf6b15,0x3fe4be754ea9d525,0xa755019d547a87cf,0x992b3aa7bcfca1f3,0xaa4a4ea9273aa7cc,0xea9f324a754f7a6d,0x3aa80c91a214428f,0xd589f94d637d109f,0x31b6885298bd4d6b,0x5441a3d3f2aa53ca,0xf54167c54aa1750a,0x97c278173d67b51a,0xa354167fcb2e94a2,0x3fa1efa53c7f4f99,0xd546275684854491,0xfa1efa11da11b3aa,0x754eaa313aa9248c,0xd0f7a3147e9bd52d,0xf7a49a22147eac5,0x18a1b47a80d2ca1b,0x4b2a3cf9ad33e291,0xd0bad33d6b4d1b84,0xd02acad56b153fe5,0x1a72ce59cb396764,0xe59173ea7d4fa9f5,0x22a72cf79cb55272,0xd309cb3f272d179c,0xb3ea944e59ef3b28,0xc4fca31462945288,0xd94c28cd189f54a2,0x8c562a3313e814fa,0xaa940a96d059f163,0xe85dbfa3709604cf,0x59ed63e7fd8f9eb2,0xb52267ed0da3f3f6,0x7bd0d9113f698cfd,0x90f3f68c4fdab921,0xaca4859fb3deae48,0x49fb20eae535ab94,0x62ae51d9054368fd,0x3d9034367bd7b901,0x4369ad0da314a294,0x46ba3b40a86d8ea5,0x913a98d05a4f48ea,0x7d8aa3562a8d4248,0x113d67b58aacd2ec]) = true := by decide +kernel
theorem c16 : R 16 8 (p64 [0xea9ef3aa7,0xbd03a3f3aa7bd14a,0x533aa9d4f9a5b3aa,0x9d4ea9d540e75514,0x9d53e6754faa7551,0xe86cd29d5316754f,0x99d53ea755169fb4,0x3e754fa9fb45280d,0x69fb41a9d4f9a99,0x416a6505a4751aae,0xd1b87105aa6556a6,0xf3fe56b4a50dfd0f,0x7d0ded0f7fa86ecd,0xc9cb43743deb4cc4,0x985a1d52cf44d6aa,0x69e283426275494d,0x8e9cb552ae484f8,0x9e9b736a754929b3,0x51e72d28ab93623d,0xc688c557229c4ab7,0xd4167c523a1746a8,0xd513a270de0a4f59,0xed3d67fcb0cf79ef,0x35e7bcd69ef3566a,0x4d39a530e60cf796,0x92ca7bd549513de6,0x8cd099f33aaa4cd8,0xf519e30c5a8a5126,0xcad059f148e85d13,0xa550da09cf59ed3d,0x67fc79287be87be9,0x4a53d43e6754e59d,0x53ae66687bcea997,0xa1ef3eaaa687be87,0xbd699d7a1d5a1f5a,0x7a8756872cfd8f34,0x69e4fda791227cd,0x259f14968d525a8d,0x7d28dc358253d67b,0x5ac9ff23e3ae654e,0xb9933ae7f4eb9fd3,0x2275cf798f31a984,0xc598930e614c19d7,0x3ae7bcb99632c275,0xd309d72924fceb98,0x127a75d629272369,0x84838f1606985819,0x7f1d2c0d53a6117e,0xc0d62a6111ec0d05,0x9f148e9fd1aa370d,0x219cbe97b3d67b4f,0x59ff2eca1efa1efa,0x5294f50f99d53967,0x5687bcbc977a1ef3,0xe65d687bcfaa6fa1,0xefa1efa1d73de5cc,0xf9d0fad3de3aa754,0xe5ab91de80d3cab9,0x4f2234f9a4b3e292,0xd23a4b42e8d51b86,0x50c67acf6b593fe4,0xbe754b89d53aa754,0xb79f34527ccf996d,0x3aa7bcb59f33aa5a,0x4b39653aa58cb09f,0x33e67bd34a6d3e68,0xcea9f33aa7cc929,0xd558a7e5358ed43e,0x334af8e943e57460,0x8b14ca22d14a6d55,0x28a595a0b3e2a553,0xba854be184119eb3,0xda91d23a0b3fe5d9,0x43df43df4a529ea1,0xf33aa72cead0f795,0xb2b343de75cabd0f,0x79f53de9bd52d0f7,0xd0f7d0ebd0f99ef4,0xd27d69ef1d53aa72,0xd5ca294069e55ca7,0x94ea7cd259f14967,0xad25a1746a8dc2f8,0x21532c45ac9ff275]) = true := by decide +kernel
theorem c24 : R 24 6 (p64 [0x287b,0xcf7d29ea1ef3e675,0x4e19cb3ab43df43a,0xe6568754b8d0fad2,0x86f687bfc64687bc,0xea96d3aa9d4e5a51,0x3aa71fd43ab43964,0x4c7fa031962ec558,0x9b3e692cf8a4b42e,0x92d4aa3546e1ec1b,0x9eb3da7acff93dd2,0x943de8ffd447e885,0x39c139681e86fe9,0x437b43de64e87568,0x8c69e28f43aa4b68,0x72d0d911f2b1492a,0xc4ea92b43aa3ce59,0x15436b147ea1d192,0x86c54899442b4cf8,0xa4742eb4d1bad350,0xa1e41a9eb3da7acf,0xf9467bdef1d73de9,0xa51ea1f3b28a7c6b,0x7c7f7c75cc8f8f79,0x6ff155f1d7f1d756,0x3e47e80fc76531a4,0x51f68850ca2d4063,0xe510aa73b294531a,0xc543225d1eb293e2,0x91d0bb2946eb143b,0xb2938a7ad889eb3f,0xe4e47ccf9a213e68,0xf4f99f34ea96d269,0xf33766acf998f3e6,0x8a4f9a292da7ccf7,0x9533e651510a3d3e,0x68f495a2147e45c8,0x7a4543e8f47ca1f4,0xa631c5ba4d4b68a5,0x26a6f45296d5b9f1,0x48e85d1aa370ea0c,0xd5b9ed56eafcf59f,0xf2b53aa9d4f7aa53,0xaa7bd03a7547ea94,0xea9ef4529d529aa5,0x3aa9d4faa754dea9,0x4eaa753aa70ceaa0,0x73827550f9d53e69,0xd52d9f53aa6e4d49,0xd531a754f99d53ea,0x754a1a0743e754fa,0x9fb45280d069fb45,0xe9d4f9a993d6a650,0x5a4742e8d51b8730,0x62a6564a6f3fe646,0x72ce59cb396764fa,0xa4d3ea7d53aa8f39,0x669ce5a613965ace,0x5a2f3967d5289cb3,0xde764e59f94627d5,0x189f522a72d1fa73,0x432895189f54a28c,0x55ba25506834faa6,0xf41a96d389f148e8,0x5d1aa375be0bcf59,0xed4e27ad389eb2b5]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0) (cs c8)) (appendSafe (cs c16) (cs c24)))
end Cp11u2d1
namespace Cp11u2d0
def R := chunk book p11u2d0 p11u2d1 30 9
theorem cs {i n v : Nat} (ok : R i n v = true) : SafeN p11u2d0 i n := chunkSafe Cp11u2d1.safe ok
theorem c0 : R 0 1 (p64 [0xed190e5190dd190d,0x4330c42f0b42b0a4,0x27094230841f0741,0xb06417054130440f,0x340b02407016591,0xfc652ec8b2a4ab00,0xc0117c6117c731b8]) = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, p11u2d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0)
end Cp11u2d0
theorem close11u2 : ¬Possible full target (MorningSuffix.rootState 11 2) := Cp11u2d0.safe 0 _ (by decide +kernel)
end ExactFront

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness14 : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 9]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [5, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [1, 14]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [10, 16]⟩, ⟨.not, [15]⟩, ⟨.and, [17, 18]⟩], 19⟩
theorem upper14 : HasCircuitSize 6 (fun x : Fin 6 → Bool => (3712944147733414916 : ℕ).testBit (tableIndex x)) 14 :=
  ⟨witness14, by simp [witness14, FanInTwo], by decide, by decide +kernel⟩

end PEqualNP.Outside.V_meta_127642__k14

open PEqualNP.Outside.V_meta_127642__k14 in
theorem PEqualNP.Outside.V_meta_127642__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3712944147733414916 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3712944147733414916 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) := by
  refine ⟨upper14, ?_⟩
  intro s ok
  obtain ⟨b,u,total,bm,um,run⟩ := Core.MorningSuffix.counts ok
  by_contra! short
  by_cases h10 : b ≤ 10
  · apply ExactFront.close10u3
    exact ⟨b,u,by change b ≤ 10; omega,by change u ≤ 3; omega,run⟩
  ·
    apply ExactFront.close11u2
    exact ⟨b,u,by change b ≤ 11; omega,by change u ≤ 2; omega,run⟩
