import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2
namespace PEqualNP.Outside.V_meta_127873__k14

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
def full : Nat := 18446744073709551615
def target : Nat := 12370149300818009407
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
def rows (w : Nat) := grid 128 * clip w
def diagonal (w : Nat) := (grid 127 * clip w) &&& grid 128
def cols (w : Nat) := diagonal w * full
private theorem clipBound (w : Nat) : clip w < 2^64 := Nat.and_lt_two_pow w (by decide)
private theorem clipBit (w r : Nat) (hr : r<64) : (clip w).testBit r = w.testBit r := by
  have f : full.testBit r = true := by rw [show full=2^64-1 by decide,Nat.testBit_two_pow_sub_one];simp [hr]
  simp [clip,Nat.testBit_and,f]
theorem diagonal_eq (w : Nat) : diagonal w = tile 128 (fun q=> if (clip w).testBit q then 1 else 0) 64 := by
  apply Nat.eq_of_testBit_eq
  intro j
  let q:=j/128
  let p:=j % 128
  have hp : p<128 := Nat.mod_lt _ (by decide)
  have pos : 128*q+p=j := by dsimp [q,p];omega
  simp only [diagonal,grid,tileMul,Nat.one_mul,Nat.testBit_and]
  rw [←pos,tileBit 128 (fun _=>1) (by intro; decide) 64 q p hp,
    tileBit 128 (fun t => if (clip w).testBit t then 1 else 0) (by intro t;split <;> decide) 64 q p hp]
  by_cases hq : q<64
  · by_cases z : p=0
    · rw [z]
      have align : 128*q+0 = 127*q+q := by omega
      rw [align,tileBit 127 (fun _=>clip w) (by intro; exact lt_trans (clipBound w) (by decide)) 64 q q (by omega)]
      cases h : (clip w).testBit q <;> simp [hq,h]
    · have one : (1 : Nat).testBit p = false := Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
      cases h : (clip w).testBit q <;> simp [hq,h,one]
  · simp [hq]
theorem rows_eq (w : Nat) : rows w = tile 128 (fun _=>clip w) 64 := by simp [rows,grid,tileMul]
theorem cols_eq (w : Nat) : cols w = tile 128 (fun q=> if (clip w).testBit q then full else 0) 64 := by
  rw [cols,diagonal_eq,tileMul]
  congr 1
  funext q
  split <;> simp
end MorningSuffix.Matrix
namespace MorningSuffix.Matrix
open SixInputPrefix
def sparseTarget := rows target &&& cols (full ^^^ target)
def bad (mono : Bool) : List Nat → Nat
  | [] => 0
  | w::ws => failureMask mono (rows w) (cols w) ||| bad mono ws
def cuts (mono : Bool) (ws : List Nat) : Bool := (sparseTarget &&& bad mono ws) != sparseTarget
private theorem rbit (w q p : Nat) (hq : q<64) (hp : p<128) :
    (rows w).testBit (128*q+p) = (clip w).testBit p := by
  rw [rows_eq,tileBit 128 (fun _=>clip w) (by intro;exact lt_trans (clipBound _) (by decide)) 64 q p hp]
  simp [hq]
private theorem cbit (w q p : Nat) (hq : q<64) (hp : p<64) :
    (cols w).testBit (128*q+p) = w.testBit q := by
  rw [cols_eq,tileBit 128 (fun t=>if (clip w).testBit t then full else 0) (by intro;split <;> decide) 64 q p (by omega),clipBit _ _ hq]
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
  let q:=j/128
  let p:=j % 128
  have hp0 : p<128 := Nat.mod_lt _ (by decide)
  have eq : 128*q+p=j := by dsimp [q,p];omega
  have hit := h.1
  rw [←eq,sparseTarget,Nat.testBit_and,Bool.and_eq_true_iff] at hit
  have raw := hit.1
  rw [rows_eq,tileBit 128 _ (by intro; exact lt_trans (clipBound _) (by decide)) 64 q p hp0,Bool.and_eq_true_iff,decide_eq_true_eq] at raw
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
def pairTargets := rows full &&& (rows target ^^^ cols target)
def difTable (ws : List Nat) := ws.map (fun w => (w,rows w ^^^ cols w))
def except (i : Nat) (ds : List (Nat × Nat)) : Nat :=
  ds.foldr (fun p acc => if p.1 = i then acc else p.2 ||| acc) 0
def sensitive (ds : List (Nat × Nat)) (i : Nat) :=
  collapse 128 6 (pairTargets ^^^ (pairTargets &&& except i ds)) &&& full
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
  have atBit (v : Nat) : (rows v).testBit (128*q+r)=v.testBit r ∧ (cols v).testBit (128*q+r)=v.testBit q := by
    have bound (n : Nat) : clip n < 2^64 := Nat.and_lt_two_pow _ (by decide)
    constructor
    · rw [rows_eq,tileBit 128 _ (by intro;exact lt_trans (bound _) (by decide)) 64 q r (by omega)]
      simp [hq,clip,Nat.testBit_and,hit.2]
    · rw [cols_eq,tileBit 128 _ (by intro;split <;> decide) 64 q r (by omega)]
      cases e : v.testBit q <;> simp [hq,clip,Nat.testBit_and,e,(dom q).mpr hq,hit.2]
  have good : pairTargets.testBit (128*q+r) = true ∧ (except w (difTable ws)).testBit (128*q+r) = false := by
    rw [Nat.testBit_xor,Nat.testBit_and] at yes
    cases a : pairTargets.testBit (128*q+r) <;> cases b : (except w (difTable ws)).testBit (128*q+r) <;> simp_all
  have yesPair := good.1
  simp only [pairTargets,Nat.testBit_and,Nat.testBit_xor,(atBit full).1,(atBit target).1,(atBit target).2,hit.2,Bool.true_and] at yesPair
  refine ⟨hit.2,q,(dom q).mpr hq,?_,?_⟩
  · intro eq; simp [eq] at yesPair
  · intro v hv ne
    have inside : (v,rows v ^^^ cols v)∈difTable ws :=
      List.mem_map.mpr ⟨v,List.mem_toFinset.mp hv,rfl⟩
    by_contra diff
    have d : (rows v ^^^ cols v).testBit (128*q+r) = true := by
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
  decide (ws.Nodup ∧ vs.Nodup ∧ budget+2 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let diffs := difTable ws
     let sensors := vs.map (fun w => (w,sensitive diffs w))
     sensors.all (fun a => sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem matrixClique_sound {s : State} {vs : List Nat}
    (pass : matrixClique s.words vs s.bin = true) : ¬Possible full target s := by
  simp only [matrixClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨nd,nv,high⟩,included⟩,covered⟩ := pass
  rintro ⟨b,u,hb,hu,run⟩
  obtain ⟨m,⟨c,small,proper⟩,fit⟩ := run.binRun.color
  have distinct {i j : Nat} (hi : i ∈ vs) (hj : j ∈ vs) (lt : i < j) : c i ≠ c j := by
    have get (k : Nat) (hk : k ∈ vs) :
        (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
      List.mem_map.mpr ⟨k,hk,rfl⟩
    have clause := covered _ (get i hi) _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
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
  decide (vs ≠ [] ∧ ws.Nodup ∧ vs.Nodup ∧ budget+1 < ws.length+vs.length) &&
    vs.all (fun i => ws.contains i) &&
    (let ds := difTable ws
     let sensors := vs.map (fun w => (w,sensitive ds w))
     sensors.all (fun a => bothSigns a.1 a.2 &&
       sensors.all (fun b => decide (b.1 ≤ a.1) || sensorEdge a b)))
theorem binateClique_false {s : State} {vs : List Nat} {b m : Nat} {c : Nat → Nat}
    (bfit : b≤s.bin)
    (small : ∀ i∈s.words.toFinset, c i < m)
    (proper : ∀ i∈s.words.toFinset, ∀ j∈s.words.toFinset, Clash full target s.words.toFinset i j → c i ≠ c j)
    (marked : ∀ i∈s.words.toFinset, (∃ r q, Sense full target s.words.toFinset i r ∧
       Sense full target s.words.toFinset i q ∧ target.testBit r=target.testBit q ∧ i.testBit r ≠ i.testBit q) → 0<c i)
    (fit : m+s.words.toFinset.card≤b+2) (pass : binateClique s.words vs s.bin=true) : False := by
  simp only [binateClique,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem,
    Bool.or_eq_true] at pass
  obtain ⟨⟨⟨notEmpty,nd,nv,high⟩,included⟩,covered⟩ := pass
  have get (k : Nat) (hk : k∈vs) :
      (k,sensitive (difTable s.words) k) ∈ vs.map (fun w => (w,sensitive (difTable s.words) w)) :=
    List.mem_map.mpr ⟨k,hk,rfl⟩
  have used (i : Nat) (hi : i∈vs) : 0<c i :=
    marked _ (List.mem_toFinset.mpr (included _ hi)) (bothSigns_sound (covered _ (get _ hi)).1)
  have distinct {i j : Nat} (hi : i∈vs) (hj : j∈vs) (lt : i<j) : c i ≠ c j := by
    have clause := (covered _ (get i hi)).2 _ (get j hj)
    have edge := matrixEdge_sound (Nat.ne_of_lt lt) (clause.resolve_left (Nat.not_le.mpr lt))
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
  let nd := decide ws.Nodup
  pairs.filterMap fun k =>
    if nd && decide (bin+1<count tail.length a.1 b.1 k.1 k.2) then none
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
    rw [childSize (of_decide_eq_true nd) ha hb fresh ka kb (inv==0)] at card
    have greater := of_decide_eq_true large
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
    chainB full s.words (rs.headD 0) rs.tail && decide (2^s.inv ≤ successiveDrops target (rs.headD 0) rs.tail)
theorem packedHint_sound {s : State} {code : Nat} (pass : packedHint s code = true) : ¬Possible full target s := by
  unfold packedHint at pass
  split at pass
  · exact Matrix.matrixClique_sound pass
  · split at pass
    · exact Matrix.binateClique_sound pass
    · rintro ⟨b,u,_,ufit,run⟩
      obtain ⟨chain,high⟩ := Bool.and_eq_true_iff.mp pass
      have lo := of_decide_eq_true high
      have hi := checked_chain_bound run chain
      have le : 2^u ≤ 2^s.inv := Nat.pow_le_pow_right (by decide) ufit
      omega
def edges (book : Codebook) (next : Nat → Option State) (width : Nat) : List State → Nat → Bool
  | [], _ => true
  | t :: ts, s =>
    let code := s % 2048
    let tail := s >>> 11
    if code < 512 then
      decide (next code = some t) && edges book next width ts tail
    else packedHint t (book.symbols[code-512]?.getD 0) && edges book next width ts tail
theorem edges_sound {book next width ts s} (later : ∀ i t, next i = some t → ¬Possible full target t)
    (ok : edges book next width ts s = true) : ∀ t ∈ ts, ¬Possible full target t := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [edges] at ok
    split at ok
    · obtain ⟨found,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact later _ _ (of_decide_eq_true found)
      · exact ih rest _ tail
    · obtain ⟨cut,rest⟩ := Bool.and_eq_true_iff.mp ok
      intro z hz
      rcases List.mem_cons.mp hz with rfl|tail
      · exact packedHint_sound cut
      · exact ih rest _ tail
def rowOK (book : Codebook) (next : Nat → Option State) (width : Nat) (s : State) (data : Nat) :=
  !doneAt target s && edges book next width (Fused.children s) data
theorem rowOK_sound {book next width s data} (past : ∀ i t, next i = some t → ¬Possible full target t) (ok : rowOK book next width s data = true) : ¬Possible full target s := by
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
  | k+1, v => if v == 0 then [] else dictionary[v % 256-1]?.getD 0 :: extras dictionary k (v/256)
def decodeState (dict : Array Nat) (total code : Nat) : State :=
  let u := code % 4
  let xs := wordsFor roots ((code/4) % 64) ++ extras dict 5 (code/256)
  ⟨xs.foldr insertWord [],total-u,u⟩
def SafeN (bank : Nat → Option State) (first len : Nat) :=
  ∀ i, first ≤ i → i < first+len → ∀ t, bank i = some t → ¬Possible full target t
theorem appendSafe {bank start a b} (x : SafeN bank start a) (y : SafeN bank (start+a) b) : SafeN bank start (a+b) := by
  intro i lo hi
  by_cases cut : i < start+a
  · exact x i lo cut
  · exact y i (by omega) (by omega)
theorem noNext (i : Nat) (t : State) (h : (none : Option State) = some t) : ¬Possible full target t := by contradiction
end SixInputCompact
namespace SixInputCompact
open SixInputPrefix
def fieldsAt (pages : Array Nat) (width i : Nat) :=
  let word := pages[i / 16]?.getD 0
  (word >>> (width * (i % 16))) % (2^width)
def pageBank (dict : Array Nat) (total n width : Nat) (pages : Array Nat) (i : Nat) : Option State :=
  if i < n then some (decodeState dict total (fieldsAt pages width i)) else none
def chunk (book : Codebook) (bank next : Nat → Option State) (width : Nat) : Nat → Nat → Nat → Bool
  | _, 0, _ => true
  | start, len+1, code =>
    match bank start with
    | none => false
    | some s =>
      let n := code % 2048
      let bits := code / 2048
      rowOK book next width s (bits % (2^n)) && chunk book bank next width (start+1) len (bits >>> n)
theorem chunkSafe {book bank next width len start code}
    (later : ∀ i t, next i = some t → ¬Possible full target t)
    (pass : chunk book bank next width start len code = true) : SafeN bank start len := by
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
namespace MorningSuffix
open SixInputPrefix PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
private theorem rootCert : Matrix.binateClique roots [12297829382473034410,14757395258967641292,18374966859414961920,18446462603027742720,18446744069414584320] 9 = true := by decide +kernel
theorem rootLimits {b u : Nat} (run : TwoRun full target b u roots.toFinset) : 10 ≤ b ∧ 2 ≤ u := by
  constructor
  · by_contra! small
    have cert : Matrix.binateClique (rootState 9 u).words [12297829382473034410,14757395258967641292,18374966859414961920,18446462603027742720,18446744069414584320] (rootState 9 u).bin = true := rootCert
    exact Matrix.binateClique_sound cert ⟨b,u,by change b ≤ 9; omega,by rfl,run⟩
  · have bound := checked_chain_bound (r := 0) (xs := [6,14,46]) run (by decide)
    have two : successiveDrops target 0 [6,14,46] = 2 := by decide
    rw [two] at bound
    by_contra! small
    have cases : u = 0 ∨ u = 1 := by omega
    rcases cases with zero|one <;> simp_all
theorem exactLower
    (nine : ¬ Possible full target (rootState 10 3))
    (ten : ¬ Possible full target (rootState 11 2))
    (s : Nat) (ok : HasCircuitSize 6 (fun x : Fin 6 → Bool => target.testBit (tableIndex x)) s) : 14 ≤ s := by
  obtain ⟨C,fan,size,eval⟩ := ok
  have sampleTarget : ∀ r : Fin 64, target.testBit (tableIndex (fun i : Fin 6 => r.val.testBit i.val)) = target.testBit r.val := by decide
  have rep (i : Fin 64) : C.eval (sample i) = target.testBit i.val :=
    (eval _).trans (sampleTarget i)
  obtain ⟨b,u,total,run⟩ := initial fan rep
  obtain ⟨binMin,notMin⟩ := rootLimits run
  by_contra! low
  by_cases bin : b ≤ 10
  · apply nine
    exact ⟨b,u,bin,by change u ≤ 3; omega,run⟩
  · apply ten
    exact ⟨b,u,by change b ≤ 11; omega,by change u ≤ 2; omega,run⟩
end MorningSuffix
end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
def book : Codebook := ⟨[], #[0xb,0x13,0x7,0x23,0xf,0x1b,0x2e38602,0x43,0x83,0xa3,0x93,0x8b,0x4b,0x53,0x15d7482,0x33,0x3658602,0x17,0x47,0x2e3860a,0x103,0x113,0x10b,0x2f,0x123,0x2e38612,0x1141412,0x5b,0x4f,0x87,0x27,0x2b,0x3638602,0x19c6982,0x8f,0x143,0xd1060a,0x9b,0x704922,0x1441106,0x611442,0x19e6982,0x268aa2a,0x107,0xd31442,0x1f,0x10f,0x11b,0x3659422,0xb3,0x15d74c2,0x1420906,0x11c6982,0x203,0xd3,0x1a3,0x3659442,0x193,0x63,0x183,0x213,0x57,0x223,0xcb,0x20b,0x29a2a2a,0x905142,0x18b,0x97,0x6f,0x363860a,0x243,0x2a28902,0x2a28906,0x19c69a2,0x70c902,0xdb,0x3659402,0xd1470e,0xc3,0x70d102,0x29a2a8a,0x278aa2a,0x1104922,0xcf,0x268aa22,0xab,0x3b,0x1c20906,0x133,0x34c2a2a,0xc7,0x303,0x27aea2a,0x29c5142,0x18f,0x207,0xd1460a,0x15c6982,0x2a20906,0x141060a,0x3e38602,0x19e6986,0x365860a,0x3e79c22,0x153,0x187,0x37,0x1941412,0x3638612,0x659442,0x268aaa2,0x714d32,0x117,0x6b,0x2a28602,0x2aa2986,0x2a8a692,0x1dd74c2,0x20f,0x1c30d16,0x143860a,0x639422,0xd30602,0x268b24a,0x3639422,0x19b,0x145860a,0x283,0x192c902,0x29aea2a,0x29a2a0a,0x19c6986,0x278ea2a,0x292c902,0x5f,0x12b,0x21b,0x922a8a,0x3ae2a82,0x30b,0xd11442,0xd31402,0x1430d16,0x161,0x19e69a2,0x11c69a2,0x2704922,0x1dc6982,0xd31c62,0xa7,0x3e59422,0xaf,0x2aae986,0x127,0x73,0x29aea0a,0x19c6902,0x9f,0x313,0x67,0x61268a,0x278aa22,0x15d7492,0x32c5102,0x1960902,0x70c922,0x343,0xb1,0x1dd7482,0x2e28602,0xd7,0x711442,0x27bee3a,0x3458602,0x307,0x36d7482,0x278ea82,0x15d7402,0x1b3,0x2a2c906,0x14f,0x29aea8a,0x2796682,0x323,0x268b2c2,0x14b,0x2a28612,0x738602,0x2a28922,0x322aa82,0x197,0x11f,0x3658612,0x1141432,0x1961102,0xd3860a,0x260aa2a,0x147,0x714902,0x2a3,0x14411c6,0x714602,0x348aa2a,0x7b,0x705142,0x260aaa2,0x34c328a,0x34c324a,0x192aa82,0x2db2682,0x3e3860a,0xd3060a,0x3659432,0x2a08612,0x2daea2a,0x2796602,0x1961c32,0x2a8a612,0x155860a,0x1c3860a,0x278e982,0x31,0x1d3,0x1cb,0x3249106,0x403,0x11c6986,0x292aa8a,0x15c69a2,0x278ea02,0x19c4902,0x32c4902,0x383,0x293,0x714922,0x27df65a,0x2d9268a,0x278f282,0x2d1060a,0x112c902,0x217,0x3e58602,0x2a2860a,0x12f,0x2905142,0x11c6902,0x32c6982,0x153860a,0x3228906,0x708902,0x716602,0x3228902,0x233,0x1c30906,0x60aaa2,0x3e79c32,0x155c70e,0x70c906,0x1515402,0x3679c22,0x2e38606,0x1108612,0x3e38612,0x2e38706,0x608902,0x15b,0x1ab,0x253,0x114328a,0x70d142,0x92aa8a,0x1430906,0x1440906,0x1941432,0x15c7482,0x39,0x3ae2a02,0xd38602,0x1538602,0x270c902,0x908612,0x298aa2a,0x16b,0x157,0x3f,0x1c41106,0x26934c2,0x70d106,0x192aa8a,0x60aa2a,0x2db2e3a,0x2e39422,0x1c1060a,0xef,0x19e4902,0x194d102,0x1141402,0x322aa8a,0x3639402,0x2e39442,0x1c7,0x151460a,0x192c906,0x2d31442,0x247,0x1961402,0x1d,0x15c4902,0x1dc69a2,0x19c5102,0x608922,0x3639442,0x3e39422,0x29c5102,0x2dd74c2,0x29a0902,0x3e28612,0x3e2860a,0x3649402,0x3648602,0x322aa02,0x1a7,0x13b,0xb7,0xbb,0x167,0x2c3,0x1de6986,0x639c62,0x1c3,0x2aa2906,0x27869a2,0x2db34c2,0x60aa22,0x3cb2e3a,0x1420902,0x112aa8a,0x1c411c6,0x153c70e,0x153c60a,0xd30902,0x15c6902,0x1558602,0x2e2aa82,0x19e2982,0x2638602,0x2639422,0x322c906,0x61,0x3ae2982,0x32c2a82,0x15d5402,0x278b24a,0x3e59402,0x3248602,0x3e28602,0x704902,0x270aa2a,0x32c1102,0x32c6902,0x2e28902,0x137,0x22b,0xf3,0x24b,0x3e79c62,0x163,0x3e79c6192c906,0x278aaa2,0x114b28a,0x15d6d92,0x2714d32,0x600922,0xe3,0x2aa29c6,0x3e59442,0x2e30d16,0x2d1470e,0x1d3c70e,0x2ebe78e,0x3631442,0x32a2986,0x34a2a2a,0x3cc2a2a,0x2611442,0x2e38616,0x2922a8a,0x1430602,0x70d1c6,0x2dc5142,0x15c5102,0x70c602,0x604922,0x2d9060a,0x194d106,0x2c1,0x1597482,0x612682,0x3aae982,0x324aa02,0x27d7482,0x1140902,0x3e79402,0xd14602,0x2d90602,0x709142,0x3249422,0x2658602,0x3659c22,0x1949102,0x709102,0x1928902,0x205,0x3ac2a82,0x272aaa2,0x3ae2a8a,0x2db1402,0x344b28a,0x3c2aa8a,0x3249402,0x616682,0x3e29422,0x2e39402,0x270d102,0x1dc6682,0x3228602,0x7aea2a,0x1db,0x19c6906,0x705102,0x36de786,0x15c6986,0x1920906,0x3e79422,0x3e79442,0x639432,0x639442,0x15d6db2,0x1961c12,0x1961c3a,0x2a8b24a,0x2d31c62,0x1514d32,0x1430d12,0x2a20902,0x71460a,0x270c922,0x2904922,0x2dbee3a,0x34b2e3a,0xd3c60a,0x34c2a0a,0x1dd6d82,0x2e28906,0x2aae906,0x2a22906,0x1cf,0xdf,0x1961412,0x2a38602,0x71,0x2e39c22,0x91060a,0x2db2602,0x1c38602,0xe1,0x3a2aa82,0x922982,0x758602,0x2dd7482,0xd2c902,0x278f202,0x279268a,0xd32602,0x1962a02,0x11c4902,0x194b282,0x114b282,0x112aa82,0x322aaa2,0x9069a2,0x1c31402,0x2e3a68a,0x3679402,0x2e58602,0x342aa8a,0x34c2a8a,0x3438602,0x3628602,0x2e2860a,0x2e28612,0x1c334c2,0x270ea2a,0x715402,0x268aa02,0x2692a2a,0x1d2c902,0x3ae0902,0x70ea02,0xa1,0xd16682,0x1d3860a,0x322860a,0x2714902,0x710902,0x152c902,0xeb,0x1e3,0x173,0x393,0x28b,0x227,0x2a8b242,0x77,0x3e79c61920906,0x3e79c31441106,0x60b2c2,0x278f2c2,0x62aaa2,0x2eae986,0x7051c6,0x710d32,0x610d32,0x27829a2,0x2985142,0x349268a,0x292c922,0x2aa2982,0x3a20906,0x1c22986,0x32ae986,0x1c31442,0x112c922,0x1904922,0x15d6da2,0x15d74a2,0x3249142,0x2db0d12,0x32c5142,0x268b242,0x1c31412,0x34a0906,0x29c5106,0xd31412,0x715442,0x631442,0x2631442,0x1c30d06,0x1430d06,0x1d41412,0x2e8a692,0x1d7,0x16f,0x2e2c906,0x1c61106,0x70ea82,0x3acf282,0x62aa82,0x60aa82,0x3a4b282,0x1413482,0x2db2a82,0x278e682,0x2db2982,0x2db3482,0x19d7482,0x1dd6d92,0x365a68a,0x2984902,0x2985102,0xb9,0x272c902,0x274d102,0x265860a,0x2658612,0x2659442,0x114c60a,0x92ea0a,0x2d1460a,0x292ea0a,0x324d106,0x2e31442,0x1dd6982,0x192aa02,0x14d7482,0x1940902,0x92aa82,0x15c74c2,0x3a6aaa2,0x3e79c02,0x11c728a,0x15d668a,0x3a2aa8a,0x324aa8a,0x3e5a68a,0x2e3868a,0x1962a8a,0x278d102,0x2e3870e,0x3a6aa2a,0x2691402,0x324aa2a,0x2e3860e,0x716682,0x2d96602,0x796602,0x796682,0x15d6682,0x739422,0x3229142,0x3228922,0x941412,0x3a69c22,0x3649422,0x3a28906,0x3e29442,0x142860a,0x629422,0x2ac6982,0x2794602,0x3ac2aa2,0x363860e,0x3249102,0x260b24a,0x70ea2a,0x27cf24a,0x278ea8a,0x1142a8a,0x3cb2a2a,0x1428602,0x2d31402,0x270ea02,0x2922a82,0x60b282,0x3a2aa02,0x36d5402,0x112860a,0x3228612,0x70f282,0x278aa02,0x2704902,0x2716902,0x34c4902,0x26aea2a,0x270d12a,0x70d12a,0x1d38602,0x1539402,0x3c8aa2a,0x2792a2a,0x32c0902,0x2982a2a,0x3ac6902]⟩
def extraWords : Array Nat := #[0xffffff00ffffff00,0xffffffff,0xffffccccffffcccc,0xaaaaaaaa00000000,0xaaaaaa00aaaaaa00,0xeeeeee00eeeeee00,0xaaaaaaaaffffffff,0xffff000000000000,0xeeeeeeeeeeeeeeee,0xcccccc00cccccc00,0xffffff0000000000,0xffffcccccccccccc,0xcccccccc00000000,0x111111ff111111ff,0x33333333ffffffff,0x3333333333333333,0x5555555555555555,0xffffcc00ffffcc00,0x333333ff333333ff,0xffffffffcccccccc,0xffff0000ffff,0xffffcccc00000000,0xf0f0f0f0f0f0f0f,0xeeeeeecceeeeeecc,0xaaaa0000aaaa0000,0xaaaaaa0000000000,0xcccccccc,0xffccffccffccffcc,0x101010f0101010f0,0xaa00aa00aa00aa00,0xff000000ff,0xeeeecccceeeecccc,0xcc00cc00cc00cc00,0xff00ff00ff00ff,0xffffffffff,0x88888888cccccccc,0xaaaaaaaaeeeeeeee,0x8888888888888888,0xf0f0c0c0f0f0c0c0,0xfcfcfcf0fcfcfcf0,0xffffff00ff00ff00,0xeeeecccccccccccc,0x3333ffffffff,0xeeeeee0000000000,0xff000000ff00,0x3333000033330000,0x5555555500000000,0xffffaaaaffffaaaa,0xaaaa8888aaaa8888,0xeeeeeeeecccccccc,0xaaaa888800000000,0x303030f0303030f0,0xaaaaaa00ffffffff,0xaaaaaa00ffffff00,0xcccc0000cccc0000,0xf000f000f000f000,0xff00ff0000000000,0xffffffffaaaaaaaa,0x55555555,0xeeeeeeee00000000,0xaaaa8888ffffcccc,0x333300003333,0xee00ee00ee00ee00,0xffffaa00ffffaa00,0xffffffcccccccccc,0xfefefef0fefefef0,0xffffffff111111ff,0xccccccccffffffff,0x1111111111111111,0x3333333300000000,0xfafafafafafafafa,0xff000000ff000000,0xaaaaaaaa88888888,0xffffccccffff0000,0xffffff00cccccc00,0xffffff00,0xaaaaaaffaaaaaaff,0xffaaffaaffaaffaa,0xaaaa000000000000,0xeecceecceecceecc,0xeeee0000eeee0000,0xeeeeeeeeaaaaaaaa,0xffff0000cccc0000,0x1111111155555555,0xeeeeeeaaeeeeeeaa,0xcccccccccc,0xaaaaaaffffffffff,0xaaaa8888cccccccc,0xffffaaaaaaaaaaaa,0xffffcccc,0xf0f3f3f0f0f3f3f,0xfafafaf0fafafaf0,0xffffee00ffffee00,0xeeeecccc00000000,0xffffeeeeaaaaaaaa,0x111155555555,0xaaaaaaaacccccccc,0xaaaabbbbffffffff,0xffffcc00cccccc00,0xff00ff00ffffffff,0xffff0000ffffffff,0xccccffffccccffff,0xffccccccffcccccc,0xffccffcccccccccc,0xffff8888ffff8888,0x1111115511111155,0x11113333ffffffff,0x111111ffffffffff,0xbbbbbbbbbbbbbbbb,0x4444444444444444,0x55555555ffffffff,0xffff00ffffff00ff,0xffffaaaaffff0000,0xfafafafa00000000,0xaaaa888888888888,0xbbbbbbbbffffffff,0xffeeff00ffeeff00,0x33333300ffffff00,0xaaaa8888ffffffff,0xeeeeeecccccccccc,0xbbbbbbffbbbbbbff,0xaaaaaa00eeeeee00,0xaaaa0000aaaa,0xffff5555ffff5555,0xffffffff000000ff,0x1111333311113333,0x5555550055555500,0xffff555555555555,0xfff0fff0fff0fff0,0xffffffffff00ff00,0xc8c8c8c8c8c8c8c8,0xcc88cc88cc88cc88,0xcccc8888cccc8888,0xcccccccc88888888,0xf0f0f000f0f0f000,0xfaf0faf0faf0faf0,0xfcf0fcf0fcf0fcf0,0xaa00aa00aaaaaaaa,0x33330000ffff0000,0x3333333377777777,0x88888888ffffffff,0xaa00aa00ffffffff,0xcccccc0000000000,0xccccccc0ccccccc0,0xfafac8c8fafac8c8,0xffffeeeeeeeeeeee,0x333333ffffffffff,0xaa00aa00eecceecc,0xeeeecc00eeeecc00,0x33ff333333ff,0x111133ff111133ff,0x333300cc333300cc,0xaaaaaa00eeeeeecc,0xfafac8c0fafac8c0,0x505373f0505373f,0xffff00000000,0xffffffffffff,0xff00ff00000000,0x5555ffff5555ffff,0x555555ff555555ff,0xefefef0fefefef0f,0xf0f0f0f000000000,0xfffffffff0f0f0f0,0xffffffffffff0000,0xf0f0f0f0,0xf0f0f0fffffffff,0xaa00aa0000000000,0xaa88aa88aa88aa88,0xffaaff00ffaaff00,0xfafaf0f0fafaf0f0,0xffccffccff00ff00,0xccccccccc0c0c0c0,0xcccccccccc00cc00,0xcccccccccccc0000,0xeeaaeeaaeeaaeeaa,0xffaaffaa00000000,0xffaaffaaaaaaaaaa,0xffccffcc00000000,0xffffaaaa00000000,0xfffff000fffff000,0xffffff00ffff0000,0x330033ffffffff,0x5050505ffffffff,0x333333333333ffff,0x3333333333ff33ff,0x333333333f3f3f3f,0x3737373737373737,0xaaaa0000ffff0000,0xaaaa0000ffffffff,0xeecceecccccccccc,0xaaaaaaaafafafafa,0xffffcc0000000000,0xff333333ff,0x505373705053737,0x222222aa222222aa,0x3333333f3333333f,0xffff8888ffffcccc,0xaaaaaaaaffffeeee,0xaaaaaaaaffffffaa,0xeeeeee00cccccc00,0xaaaaaaeeeeeeeeee,0xaaaaaacccccccccc,0x333333333333,0xaaaaaaaaaaaa,0xccccff00ccccff00,0x333300ff333300ff,0xfafafafaaaaaaaaa,0xffffffaaffffffaa,0xffffffccffffffcc,0xfffffff0fffffff0,0xffffffffffffff00,0xcc00cc00cccccccc,0x505050555555555,0x33003300ff00ff00,0xaa00aa00ff00ff00,0xcccccc00cc00cc00,0xcccccc88cccccc88,0xcccccccccccccc00,0xeeeeccccaaaa0000,0xffccff00cccc0000,0xffffccccaaaa8888,0xffffffaa00000000,0xfffffff000000000,0x333355557777,0x3300ff3333ffff,0x111133335555ffff,0x3333000000000000,0x33333333333333ff,0x3333337733333377,0x333333ff33ff33ff,0xaa88aa88ffccffcc,0xaa88aa88ffffffff,0xeecceeccffccffcc,0xeeeeccccffffcccc,0xe0e0e000e0e0e000,0x111111ff333333ff,0x1f1f1fff1f1f1fff,0xffff8888cccccccc,0xffffffff101010f0,0xbababafabababafa,0xaaaaaa00cccccccc,0xaaaaaa00cccccc00,0xaaaaaa88cccccccc]
def fu10d0 := pageBank extraWords 13 1 8 #[0xff]
def fu10d1 := pageBank extraWords 12 19 14 #[0x23fc9ff37fc4ff67fd1fa47f90f643f97ee8b7a2fe56f95fe0bf827e,0x1df07fc3ff]
def fu10d2 := pageBank extraWords 11 121 24 #[0x2017e0302fe03027e65027e08027e64027e09027e44027e0d027e07027e04027e19027e1102fd1002fd2202fd1502fd,0x1504be1504fe1915be009cfe9c15be002dde2d159e007bfe7b15be003efe001fde1f01de001ffe0201de02015e0002fd,0x220dfe2204de2204fe2219de009efe9e22de009dfe15019e1501be1503be1508be1509be1509fe6615be150dbe150dfe,0x2e10f60045fe1701ce1701ee1703ee1708ee1709ee170dee1704ee1917ee2201de2203de2208de2209de2209fe220dde,0x1001f61003f61008f61009f61001de1001fe1008fe100df66d10f61004f61004fe1910f61910fe0046fe4610f6002efe,0x7c11fa1108fa1109fa110dfa1101de1101fe1103fe1108fe1104fa1911fa002ffe2f11fa006efe6e11fa000ffe1001d6,0x20ff0066fe0044fe0d01df0d087f0a01df006dfe0007fe0401df0403ff0501db009ffe006ffe1101da1101fa1103fa,0x3019f0b015f0070de000cff007cfe0065fe0064fe0901df0901ff]
def fu10d3 := pageBank extraWords 10 172 31 #[0xa0402b4009009f804f813e910201dd220605fa442009f480100ee9008027d200804fa011809f5102013e9504027d005a05ba01ec0bf401f017e804c015e,0x403ba000c0bf4006013f007c02fd001004fa2408057848100bf0020027e880402bc3408057850100af0702015e0e0604fc10080578201813f0004027d,0x9a3fb4007c0e7803e8faf001f0b5e003e13bc7c24077800f84ff001f0dde003e15bc01347f7800f826f001f05da3e2003ba007c43f418100cf0302011e,0x2a08033c54100ef8a8280cd00150ffd005a13bc00b43778016826f2d15099e5a2a1b3cb4541278000667f0000cbfe007c033c00f813f801f0bf68023015e,0x441203bc00888379106842f002207fd440807bc00883ff404e86bf150b011e002a197c54240678a8480df002015be2a1a033c543420f8a8500cf001507fd,0x8a03bc011407f8b8180c7170b014e002e19dc5c240738b8480f7002017ee2e1a039c5c3421b8b8500e7170401ce2e0807dc5c1407280228bf680220cde,0x201602bc40340758806843b100a01d6da2003ac00401ff480200eb100403f6200803bc4014074880280ed004601de8c2003ac00b8067970800cb00007efe,0x5e2210f401fc076803f80ef7f1101da00dc03bdb844076800980ef000f01de00001ffa003c21f880180cb100b0156002019ec4024075880480fb002010f6,0x221203f4008047e888680ed110d087a221403b4440c067888580af00110cfe221403bc4410076888201fd002f01de005e07fc00bc21f978880ed2f1103fa,0xe03bc00001ff400381ff0008077e0806033e01c0137800502ed800024fe014003b401bc077803781ff1103019a221602b4004433e804008fd110901da,0x9a03b401f40578000407f007009de00000dbe0018077c000037f8066019e008803bc01c0377803680ef004d01de]
def fu10d4 := pageBank extraWords 9 87 38 #[0x20009f400602015e000018097800006027e1c0c08047840302011e001008057400403027d002814096910302019d00443009f500402015d01180805740007e027d00b410097403e04027d,0x9057f40002d07dd0000b43f740003e07fd00f810067803e1704ed008c4405740001f06de007c100e7801f100b5d007c402b5402e1f019d01147c0774000451ffd000c0806740000c027d,0x380778000000efe0000381b780001706ce005c1807380001706ee5c100c06380170a05ca0001f85fb40451701cd01145c07b40002206de0000541a7801506019e0000541af80150a059a,0x3c21f404d1001d90000401b580100601d60000401bd807d10015d01344007740100701dd0040201df5004030196004028174802e0b011e00b814066ae100b0116b840140648000000ede,0x1981406680000024fd0002802b6806f03019e0000441b680110601da0000441be910403019a00bc0c06780002f0c7ebc440c066802f110c7a00004c07740001305da004c4407740000f01dd,0x660b011e000334067800703019e00001c07740000703fd0000301df800008077d]
def fu10d5 := pageBank extraWords 8 22 35 #[0x1dfa000381b74088700ec800110ef90221c0db2000741b38000e87670170e01cd0002e1dda05c381b340a8700cec0302011d01c0402ba0003809740007013e80e06025d,0x50836700703019d000180efa003380674269700cc8000e01dd]
def fu10d6 := pageBank extraWords 7 3 29 #[0x2843b3403a0d9bd0e024d]
def fu11d0 := pageBank extraWords 13 1 8 #[0xfe]
def fu11d1 := pageBank extraWords 12 27 16 #[0x1cfe4efe39fe48fe47fea2fe38fe09fe0dfe37fe21fe04fe19fe1efe26fe02fd,0x1dea4fe82fea3fe14fe3afe01fe03fe30fe08fe81fe]
def fu11d2 := pageBank extraWords 11 201 24 #[0x4702fd3802fd0902fd4402fd0d02fd3702fd2102fd0702fd0402fd04027d1902fd1e02fd2602fd00a5fd001bfd003bfd,0xf0dfd00a6fd0201dd14027d0201fd0302fd3002fd6502fd0802fd08027d8102fd1c02fd4e02fd6402fd3902fd4802fd,0x1e14fe3a1efe1e08fe1e09fe1e0dfe1e04fe1e19faa704fe2601de8226fe2614fe2601fe2603fe2608fe260dfe000ffd,0x501fe0031fe3103feaa19ee1901dea919de1901fe1903fe1909fe2019fe190dfe1904fe004ffe4f04fe00a8fe1e01de,0x401fe0403fe7104fe0804fe1c04fe3904fe4804fe3804fe0d047e3704fe2104fe0501da0005fa0501fa0501de0005fe,0xa01fe0085fe3701de3701fe3937fe0084fe2101de2114fe3a21fe2109fe210dfe0083fe0007fd0049fe0904fa0401de,0xadfe00acfe0086fe0d01de0d01fe0d03fe4a0dfe0d08fe0d087e1c0dfeab0dfe390dfe480dfe380dfe0a01de000afe,0x908fe1c09fe3909fe4809fe3809fe0032fe0052fe3c097e0020fe0051fe5109fe0050fe00affe3f09de3f09fe00aefe,0xb1fe00b0fe3901de39087e4701de4703fe4708fe00cffe0072fea201de8701de2703ee3801de0901de0901fe0903fe,0xb3fe0040fe0069fe0053fe3a087e0801fe0803fe0c08fe3008fe5908fe1c14fe1c08fe0068fe00b2fe0067fe4e08fe,0xb5fe0029fe000bfe0b017e000b7e00b4fe1403fe3a03fe004afe000cfe0016fe1603fe16037e00167e0012fe0071fe,0xd201ded101ded001de0029de0b01de0b015e0301de3001de0801de2908de8101de1c01de4e01de0301be0012be1401fe,0x89ee0088ee03019ed301dea401de8201dea301de1401de3a01de]
def fu11d3 := pageBank extraWords 10 436 32 #[0x5a03fd00a501dd001b01dd001b01fd001b03fd001b087d001c1bfd00211bfd001b047d001e1bfd00261bfd003b01dd003b03fd003b087d003b21fd003b1efd,0x4f027d4f04027d00a802fd008a02fd1e0201dd1e14027d1e08027d1e04027d1e1902f9a704027d002402fd260201dd2614027d260302fd2608027d004c01dd,0x4027d0804027d1c04027d6404027d3904027d4804027d3804027d3704027d2104027d050201d9000502f9050201dd000502fd003102fd310302fd1904027d,0xd402fd210201dd2114027d008302fd070201dd070302fd0807027d0049027d09040279040201dd0402015d0402017d040302fd0403027d7104027d6504027d,0x90201dd090201fd090302fd0908027d1c0902fd0032027d002002fd005002fd440201dd4408027d0d0201dd0d08027d0a0201dd000a02fd008502fd008402fd,0x802017d0803027d0c08027d3008027d5908027d0008027d1c14027d1c08027d006802fd006702fd4e08027d00b0027d470302fd4708027d0072027d270302ed,0x30201bd001202bd1402017d00b502fd000b027d1403027d000c02fd000c027d1603027d0016027d001202fd007102fd00b3027d004002fd006902fd0053027d,0x2b03fd2b16037d002b167d002301dd230b015d000023fd00230b7d008902ed008802ed0302019d1402015d0b02015d030201dd300201dd0802015d2908025d,0x1e0ffd00260ffd00008cfd0000bafd0000b9fd0000b8fd00460f7d008b0ffd00d60ffd000054fd005b03ed00a601dd0000b7fd0000d5fd0000b6fd00002bfd,0xf01dd000f01fd000f03fd004a0ffd000f08fd000f087d001c0ffd00ab0ffd00390ffd00480ffd00380ffd0f0d01dd0f0d087d00210ffd000f047d00190ffd,0x4f0d7e00008efd00d707fd1e1401de1e0d01de001e07fd00008dfd000024fd002407fd2603019e260b015e0000bbfd001301dd000013fd001301fd130a01dd,0x3103019e003127ee000073fe00730cfe000033fe003303fe3316037e0033167e0000bdfd00bc07fd1903019e190b015e00190b7e190a01de00190afe001907fd,0x3705fa0503019e140501de0b05015e0d0501de000a05de0a0501de000a05fe050401da000504fa001a01de1a0b015e00001afe001a0b7e1a0501da001a05fa,0x501da0b05015a080501da000805fa090501da000905fa090501fa180501da001805fa180501fa0d0501da000d05fa000a05da0a0501da000a05fa370501da,0x270403ee002004fe002a04fe005004fe00be04fe0d04015e0d04017e0d04037e1c0d047e0a0401de000a04fe210401de0007047d5c0501ca0503019a140501da,0x90403fa1c0904fa002a04f60403019e0b04015e040301de040301be001204be000b047e000c04fe1604037e0016047e001204fe006804fe00b2047e006704fe,0x6507fd000807fd0008077d001c07fd006407fd003907fd004807fd003807fd003707fd002107fd0000bffd000025fd004901de004903fe090401da090401fa,0x8f01de8f0b015e008f0b7e008501de370b015e008401de005321fe210901de005121fe008301de000074fd000701dd0014077d000007fd000701fd000703fd,0x4a0d083e0d08017e009001d6009001de00d901de0a030196280a01ce0a03019e120a019e000a01de0b0a015e0a0801de000a08fe0a0901de550a01de00d829de,0x8601de0086087e000d0cf60d0c08760d03019e4a0d019e0d0b015e0d08015e290d085e00120dbe000d0b7e000d0c7e00160d7e00120dfe00400dfe00690dfe,0x2afe0000dbfe00005efe00005e7e005e207e005103be00503afe00af01de3f0901de5d3f09de00513fde00513ffe00da01de00ae01de00ad01de00ac01de,0x18fe001801fe005501de005501fe000006de000601de000006fe000601fe000906de090601de000906fe00aa20ee002001de00a920de000020fe002001fe,0x5d09fe000c09fe0016097e001209fe007509fe870901de380901de003201de003201fe005201de005203fe0052087e00521cfe3c09015e3c09017e001801de,0x4008be0000dcfe004e0cfe00b1087e4703019e007203fe000091fe2703018e0903019e0b09015e005d09de007509de001209be0b09017e000b097e00b409fe,0x5f03fe003a0c7e00000cfe000c01fe00920cfe0000ddfe005f167e5f16037e00160c7e001412fe003a12fe0000c07e00300cfe00590cfe004014fe005303be,0xde015e004b01de140b015e410b015e000b015e00290b5e000c01de00290cde0803019e3008019e0b08015e001412be003a12be00c0123e00004bfe00410b7e,0x2af6002801ce008901ce005c01ce008801ce1403019e3a03019e0b03019e0b03011e004a019e1603019e1603011e0012019e0069019e00df015e004101de,0x907f9000025f9000c09f6003203f6]
def fu11d4 := pageBank extraWords 9 459 39 #[0x362cfa00006c4bf4000200dfe801b04015d00360802fa006c100df400e0d823e801b0501d900360a03ba00786c077400f0d843e803b03019d000076257a0000ec31f40001d897e8000503bfd,0xe604fa00cc0c09f400019813e808a0402793c280402ba01300c06740002605ae804c04015d00b406033a00016859f402d0201be801b03019d00361602ba00006c4af40000d85be80001b0c7d,0x120a0403b2601408076400c02817c800a0502d90a0604033a501408057400502816e8504020159000a0804f200680805740000d013e9a0502015900340a04f2c40c08067401893817680730c027d,0x180804fa00481009f403402013e806704027d4e080604da00801009f401502013e805004027d017c0804fa281008057400502013ea10402015d0a0604033250140805644028100ac8008050279,0xe0604033a00301c09f40248100ae804903027d12080402b224100805e448201813c9c0904027900540804ea100c08067420181008e800402015d08060402ba100c0804f400902011e800403027d,0x120604033a00302409f40190100ae803202017d00300403ba0000600bf400003016e80060201dd00000c05fa0000a809f40002f013e800d0c0275140604032a282008057400504013e805321027d,0x100604023ac02008047400a09011e80004b027d00180402fa02483009f400006013e801412027d00601804fa01643009f40200a013e804008023d009c1804fa01c80c09f400048817ea70302018d,0xac03ba01582c0574000002b7e8000560b7d00181204ea00c80c09d400015013a80440c0275280604023a2c0c080474b0181008e801202019d00820402ba012c0805740060100ae80290c025d,0x1c1fa0001800ff40300b01be800060167d004606033a8c2c0c04740118a00ae804123015d00461002ba0001048df40118200ae800023047d00463402ba00008c69f40006080ee800000c1fd,0xa810fa00015073f402d8180c6805b0403ed0000b663da0000030bf40005b81fe800000e1fd00016c08fa00ac0c067558b01808e80002b0c7d00560806fa0000ac11f40199581be8000332b7d,0xd6bcfa0000038bf40000700ee8000000efd00001c03fa00382407740000704fe80000e06dd001c0c03ba0000381bf400704836e80006a01dd0000d403fa01a82807740002a00ee80005403fd,0x17003ba00039007740230780ae80007601dd000000edfa022c3c067404587841e802e13019d0001c61efa0000d0073401a0500e680341301cd01862603ba000001aff40000035be80006b207d,0xd21ffa01283c20f40078400be800f04015d001e0802fa003c100df400e07823e800f0501d900001e0bf2003c1407740002787be801e0f01dd00011803ba00023021f40005d00ee8000b901dd,0x322603ba0000644ff40007280ee8000c401dd01892003aa003c0c06740250780ce800f0b015d001e1002ba00a43c21740000907de80000f0b7d00001e18fa0000583df40000907fe8000400ffd,0x2624033a00004c07740098580ae80130801dd00002611fa004c24077402a8980ee930a03019500260803ba00004c13f40098280ec80001305f90026140bb2004c1407740000982fe80130a05dd,0x4803ba00009051f400000127e80002403fd00018a49fa00009021f40120380ee802408077d00004808fa0002ec07740004980ee80930b015d00012616fa000398a7740140980e6801303019d,0x7a07fa00c49c06380198180cf331603011e00017a08fa02f0201cf40002783be800000e8fd000001cffa00023851f400047023e80000094fd0001140ff200023451f40004681fe80002524f9,0x16140abc14100c06686828200ad000a0504da006a0a03b20000d417e400d0c00ed00001a18fa003406033c682c0c0478d028180cd1a0d05015a0034140bb4000001dff40003b81fe8000003dfd,0x30140ba4602814074800c0502f900280a05ca00b8140b940028140e680090502cd00000a05da0016140ab400282017680050302ed00070501d900000e0bf20028140e580140502e700120a059e,0x6a03ba000000d7f40001b00ee80000036fdb80a06031400012c17680060280ed0b0905015a00640a03b4602c14056803c0280ed00000605da000c0a03b400001817e86840280ad000a050392,0x4a39fa00000185f40248180cf090403019a00300803b400006013e800003026d00060401da00000c09f42c100c0478b0201808f001204019e4e0806031c34100c04780038200ae800704037d,0xce0ffa009c1c0fb40007503fe80002007fd0001d20ffa0001401ff40050380ee80000a07fd00420e03ba00031c07740006301fe8000bf01dd00004a03ba00009407f40001281fe800025087d,0x280e06fa00001c0ff40000603fe80000c077d002c0e06fa0000581df40000903fe8000c507fd0000a60efa00201c05f40040381be800c08077d0000100efa0070501df400e0403be80006807fd,0xc42c06fa00018859f40002b80ee80570b015d0000ae16fa001c0c067400a0380ae80000701dd00160e02ba001c0c07740040380ae802908075d000e06037a0000481ef400a0380be80000b077d,0x12bfc0000fc1b7802ea89fcf0000eb06de0000541aeca0280c06180060500eb00180a01d600401403ac0000281b7800010836f00007901dd0000e803ba0001d00ff40003a043e80006203fd,0xea0dbc0000001bf800005833f00008706de0000700dbc00f01805780001e032f00003c067e00019003bc00b018057800016032f00002c067e00401602bc0000802df80004a80ef00009512be,0xa406033c00014831f800c0580af00780b015e00aa06033c015448067800021036700420601ce0000840ddc0000180e780030180cf00000006de00000c03bc002c18057800005832f00005d06de,0xbc54ec00a00c06380140900c7005c03018e00be06033d7c580c04780180600cf000c0b015e0000c603bc00018c4af80002f863f00000063fe000122033c2c240c04780090480cf00320b015e,0x164201de40048380ec80090701f900120e07f20024201de400e0483fc80002501d900004a03f20000940fe400012843c8000251cf9]
def fu11d5 := pageBank extraWords 8 255 46 #[0x14100c08046400a050402590068600805640001a18027900680c080475a05030201190068281409640312702018d00cc0c0804740004c0b031d0130100c04740005a16011d0168100c047401b0403011d006c1410056401b1a050159,0x24100c080464018040201590000601009e4006040201590000181009640000604027900100c0804740120402011d9c100c0804340004b0502590030140805640320502015901e014080564000060502d90028140c0a4400a08050259,0x8c3005740003223015d0001e08c05740230403011d008c680c04740005604015d00015868057400000561a7d00c0300804740006302015d00018c4808f40000063027d0000180c0a74000c802015d0030280805540490302011d,0x741b740001d0906cd000074380734000001d0eed000074381b3405b0403018d00016cc4063400000c2019d000002580774000009612bd000000025bf402b0403011d00ccac0c04740006003019d0180580c047400000600c7d,0x843b740000e0401d90000003813e40000e0604d9000038140764000000e05f90000381817640000e0a05d90001a80c06740006a12019d0001500c067400000540c7d000074240734000001d06cd000074180734000001d06ed,0x3bf4000000e0b7d0000f0380574000003c0e7d000108381b340000e06039d00010c381974000000e06dd0000382c19740003c0e065d0000b0380574000002c0e5d000000b039f40002c0e065d000000fc3b74000000e0add,0x1aca9d40006c06015d000001b01974000006c067d000003b00774000790e06d900010838073400000420eed0000380c0674000430e015d0000003807740000e0b015d000000382d74000005d0edd000001d43b7400000430e7d,0x683c14056400000760b5d0001d81005740000098019d000260280654000340901cd000154d00734000340401cd0000d0281724000340a05cd0000d0b80634000c33401cd000003b41b74000009701dd0000025c4af4000000097fd,0xa04c0c0614000201301d50000004c1b74000281305c900004c481664000130b055900004c1817640130a05039100604c281744000281305cd00004c481674000130b055d000000a83dd400f0403011d003c2014056400f05040159,0x1dc0c067400000770c7d000000f427e40003d03019d000000f40774000003d167d000000f421f4000003d27ed0000016031f40000000587d0000016021f4000009401dd0000025021f40002408015d0000014c91f40002404015d,0x2c1815680002c06055a00a028140e0805c0a050382000030281748028180a05c20060482816480180b0a0552002818140e48007050301990000281c17640350503019900d450140564000350a05d900026414076401a0a050392,0xd827e40003603019d0000d850057400000360b5d0000d82005740000036087d000000d82b74000009901d9000002640774000007a01d90001e8940764000007a01dd000268140628000420605ca0000a01817280001206059a,0xa81df400a0807015d00031c0c0674000c603019d0000940c067400000250c7d0000018405740000061017d000001840df400000611c7d001c100c0474000351801d9000000d463e40003503019d0000d4500574000360901d9,0xa81dd40140703011d00001c0c067400b0703011d00581c0c04740001207019d0001041c05740004b07015d0000301c0574000290c075d00201c0c0474000004b077d0000301c05f4000000c077d000003b81df40270703018d,0x9431e4000009a018e000108180e380000b06031e000000481a780000043065d00010c1805740000043067d0000b0180c780006203019d0188580c047400000620c7d00015c0c06740570b03011d00015d0405740000057417d,0x7906d9000003240764000c90b0159000030241dc4000920c0779000164301de400907030199000030241de4000180701d9000000601fe4000000706d900001c180764000000706f90000940c0664000250b0159]
def fu11d6 := pageBank extraWords 7 52 45 #[0x3c8e83648003c0741b240003a0c071a000431d064d000778e8326800000741b340003a160c9a0003c1d064d000160e83268000741817240003a1c169a0002c1d0e4d000004d80c680026c140624018140a04a3a0a05030211,0xc098902c8804c18140e4400130140b22000003406cd0001a0302e48001b0180c74000d80c0ab20000e0b031d0000009074e8000b0380c74000841c0b92000280e05c9000090702cc8000382c1564000581c0ab200e0a050391,0x7980ae800000d81b640006c1802ba000007a06d9000007900ae80010c18156400134140b040350a050391000788280ac8000f45804740007a4e031a000580c0971000002c04bc80000160057400000b052ba02813050381,0x2183018e800003280574000000194fa0006103011d]
def fu11d7 := pageBank extraWords 6 1 32 #[0x9b0a0581]
end CompactFront
end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d0
def R := chunk book fu10d0 fu10d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d1 i = some t → ¬Possible full target t) : SafeN fu10d0 i n := chunkSafe later ok
end Lu10d0
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d0
theorem c0 : R 0 1 0x1e9152fa454a891406a450189155a81102495122b2d02002d8da5f4beafd2fa7e4beaad2a24c4beb7c070010000080180400aeb003007010024051d2 = true := by decide +kernel
end Lu10d0
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d1
def R := chunk book fu10d1 fu10d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d2 i = some t → ¬Possible full target t) : SafeN fu10d1 i n := chunkSafe later ok
end Lu10d1
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d1
theorem c0 : R 0 4 0x16028753ca1c10a8703ea1c0da87580b017a2c06d4b01a1819614a614f344580d154f3420489f8110176848a11922852a909212424848a11420640c7621b04a86d43a894368950d8204360790da3103886d22a25580a253f0270508954f21b50e9592fa8904c8c40ea89638a2544b6b512bf544afd4fcda80d21b5e895912a315128c5262254a8b2011afd5c0894372fd0309596f8004648e11321943284d122064c6cb61b01686d2622f58086d2622558086d4f24300e86d2623700a86d2622544a04912a1b4ac03918a364629310d87345e8bd4422f4b28bd18a4c45e1c92b2254628bd18a4c44a9511ba394629312186d4629311b8680008a000a265668680122400689d8653c03c08a9e50e97c06804556acc062c0580bd16036a580d0c0529853cd1160343580d0804ab3010acc0323246483937aa34ea83928a664e8041031d8 = true := by decide +kernel
theorem c4 : R 4 4 0x24a3f5188fd21a3f4861211fa4508a8fd1c84247e915ff84a09690d1fa435c0db42704368eba82023f68ca314628c4bedb52fa9f518ba93f28c4be90d2a2434a88e54623949890d2a29f65aba4262e95bea303480241c84d212674a6ff90d21344ec27a5989f9660385980dd6636c598c281e03d5c00ec1b3fd6d8b3185a7e5669f959a7e7f80e5b624c566fed0d2754329090d2704348690ca78432818ea66a1d4f287060a1c17287054a1d4f2874be0d01631c686c283b29853cd115fab34fcd08192b34fcacd85a264de8994aa704e094d29a5544e841031d48bd12a2f4fc89543a2f44a0bd1282d44a96415a2548a8bd6022506a8bd12a8c512ae144a596148955aa2f4fc8bd3f2886168bd3f2595668bd3f28845e96517a594fc8bd2fa9f0629653f22f4be9653f28857e00507238450b050d2674c884113b01 = true := by decide +kernel
theorem c8 : R 8 4 0x40a81502a0540a81505a0541281507a1b40a85d02a0544a81502a1f4188353923d40a8150c2054128bd02a0f4368151121b48a87d02a0f40a83d0da0543886d22a0941483d0da0b0de8c40223103aae01623106c10c222c80ac8c4322e0bc9152fa454a89142e2450a89155a8610c495122b2d0c0b7c2fa5f4beafd2fa7e4beaad2a24c4be149702274e898d1422744e9e13c22749c819031d5b08d94fa364728d91ba3646e15d1b24546e1551b2455d41682da3946cba42cac80ac8d98da375bec303a29f4d2ae14fac857e9a52fa374fcc312fa374728dd55a394be8dd262394be8dd6fa390ba8dc29a395c000d332064508412aa1943284d273099a9152fa454a8914232450829155a84f0a09512284468c0fd8da5f4beafd2fa7e4beaad2fa4c4a8b8023a244a2891212644a6a0d0d24e49c84d031d5 = true := by decide +kernel
theorem c12 : R 12 4 0x20442e85d02222408811022120d681106a0442e8110222240881108a0440a8110221c4088710e245408871022174228f50f07540a86d0fa7240881108a0440a81108a0440a81106a0c43602d0d8254360a5178334360e82484d0b01797041883105a0c41683105a1c486a1d062174148310523f41882c3807141683105a1c41885d052474148310b20c42c88912a8741885d0aa4742a83105a1c4168711da0b41482d1da3f4b68e4048230480c4192390728e41f2e90988e42eae084835a124148490ea1242485d1ea0946e8490ea1d0d88750921d4248751ea1242e82d06a2b41a8ad092094888491121641a8750ea1d47a8750e20b4148590520944a8291fa4300e0801082f06090c1c24309090c28a370b8afe0d41a82906a0a41a8251ba0d41a85d0da0a41419d0520d41219904a0d41286d06a2e42a8350c21541283504a2541a88904a0a41282904a1b41488904a0a47e82512a0a4b68dc0281e03e0b41723706e114232370ae8dc31abf = true := by decide +kernel
theorem c16 : R 16 3 0x10b87742e8890e21c42e1b10e06742e8710b86a42e8e432a1744485d2222e0f0895172444388950e2390e20480881402a9f81427e07a12c2805b0c4762044388712a20442e811022044388110ba044088750220a40881111204438875352044388290e2694a88110e20443885d02204422811172054088110e20443884538a0443881517a044388450220540882c3822501e89409a8904e8941aa250781282785a0c2cb60442e8894c20442e811022044088110221243c1990f2044448110e20445c87122a0442e8f134a0442e8110222e45c1e102204424a811ea0c40881102211408815022114248153024048e03806a8902ca2413289068a241db6d09c164302eb = true := by decide +kernel
end Lu10d1
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d2
def R := chunk book fu10d2 fu10d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d3 i = some t → ¬Possible full target t) : SafeN fu10d2 i n := chunkSafe later ok
end Lu10d2
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d2
theorem c0 : R 0 4 0x20901482533218800825332184cc825a42234cc8251ba2344ea9d13a094e89993a22346e999332094368dd262184300310c20944602d11a5841289d11a3141207111a064128411f20948e8f911a2741296111a594128bd11a1041281911a1844689d0c2fe4468c50c22f4468dd0c20644689d0c2994468dd0c2394468dd0c2064468193a2744468dd13a274468dd18a4c4468191ba0695d050084148391e20e4148a50aa294148390aa2441c891052514729452e0074148390c2395700190521b41c8390aa15012855052154488293fa1847686118a0a47e86109a0a4ce8f11e23c4488296a23e4788612ca3c45e86133a3c42685528a154488611e21846285512a1847285509a3e44897130a1847294528a154268911225c46e8f11ba18426970352184268c509a184728e43bcae83d7ea0f41c83d1320e44c83d37a914de83d48a0f41c8f10720f4b291c02a0f41c8e92ca9152283d0da0e41c83d1320f46283d07a0d41e8e907a3a46283d12a3a4b283d0820f44c83d75a0d44c83d5323a4de83d1323a4209bd37a0f4d08991320d41e8e907a3a4b283d17a3a4b283d0823e47c8e92ca0f45e8e92ca3c4208e92ca0d5108e9082470988e9342314d08e90825942128e0f4508c51420f5728c91920f46483d3b20f4d683d1921546483d18a2300883d1923a4628c91920f4368c52620f45083d2ca2c45883d66a0f4508351420f4dc8e91420f59a8e9032b957283d1c22845083d07a0d41e8e907a3a4b29c801a0f4368e91c20f40c83507a3a41e8e918a0f44a8e918a0f40c88d0c23a47283d12a3a4628550323a0048352b23a40c88c2023a4708c51c23a40c8c5034cf = true := by decide +kernel
theorem c4 : R 4 4 0x8590b01642c82d0b20b42c85d05a2d42a8250aa4341690104a4041688d0ba0b45a8f104a154128590b21642e85916a154308550b23c43085518a164d488d35a184728593524342a90d11a32464839132a34ea8391220e41c9993a24340cbae184300510c20944604d11a6b4128b511a094468dd04a3e41291d1f2474d682516a2341288d04a2343088d35a1845a88d0c2234309700721845a88d0c2394468611ca235108c51923241c9bd51a7541c945332664cc89d1b89e5950c21802486104a2302288d04a2346282516a234128f904a4747c88d04a234d682516a2341288d0c22343088d35a1845a88d0c2234308e511a6b43090d11a3743088d18a2346e88d1ba37008ae402a6f54e9d403a8a54e89d53a6646e81975c3c8794d21e43c8350f21e45a85d1d21e43c8790921e4249ad0f2124d687916a9650e8310f21243c8490f2124d687916a9650e8310f21245684935a2b0308e90aa3a4468e918a3a4628c91920e4dea8d3aa0e4a29993a2c601a8c5032e0 = true := by decide +kernel
theorem c8 : R 8 4 0x102a0545e81502a1f40a83d02a0f4d68150ba0545a81512a2d53c81516a0545a87d0ba0c03a83d18a0d47a8150ba2d40a8150fa0541e81507a1b40a87d02a0f40a83d02a0941483d0da0b41e8244e2314508c5192fd4de8c53a8084a20293a21b40cc320445a81116a044088b5022044088110f20441e8110222d4088b50222e4088b50f2964088b5022044088110f20441e8b52ba04408845022054088450520f41483d04a32572a4548a0e5fea8d3aa0e4a29993a22f40caa62b03206915a1d4569110ea2d45687515a1d4308293020a4c08b54d31d43a8b53021d4568290c20a4568b515a2d4568ad15a2b4308550c26a462a1d15a2d4569112221842a8610c2394648c90726f5469d53326641cad9332994728197042c8580ba164168592b20b45a85905a1541485505a404149010ba0b45a90105a3c4148550521642e85916a1642c8550aa1542c8611ba1645a8f10aa1544a8950aa184728c91920e4dea8d3aa9f00c839452664e890d032b4 = true := by decide +kernel
theorem c12 : R 12 4 0x20445a81116a0445c81116a1e45aa594f20445a83d16a3149881116a0445a8b50220440881116a1e40883d0220445a81116a0442e81116a114d681116a054ae81116a04408845022054088440ca0f42c83d0c2324648c91920e522a8d3aa0e4a29993a22540ccb60040a8150da0040a81116a0040a801022004088010220040880102200416801062030228010620040a80102a0040a8150da0040a80d04a0040a80502a0f4368010220542e8010020540a0850020040081502a0140080502a00408801002004008050020140a801022004008050020140a80102201410805062004248050620313a83c00a0f4dc83d1320f4348293f80b44f2360445a81116a0445a8b543a0445a8794b20445a83d16a3150e81116a044088b5168204088110222d45a8790220f4088110220440884502205408811022114088150221143a82905a0a0268c91923246483937aa34ea83986a664e8079032eb81116a0445a81116a0445a8112b20445a8794b20445a8110222d4088110220443c81107a2d4d68110220440884502205408811022114088150221141483d05a0f4128c91923246483937aa34ea83928a664e886d082a9 = true := by decide +kernel
theorem c16 : R 16 4 0x81502a0544a81516a0540a85902a1840a83d12a0542e89522a0545a8b502a1b40a8150fa0545c83d02a054388b502a2540a8950fa8840a89507a9a40a89502a1745a87d02a0f40a83d12a0544485414a0f44a8596320f44a8611b2254a8965192384508e1133005b208920a384708e1033858150da0545a81517a0545a81516a0545a82c0b20544a8240920543681502a0b40a8250da0541e86d02a1740a8150fa0504283d02a0f44a8151121f40a83d02a0f4368150e20a42a83d12a0b14683d0da0913e8c5132594588c50d00944803119b018b51681545aa6807a2d46200116a2d45a8b9168205348b52ca2d42e8b535a2d4ae8b54d01a4b205d188144949bd3b2764429d510a515089d00fa063b10d81b43683917a0e4368a512a2943683921a0e4369311b81043683912a2503e8950da5603c8c51b23140c86d0822f45ea2117a5945e8c50822f40c95912a3145e8c52622540c8dd1ca3149890d0323140c8dc4f29e = true := by decide +kernel
theorem c20 : R 20 4 0x87d0fa1f43e8310fa0c43e83507a0d4ae87d16a8850e87d0fa0c43e8310fa0d57483d06a5743e8b506a1f41887d1d21f41a95d0fa2d4188611d21841a95d0c22e446a594b2284648a14aa424849092122845081903228450afe0540a81502a0540a82d0603241883d0da0542e8bd22a0540a8bd1783340a81505a1c4448150520540aa810e20540a87d02a0f40a83d12a0544487d05a0f48083d0da054388bd22a3c50082d0e21c41e86d1f2360028c909a6e4ce8a97e83142689109a134268199c45a8b516a2d0508b412a2d4628b416a2d45a85d1702e4d69c517a9853c85d16a6b44a8c512a9a0568c51723104c0bd1326f44c8b1382704549052aa55460818fcc0a86d0d82c40a8b502a0540a81505a0541281507a1b40a85d0d8aa40a89502a1b41609d02a1b41286d4d02440a86d02a0543e81517a0f40a8151721b4a887d02a0f40a83d0da054388281520f43682d3520f4368245021b1568c525238458b55610234828c118338 = true := by decide +kernel
theorem c24 : R 24 4 0x102a0540a81502a0541887d07a2d4ae81502a0540a8310fa0d54083d07a5740a8b502a0541887d1d21f41e95d02a2d43e87d1d20f41e95d02a2541a83107a57418a5914232450a55212424849091422840c8191422855316a2d45a8b41d22d0728b518a2d45a8b50ba2e4d69c517a5449885d16a6b44a8c512a4c5340ed18a2e4628dc01a0e40c9090ca1a4268910331e420898f1cd69ac1ba6b06c9ad5026b5369ad1ea6b54095d3926b53695da2a88070a2135a9b4e2ae91ea9b57490921242484909212284508190322845070a0540a81502a0540a82506a0941a83d12a0542e8bd22a0540a8bd02a0541281504a3d40a8f502a7247a81502a1f40a83d02a0f44a8151121f41483d0520f4368151120941483d12a0a58c009072064508411321943484d1220640c819032eb = true := by decide +kernel
theorem c28 : R 28 4 0x8790f21e43c8496321e43c8b535a0c43c8790f21243c8490f2124d687916a0c06c8790921e4248790926b43c8b50621e424879222124d6879112164308310920c4ae88d2b2285728a14aa42484909212284508a11420640cafe0343c80d0f20340680d01a0744680d01a0541e81d04a0341a80d0f2034308781fa0343c80d0f20745680c1f20742480d0f20741e84935a0340a82517a0340681d01a0740681d07a0340a81d0c21207280d06a0740681d01a0741e80d02a0741280d0520740682903a0f40682d03a3b40682903a0940e82503a0941e89503a0943e8f5118044708990ca194268910326340c81a4c43c8790f21e4248790921e4249ad0f22d41883d0f21e4248790929a43c84935a1e45a8c543a0c54083d06a1e4248790926b43c8b518a87474879092184249ad0a84443083d0629641aa5906a9652c8a11922852b0050ca8d4488a1142284508190330c8150da0545a81502a0540a82d02a0940a81502a2540a8150fa0541e81502a1745a81502a1f40a83d02a0f44a8150ba1f40a83d02a0f4368150e20941483d0da0543883d12a1f47a8c5192064508411321943484d1220644e841082d5 = true := by decide +kernel
theorem c32 : R 32 4 0x40284500a1140280500a014028150aa5740281501a0140682900a03414805062014228050a84508c80508a0142280502a1544a80502a1145a80d15a084c080d0c20142280500a0140a83d2ba0140a80d0420340280d0aa1e0768050620140a80502a1440280d00a0341480505a0341483d0da014168150e21441482d0a23b40282d01a0a4068290c2324708990ca1942684d09a6140c9265cc08811022044088b50222d4088110c20441e8110220440885d2ba984088b50220442281502a6b40a871022174088b50220441e81507a05430a690222d4c08550aa564888610fa284648a14aa424849f13e2424848a11420640cb2a044088110220445a85d092c6408815022224088110220440885d0222d422811028374088110220442e81116a114088150221143c815022114d6879222054ae81112a0c4248a11922852a909212424848a114228450819032bf8010220b084801022004008010020040a87d03a2340080505a0042482d2da004088010b20408680102200408801022004088010fa0442e80102a044368050920043c801002004008010fa0040a8050020142c8441d2004248010020043e80102a0140080505a0043a80501a014168010ea0141e80d0520141683d0da0043a8150e2014128010ea154648e11321943284d1221507881931cb9 = true := by decide +kernel
theorem c36 : R 36 4 0x4088b516a9e4088b50222d4088b5022044088110f20441e8110222d4088b50222e4088b50f22d534a790222d41e8b52ba0445a81116a0451081116a1e4b281116a0f45a9652620445a8110221e40883d0221108a81502a6a41e87d162324588a14aa954bc979162244708e1032066df0222d444a790222d408811022044088101f20441e8110222d4088b50222e45aa1d0222d4c0a690222d41e8fd12a044088110221140a81538a0545c8110220f4c083d02a604c083d1fa0447e83d05a6e4649b93726e692bb17627c4f89b93720640cc320445a811022044081090221e42286d02a5740a85d0222d4088b516a874088b50222d40885d020474229ad08a3d40a85d16a044088110221e42287d35a054088110f21141e84508a1141e8150fa1e4508a114228450a55212424849091422840c8198642284508a114228b538b1d4228b50f21143c91108a1f42284508a1145a9ad8ea1145a8793021e42287c1c20a4228b508a2d4568450f21143e8450c2314228b515a444448590aa1843c8a11922852a9092127c4f890921228450819032e0 = true := by decide +kernel
theorem c40 : R 40 4 0x81502a0545a81516a0540a82502a0940a81502a1b40a8150fa0541e81507a1b40a87102a0543e81507a0540a85d16a1f40a83d02a0f4368151121541483d12a1658c83d0da0946c96548a064508411321943484d1220644e819032d587d0fa1f43e83107a0c43e83d16a6b43e87d0620f41887d06a0f4368352ba1f4368350fa0c43e8e90fa0d4ae87d2221843e8e907a0d4ac8551723a4188352ba0c52c8997fa2652a9c1382534a695513a1040c899132a981502a2d45a81516a0540a8150584940a82502a1b41e86d2ba0540a89502a0543e81507a0541e86d35a0540a87d02a0f40a83d12a6b53c8150ba1f40a83d02a0f4368150e2094148291fa054388241aa1f47a8c5192064509651321943484d1220644e8190332d8b42422d45a8b421a1b07e8b518a1b45a8b420a2d46e0f516a59498d112b22d4628b518a2d46e1192ca251489652b22c4ec8b11625e4bc8b1122384c6819031f9 = true := by decide +kernel
theorem c44 : R 44 4 0x4009010020043c8010220040080102a1f40e91d002014128010920040880105a004008010020043e80102a0140080505a0043a8010b20043c8010b2004088010fa1252c80102a0444a8050aa0043c8010020043e80102a014008050b20041480501a0142c8010ea0141e80d0aa0141283d12a0043a8151120142c80104a3c41c8e1142c143499d3223c09484113c6c8790f21e43c8496321e43c8b535a0c43c8790f2120968490f2124d687938a0c4122690921e4248790926b43c91111a1e4248792221252c879112234308310920c4ae8494b2264de8994aa704e094d29a5544e8991321040cafe0340680d0f20343c80d01a0748e80d01a0541e81d04a0341a80d0f20341280d01a0740681d01a0741e80d02a0741280d0520343080d0f20744680d0c20742480d0f20741e84918a0340a8792220740681d01a0741e80d02a0743080d0520740685503a0f40685903a1840685503a0940e82503a0941e86d03a0943e911238054708a160a1a4ce991082274208423642284508a114228450921143c9ad08a2d41884508a114228450f23d42e87d07a254228450f21e43c9ad08a2d4d6a1d1d21e4248790f26b4221391d2114188494421f4ae8352ba5653c89937a2652a9c1382534a69552aa2644c841032e0 = true := by decide +kernel
theorem c48 : R 48 4 0x20445a8b5022044081350221e4088b50fa0445a8110220440884508a0540a8890222d4088b50221740814108a6b4228f502a5740a8710da9840881108a1141e8450f21141e8110fa1e44c9bd1329544c899382704a694d2aa274208197042284508a114228b538b1d4228b50f21143c91108a1f42284508a1145a84516a1e4c087908a1f4142a108a2d4228b515a1143c8450c21143091118a874228b515a444449710aa1843c89937a2652a9c13822a45494d29a554aa841032e080500a0142280508a0140280502a3c4ae80502a0340280d0aa0140682900a0c4028450084f40280500a0540281501a1440680501a0a40282d00a1540284500a0542a89500a054228b501a1846a98101a1840284500a054028151aa0140680501a1540282d01a1541e89500a0b40a8711aa1542c8d52e20142c80d0aa034148f907238450b050d2674ce99d972105c31de0409a811022044088b50ba1258c811062044088110220440885d0222d42287902a0b1448110220442e81116a1143c8550f22b43c8550221252c8792220c4ac81112a154248991322652a9c1382534a68991325544e841032bf = true := by decide +kernel
theorem c52 : R 52 4 0x23a4748251d24f6948e91d25753693d1d2094121512785349e8e927a9b4748bd27a3a44686127a3a49e8c51d22549e86127a0946c93d18a0947e93d04a4f49e93d18a4f4e48693aa194848693821a4348653c21a434865032bf83d07a0f41e82907a4f41e8e94da0f4ae8e907a0f41e8c506a0d474a6d3923a41e88d07a4f4b283d1d29b41e8954dacc47483d27a09474a6d0505847483d1d20d474a6d06a724e50090d2754328650d2704348690ca784328650ca065c102a1b43693102a2d40a81502a0541681504a0541e86d02a1740a89502a3d41690d02a1b41286d4d24c40a8f507a1b4ae81502a1f40a8bd07a0541e86d02a2e4369510fa0541e81507a1b40a8710504f41e86d02a2e41e86d0fa71462a45342266dca55802d94ce99134227420819b7c088b51129e4088b5022044088110220409681107a044088b916a874088b53029a4088b507a3140886d022044088710ba1140a81538a0545c811022114c083d02a604c083d0220f43e89937a2a454899a4a704e094d29a5544e841032e0 = true := by decide +kernel
theorem c56 : R 56 4 0x2054ae895a2a054ae81502a0540a8310f85343e83d02a0544a8150da3e6de8152ba0f45ea6d662054ae81502a2f45e175062724e483502a0f40a87d02a0f40a83d02a3c48e83502a3c43e8693aafd0628657621a4e08690d2194f0865032eb8152ba5740a89502a0c0ac8151d2054ae83d02a0540a8950fa0541e81507a0540a86d02a1b436b310fa7243e16d07a9b41ea6d07a9b40a95d0fa0541e81507a0547483507a0541e87d0d2754329090d21a4349c10d21a4329e10ca065c106a0d4148350521b472b3106a5741283504a3641a82506a0a0b21690521b41a95d04a4741283504a0d42a89518acc41a95d0c24743083504a15412a6d0521b4768d91fa0947682504a1a4ea8652121a4e08dc28a1a4348650ca1940cb820c0ac83104a0c41895d3924f6948310520c41682c2ba0b41882d3920c4ae8291d20a4188590624f4ac83112a1547493d0b21541282905a4f4628251b20a53682d0da4f4168693aa194848693821a4348690d2194f0865032bf = true := by decide +kernel
theorem c60 : R 60 4 0x40a81502a0540a81505a0541481507a1b40a85d02a0544a8e430a0540a87d0620d4ac8f502a0541681504a0541e86d02a224369150fa0541e81507a1b40a8714020b41e86d05a5b448945122244c894d41a1a49c93909a064488916ac1a8350520d41483504a0d4128d906a094368350ba3648a8282f05f41483504a4741283504a1b41a85d0aa0d43091d0c20d41286d0aa2246c9151da0a41282904a1b4148711da364b68291da3f4b68251b23646e99909a7c4ce8a91b85142698509a2742681996cae1712ba2543615d0d8544aea6d2b8554ae8dc2925753695d2b22f0ba8c517a9b44a8dc2d29b44aa6d2b21a4eab09382194bc8693621951e865031d88150da1b4988152ba0540a8150da054ae82d02a0940a83d02a0b4868150da09436dbd2620543683d18a054368150da5743e81517a0f40a83d02a1f5108150da0f4b28150da0f5368150da0a0b283d02a0f43e8693aad95b28652f21a5b28690d2194f08650332d = true := by decide +kernel
theorem c64 : R 64 4 0x100a0140280500a0140287500a1142880501a0a40283101a0a40281500a0142a80500a0142280506a0849e82d01a0f40283100a014028ad00a114288f100a034148050b20a47e80d0520140a80508a0142280d00a0341480505a0a47e80d07a0140a8510ea1443a80d0521e47a80505a0a0e085104a1441280d07a0a43680505a0b4b68610721351a99d29a1843484d2c2134272620c4188290620b41882d21a0c42e8250623f41682c3220b41882d0620a41a8290da0c42e85906a1641885506a0a4368591120b4168290520a43682d0e2154148310ba1741486d04a36472019032284208990ca1a4268910322740c8197041883105a0d41683105a0c47e8350ba1b41682831a0b41882d0620a41a8290da0c42e859062164188250aa0a4368591120b41682505a0a43682d0e2154168290da0b4b68914522448499129a834349392721340c891122b481502a0540a81502a0b40a82502a0f4368150ba0540a8952186240a8150fa2241895907a0d40a8150b20541281507a1b40a8890da4543e81507a0541e86d02a1c4788290622e4ac83d0da0946c8c5072064f88411321943484d1220644e81903301 = true := by decide +kernel
theorem c68 : R 68 4 0x10921243a8490ea1243a96d0921743a84905a1243a82c35a1d4248750e2124388750920b4168ad0922b4448491122b4248590b21d4388751121d43a8550ea3b4b69a912251448909322535068692724e49c93909a135530921243a8490ea1242485d1ea0b42496d0ea1d0d28750921d4248751ea1245c82d27a2b4248750921d488849112164568750ea1d47a8751120b43a82d1fa1d41686d0ea5b448a29122424c894d41a1a49c939122244268195fc108210a2084288210a21d4b89a9042124108310521441282106a3b46c8510a0674288210a21d4101a10a208428829042404288250424f46a8211aa2b4108ad0a208428855042164288611aa154288750a21d4288510a20a4288590a2094288290a21d4288ed0ea5b4288550ea4442882d0ea5b4288251da364288250a20941486d0a20942c8d92e00742690933a534b886909a2742684e5cc2284508a114228450ea1143c8f508a1741684508a1148884508a125408710fa0d4228450ea714228791ea114448f522a0942287908a1e47a8450e23d48a87d08a0b43a87d0da0a47e89128a2444899129a834349392722444884d032e0 = true := by decide +kernel
end Lu10d2
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d2
theorem c72 : R 72 4 0x10606f4188590620b41882c3720c43819d0620a0c88310e20b41882c3620c42e97032a0c41490d0621742c83105a2242c8b92187542a9010aa254721890622e41688905a1c42a82d052254168710526a4b81c92e23941628404a210468a909a2c53e86909a3365b0020b41690d0020c4008010020b4008310020040082d0020442880100a0b4008110021640082d0020b42c90d002044188710a20b50090d0020b40282d052ba40081105a1c40082d062004008010220040882d1720140080502a114868010220041680105a0040882d1720040882d0e20147880105a0140a82917a0040882d0e2004088010220140080502a004088050ea140e28510520043a8550721504484d162674ce8550d21344f52200418831002164008010020042482c36a004088210020c4028310020441885d0020042c801002004088010220140080502a0040880105a0041682d1fa004168010620040882d0e20043e83039a0141481d27a0140a8290da0043c83150200400801022004088050020140a801022004088010220140080502a004088050920842482106a0041a8280421348484d09a674a68290d21344f2e6120da8490ea0c43a8490ea6a42482d21a0c42e8750586e43a8490ea1c42485d0ea1241683115a1243a889062224568490521643a8710ea1c43a8750521d43a9110ea5b41885d0ba1643a8911222448499129a434348911224e49c84d032eb = true := by decide +kernel
theorem c76 : R 76 4 0x8110e21c4a88110ba044088110e20442e8110221d408829022044448110e21d438b192a20443882934a044388110e21740881108a0440a8e5022044388110e2114e28110e20545e8110e2114088150220b41689128a41482891122644c8a0d0d24e49c84d0332d8110ba225308110ba04408811022044081a10fa0d43e811112044388111721c48a8110ba6058c8110ba0d4ac86d0220445c8b83aa044088350220d4ac8112b20440884502205408845302054189012027f61a9fd122134f89fd29a894349fd80a1340cc5e0442e85d022224088110221240885d0620442e8110222240881108a0440a8110221c4088710e245408871022174228f50f2a040a86d0fa7240881108a0440a81108a0440a8110621244894512242448891322535068692724e426819704248490ea1243a8490ea1c4d4a1d0921743a96d0920b4248743887243a8490ea1c42485d0ea1241693d15a124568892228742485d15a1242c9710ea1c43a8710ea1d4768751da5b47e8ed2da1d4b69855b261484cb929a9c43498530a4e49c84d0330c = true := by decide +kernel
theorem c80 : R 80 4 0x20d41a82906a0a41a82506a0941a8251b20d42e8290587b41483504a4041283504a1b41a8b90b20d42c8590aa0d4128950b22242c82904a0a41286d0522242a96d0523f4148fd1fa3741c8191421044c8650d21349c81913a13426b560d41a82906a0a41a82506a0941a8251b20d42e8290587a41483504a4041283504a1b41a8b90b20d42c85904a164128950b22242c82904a0a41286d052224768e52da274e898d1422744e9e13c22749c8190322744eaa60c0ec8310520c41683105a0c42e86d04a374188291fa3941682c3c20b41882d0620a41a8290da0c42e85906a1641885506a0a44a8351120b4168290520a43682d0e2154148290da1b4128d904a364728381e2280948991ca1a4728911ba274868198642e1d10ba224388710b86942e18d0e21c42e9a83321747285d112174888b91286145c9110e22543890c35a244a290520a24448a0d3624e49c84d031d8 = true := by decide +kernel
theorem c84 : R 84 4 0x41a8350520d41483504a3741a8251ba0d42e82905086414835048854128f506a2e4128350aa0d43085504a4441a88904a0d41282904a3d41488904a0a4129110525b4128291fa0d42e85d13a274c68a113a274f09e113a4e44e89d032065d708a1142284508a1143a8450f23d42285d04a11422845222114228790921f4ac8352b21142286108a1e47a8451123d48a82517a1143c8450f23d4228711ea4543e8450f23d43a23904a0a41a959172584e898d142104aa9e13c25849c9612c20640cc320d1048350520d41483504a0d46c8251ba0d42e829050844148350488341283504a1b41a8b90aa0d43085504a0d4128950aa2241282904a0a41286d052224128291fa0946c8ed2da0d42e85d1ba6640c8a10822643286909a2440c89d1b89e5ed0687f41a82906a0a41a82506a3641a85d12a0a4142050520d41220104a0d41286d06a2e42a8350c21541283504a2542a88904a0a41282904a1b41488904a0a47e8251b23b4b689d3a26345089d13a784f089d2720640c89d13aca = true := by decide +kernel
theorem c88 : R 88 4 0x20d1128350aa0a4148350c20a41221906a1741221106a1741483443a0d4128e506a174121f506a1742a8350c23c1148612221545c86112a1545c861052094888290e20944a8290e209472854482180f68292180c5088c12aa064708650ca1349cc060141a8291ca0141a80500a0141480506a0140280d00a03414805022034148050220142a80506a144b88050520341482534a014088350e2034148251b2014088350e20141483500a014068051e2034228050220340a805022014148050520347c8050520342282538a014088290e20340a82517a014088290e20340280d08a0140880d02a0140880d0ea0111e80d05a01416861332384708191c2104d08650ca1349d4460141a85534a0141a80500a0140280500a0840e80c42a0143c80c41a0143c8050aa014148051e20a46c80506a0347882534a014088350ba034788251b2014088350ba014028f11e08a4028050424f41280d0920140880d0620140880500a0340280d08a0140880d02a0140880d042034228053020340a805302034c082123a084808052000b4cc84d09a064dc8412aa1943284d3fca380506a0d40282900a0140280d04a0140683500a0441a85d01a0d41220900a044028050aa0140280d00a034228050220340a805022014148050520a46c8050520141a80d04a0711080d08a0947a8050fa0d4e480d02a094368050fa0d15280500a0340280d08a0140880d02a0140880d00a034228050220340a8050220341a8050620341a805062090148191420640c8412aa1943284d274b9 = true := by decide +kernel
theorem c92 : R 92 4 0x2044388892a20442e811022044088110220d43e8350fa044448110e2044388110e20d4d48110ba044088b90220441a81106c0343681102211408815022114188150620d41889d3a20640c98d1422744e9e13c22749c819032bf8110ba17408889022044088484620441a1fd022044088890220442281102a044088710221c4389150221c40885d08a3d43c24902a1b43e2450220442281102a0442281102a0441a83113a744c68a113a2744e89d3c27844e939032065c10620c41683105a0c41687121a8741885d0520c4148fd0620b11e24105a0c4168710621741491d0520c42c8310b22244aa1d0621742a91d0521641687105a1c47682d0520b4148fd1b20a47e8ed1fa99532925142e14aa9250ca4944e84d2720640cc32121188490521243a8490921747a8250925b43a87446a1d4248750921d47a8490ba0b41a8ad06a2b4248252221244482515a1d43a8751ea1d43882d0520942a8251b20a47e89d3a26345089d13a784f089d2722744e819032bf = true := by decide +kernel
theorem c96 : R 96 4 0x83506a0a41a82906a0946e83504a0d42e86d04a3646e829050964148350489541283504a1b41a8710aa0d43085504a0d41289506a1741282904a0a41286d052224128291fa0946c8290e20943686d1ba6640c8a10822643286909a2440c89d032066190b89342e8890e21c42e2350e08142e8710b88b42e1f03f21744485d2222e128895172444388950e07a4868cd3a2304aa98d31a8f51e8cd2720640c762044388712a20442e811022044388110ba044088750220a40881111204438875352044388290e2364a88110e20443901102204422811172054088110e20443884538a0443881517a044388450220540882d05a274e88e11c26347089d13a784f089d2720640ccb60442e8894c20442e811022044088110221243c2010f2044448110e20445c87122a0442e8f11b20442e8110222e45c25102204424dc11ea0c40881102211408815022114248153024048089d3a21342698d3722744e9e13c227602819032eb = true := by decide +kernel
theorem c100 : R 100 4 0x40283500a0140280500a0343080500a0440a80500a0840280d06a0140683500a0440280501a0113680d00a0340a8050220340280d00a0340a8050220340282d01a05402875048124120950c03f412150338694122190489657f00a0141a8050420240080500a0140283500a0340280501a0d4048050220140226d00a014008090020240080903a004048050220302280c1920307c80c25a030a68203420310a80c4aa468110ba044088110220442481106a04408811090994088110221140888902a0442281102a0442e8311da1b01e86c1222f07a86c290650cc8e44b9cd81502a0540a81502a0b40a82502a0f4368150ba0540a89502a0543e83107a0d4e48f507a1b4ac81502a1840a82538a0541e89535a9e40a85d0fa0541e81507a1b536b3102a1c4128290523f40a87104a2f47a8c406a064508411321943284d122064b08190332d = true := by decide +kernel
theorem c104 : R 104 4 0x2024048ad0120240480901202408849002024048090ea024048090121e4248090120442485d0020b4028090120240480908a0240080901202404809002024008050020141882c2120b09290026a0b0ac82c36a0b0ec824462bf809092024048090120240480901212404811042024048090120440882109215132809012024048090221244480908a024088491120040480908a024048450120442485d002024008210020c41082d0581541609d200414161550586c4161e44388b61906a0d4148350520d41283504a3641a85d04a0d41487450a0a41a8253020947a8350e20941a8ad06a2b4568ad2220d44485906a2b4148251ea0a4448250521646c96d0b25b4148fd1ba0e426b3533a2646e86909a2442681909a275ab0689c41a82906a0a41a82506a364128d91ba0946e8350ba0a41427d0520d41227504a1b41a87104a0d42a8350c21543089506a2241283504a0a41286d052224128291d89841487104a0a47e8dd07040450131132374341a91223740c8dd13af6 = true := by decide +kernel
theorem c108 : R 108 4 0x404809012024048090121243a8f501204404809022084048090121d404809012044048110121140480103a024048090220240880901208404809022024088090120040482106a0841882102a084160610584442c139058584161810587050023980c08811022044088110221c40885d0ea04414811022044449a8522044088451ea444229110929640a8310220442291116a9e40885d15a0441481108a3d40887108a0440a811052694088712020b44a8c9032284208990ca1940c81909a2440c98d80c2484905a1243a8490ea5b4d48753521242e8290925b43a87451a1d4248751ea1242e8750920b4188ad0622b4888490ba2b4248590621d47a8750e21d43a82d05a0a46c8750e21641690d07206450841132194348190321344881913ae0809092024048ad01202404809022114068610120240480901202424809022034248090120240480909202422809022124388010120240480908a024088010120040280102a0141882c0b20b05085821a0b0ae82c3720b0f086046ad5 = true := by decide +kernel
theorem c112 : R 112 4 0x40885d0ba0442e8110ba0440881102212408835022044388110e2044388110ba1147a8110ba054368110e2044088890220442281102a0440881108a0440a81108a0440a81106a0c436839082064708a10822658286933a2442089d6ac088110222242e8110ba0442e8110220d408835022044388110e2044088710220442281102a04408871022224569a90221741a9a50222240881108a0440a81108a0440a8110b20c45e8390322840c8193422643286909a2440c89d6ac00859002004008010020040885916a004088050020141680100200400299028a7400811042074028ed00200400801022004088050a23b40280100204400811042004028010420d41a8540d02a056854232150b48542fa5c0e4854482e08010020c40080100202400811012004008010020014a8090020442881d0020141680100200404809042004008090020440480102201410805002024048010120103280414a0108a80427a010b28042f2140e280447aa9 = true := by decide +kernel
theorem c116 : R 116 4 0x2044088490220d42e811022044088110920441a811022044228110e205408845022054088310b21b05886c1822509086c2e06f0e8224499b785d0ba2242e8710b8a242e2690ba1c53085d632174d285d112174888b912a2e47a8710da1c5742a11326f420819132284e09c129a534aac78e14048110f21740481101202404809012024048790920240e8090f20240880902202408809022024088090220741a80d0fa02404875012024048790120040480901202404801012024048790020240081d04a0c03a8301a20c08e82c2820c0b683039888124c8a044388892a20442e811022044088110220d43e8350fa044448110e2044388110e20d4d48110ba0d4ac86d0220445c8110220d4088352b2044e481102211408815022114188150620d4180710720640c819142104aa8650d21349c81913aeb = true := by decide +kernel
theorem c120 : R 120 1 0x8110e20440885d022044088490f09b43c81111204408811092224088551120440888902215408845092054248311d8210408bc1722f0668bc2ea430ea2284a1f9 = true := by decide +kernel
end Lu10d2
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
def R := chunk book fu10d3 fu10d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d4 i = some t → ¬Possible full target t) : SafeN fu10d3 i n := chunkSafe later ok
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
theorem c0 : R 0 4 0x40a95d02aa940a9ad02a0e40a83902a5741800502a0e41a83902a5740a81502a0543e87d07a1b51c83d0320542081502a1f43e8e90fa3141e95d02a0641887d1d20541e95d02a0641a83107a0641807907a1041881954c0283d00a0e40283900aa940284500a0e40283900a0940e88d01a0e40683d0720e40281507a1b40280507a0140280500a0743e805d720140aeb901a0640284100a0140280501a0140683d00a0540684100a0640280501a0340683d00a0540683d00a0640680d01a0f40282d01a0940281903a0640e82501a0641e81901a0f41e89604c0283d00a324028c900a7640284500a324028c900a0a40e00100a3240683d1923240281507a1b40280507a2c45880500a01448c3900a0340280502a4240684d00a6740280500a0140680501a0f40281501a6740284d00a0140680501a0f40281507a1b40683d00a1340685100a0544880d0520142680d07a0741280d09a0703880d09a0f42680d07a0f43715a044088110221e45a8110220440881116a1e40883d02204408845022054088450aa0f41683d04a4a59c9d93b29d5aca7541bad69686d181b7 = true := by decide +kernel
theorem c4 : R 4 4 0x8d51a80446a8511aa8a428c351aa1446a8610a20e46a88d0a23b46a851712145c48910a28a46a8511aa0e4288a51aa475c48f91aa1446aa291aa2446a8d51aa2946a8391aa2346a8611aa3546aa291aa5c61ec3d1aa0e5149451aa1556cad91aa5c514a291aa8a46a88d2e23746a88d1aa1846a9711aa234308c51aa2341c8391aa5c41c8d511a354b888d1bc618550a80342a8290aa0a4308250c2314148390c20a4788251e20a47c8250c20e4788a50c20942a8550c2184308a50aa0e4308551f21841486d28a18462a850aa1846288d072184468dd0c23941c99e074de81d11a0740e82103a0840e8211d20741c82111a0743082103a074de81e03a0844c81d37a084de81d1320841c9bd37a07522d31a62084de81d7fa0840e82103a0852281d0720848e81d0c20840e82103a3e41083903a3c41091d03a3e41091d03a0844682111a0847482123a08446a4514a084468390720848e8390422341088e0a40eae503a474588b103ab940ec7d0431f40eae5042b940eb350423a572ae503a3280c8c9042b940f01503a0741081d042074108c903a7641091d0580140e8250420741081d0420741087903a3241088d03a1841081d042074308211920742a8212e20743082111a0741088d042234108e90422341088d1920e41088d06a5641088d1920844682111c40 = true := by decide +kernel
theorem c8 : R 8 4 0x20340682501a664cc80d332024cc999a426641089d03a274e89993a2034cc9990020341880d01a0340682501a5840e96113a0344e80d03a0940080d02a0340e8250320340c80d0180665ec812c2274028010321044e96100a0042081913afe40280101a0644ea6500a01410819032744e880d13a2740680506206406819f440680d1f20340681d01a074e880d13a0741e80d02a0742480d0820343c80d0c26650880d3320369081d3320800a81d3a2234e880dd7a6675e81d07a6645280d06a0901e80d0826640680d03a0340e89d01a7440e83d01a0540e84101a0740681d3a20381081d07a0340a81d01a074e880d4ca0741280d0520741280d03a7440e82513a2740e82507a1b40e82630c0282900a344028f100a2140288500a6240289110a244029450525142801100a344068290c00340281510a2140280500a24402b510a20a40280d0520140a80d0520142680500a014488053ca0a4f280d00a0341e87d18a0140a80d09a0148c80528a0144880d00a0341e80502a0341480509a0344885130a0341494528a014268911221441280505a034268501c20342683d09a03414828204c480500a3c40280500a514029fd01a0140683d00a0540687900a6740283900a1545288500a2940283900a5141c94500acf414b3d01a1841083901a0f4308c500a0c41c83900a6741c80500a015da80528a0340280d07a0140a80d33a0140294500aed40680501a0f40281501a014069450a2b640682928a8a402a290a20940282501a1406e80d07a034148281fc61 = true := by decide +kernel
theorem c12 : R 12 4 0x8110220400e81107a2d408811022044088b50f20441e8110220442281116a0540884515a0f41683d04a926e28c93b2344ea8d128a9a59286d031cd80500a0a40280500a0142880501a1140281101a1540280500a0140280d00a034228050220340280500a1440280d08a0140880d00a0342886105a0340285905a0342285104a1543680d0aa1440683d01a1541e8b51923241c9bd51a7541c9453327441c8390a84e6710f21e5348790f20d43c8490f2c95dc84914c094748790f21e424879092c943c8490721c41c87914a0c43c8490f21243c84914a5b4528790720c43c84915a2b41c8792223a42a849072c947488d1d20e4748c549c0682501ae34068f901a84406a1101bb040ea1101a1840e8cd11a334069d171a7440e8254228440681504a1b40680d0a20340e82501a3340e82501a0540e82501a0640680d03a0300c81d19a0362281d07a0340a81d0320344081d01a0746680d8820741e80d02a0741280d0320746680d4ca0741480d0520743080d0320740c9d13a2074128cd19a0741283d0da0740c82503498 = true := by decide +kernel
theorem c16 : R 16 4 0x40680d01a0341280d01a0743080901a0440e80d01a0741280d01a0301680d01a0240480d0120240480900a02410821002004648c91923241c9bd51a7541cc35332664cc89d0185247701a0342880d03a0940681d04a0340881d04a0340680d03a0301481d01a0741e80d0220740681d01a0740681d08a0340881d01a0740685503a1140685903a1840681d07a0741281d04a094469bd23a2c4469d40228a4468cd11a8441281975c0680d01a0341280d03a0340681d04a0240681101a0741280d01a0301480d01a0140480901202404821012004068150420140680d01a0700081d5ca074de81d3aa1461a81d13a074cc80d0325c8610c0094308251180844682511a3141283911a0947c82523a3e44682511a0e4128a511a0944686111a184468a50c20e44686111a1847288d0721848688d1ba184468c511a374468dd07251 = true := by decide +kernel
theorem c20 : R 20 4 0x4008010020b4008110020040682d002014168010020040087d0020440080105a014008050020040880102200400805002014008050520040880500a0140a81500a0342a92937a7669a8853aa15006885452844e882d032b48010020040080105a0040881d05a0040282d002004008010020b400811002044168b500a0040282d00200400801022004088050020140080501a0141e8010ea0142280d0520043a82d00a0b40e929132764ec8853aa2144888510a844e882d03301809012024088110120443c01d01201408809012024048090220445a8090220240881116a0240480501202408809012044048110222d4048090020240480900a004048450121540283d0020b4028512534c4ec9d910a75442bb510a215089d105a0661901a0342880d03a0940681103a0940681d04a0340680d03a0301681d08a0340881d01a0743080d03a0340e84501a0440e80d03a0342882901a0440e80d0aa0740685503a1f43e92937a764ec8853aa214a2a11422845c682429aca = true := by decide +kernel
theorem c24 : R 24 4 0x81502a2f40a8150fa0541e81507a6b40a84102a0e40a89514a2140a8a502a0e43e8390601041e8c506a0e40a8410720540a87d02a0f40a83d0820543e81507a0541e81504a0a41e86d05a0f412141394048090100e43c035012044048090122b40480d0aa0240480901211404811012024568090120340480902202408809012024048010120345683d16a0240880908a1140680501a0342a92937a764ec8853aa845088855b284532855032e0809012024040310120240880901202404875012024068290120240480901202404809012024088090120440480901202400809012024048050220240480900a324648c91920e522a8d3aa664cc8395b266532805032a98090122b404809012114048110121f4048090120140480901202408809022024048090120040480902202408809012024048010120243c8090ea0143a83d16a0240880908a0240283d002014288c91920e4dea8d3aa2b004839b92664e882d03301 = true := by decide +kernel
theorem c28 : R 28 4 0x8150da0546881517a0544281510a054c482d10a0544a82404a0546881502a0b40a8250da0541e86d02a0640a8150fa0502283d02a0f40c8151021f40a83d02a0f4368150320a42a83d12a0b40c83d032090a6a4e0040a8150da0040a8390720040a8010720041c80114a004528010720041c801062030108010720040a80102a0040a8150da0040a80d04a0040a80502a0f4368010320540c8010020540a04500200400a0528201400805032004208010020040080500201420801032004008050020140a801032014108050620040c805032030a50260040a80102200408801022004088010220841281d08a0141883d002044008010b2004008010620040280100a004008010020040280100a00400801062014008050020141088d00a0c40083100a080a28291920a48485529a0a4348296780544e8310331780102a0544a80102a0e41c80102a0041c801072004cc8013320041c8010720041a80d04a0141c80102a0040a80102a0040a80104a0040a80dd8a0f40281507a1b40081902a0640080102a004008010020376280102a0140c80108200400801002014008050820040c8010020140280502a0040c80500a0141a8010320340c80d06c09 = true := by decide +kernel
theorem c32 : R 32 4 0x402829050164028a900a0140280500a0a4029050a2014068c100a0540684d00a0c4140e900a2a40297500a0a42a05500a414549050a20a45494900a854068291522a4028c10523040280500a414029690525a40680501a0f43e05100a3040299d0526740290500ad740680501a0f4028c101a0a40284d01a41428a0901a0a48290500a1341484d0a23040282d01a134280e50503e40684d18213406829050439f700a0140285500a2a40280500a154029051aa014068e100a0540684d00a0c42a8fd00a2a4588050520140280520a015a09f13e20340280d07a7c4f88051c2014ce9f100a2a40297500ad042ab4100a4145490501a2a402a1501a384548a900bb342aec900a1345480520a015ae80d00a0341e8051c20342a80509a034828d54120342a90520a0142685509a354708050b2034268d51da1548680d09a3842680d0aa154874720040a8010220040a8010220040880102200416801062030148010620040a801002004008150020340a80100a054008110020540080d0020140a801022004008050020140a8010220141080506200424805062030a883d3d20f45883d0d20a4f201919b1781116a044088110222d40887916a0441e8b50220445a8110f20441e8b5022044088450220540884515a0a41682805a4a4948c93b2216e688590a84508045101f9 = true := by decide +kernel
theorem c36 : R 36 4 0x801002004008010020043c801022144008050020b4008010020040a82d12a0040880102a0b44a8050020045682d0021f4008010fa0042282d0da014008050020142880507a004088050f2144228010220440282d0a20b44cd311322c4e09c10a81544c89918230460819a7404809012024048090121e4048110121e4048450020243c80901202404861012114048450121e40484501a0d43c8090120242280908a0243c80908a07404809052024228090520242281d0a20743c87d1326f44c8b138270454905182304aa9551823062f0120240480901212404809022114008090f202404809010174048090121140484501a0d43c8090120240480908a0242281d012024048450121e40481103a024008090f20040a8090f2264de899162704e08a920a554aa8991323040cb821142284508a0b40a87908a0f40a86d08a1143c81512a1e4228151121b43e8150f21143683d02a1e45683d0da0b4128950db716e2a89162d558494920aa24aa8c10320f = true := by decide +kernel
theorem c40 : R 40 4 0x4048090120240481108a2d4048110120240484501200404845012024048110120440480915a0240480506211404811012044048090120240680901a1141e8b501211404845022144048010121144c9bd1322c4e09c11522a454a092aa5546081980c0480508a0240080502a00402805002014168050120140206100202408851012014048ad01200400821002014168010020140080500a0540080505a014008210420140280505a034948e1162d558480c09a145048c1182b4809012004028150020140280100a0c40480900a00400809002024028090020140a80101204406809012024008090020040280100a0140a80100a0c4028010a20840280500a0c4068c91c228470899802d94060491aa824708e11c2065c101204404809012024088110121240480101204404809012024088090220240881116a02404801092044048090120440481101202402809012024028090121e4048450021f4048110020243c899132264589c13822a454899132554aa8c1032f6 = true := by decide +kernel
theorem c44 : R 44 4 0x21142284508a1e42287908a1f42286d08a1143c81512a1e4228151121b43e8450f21141e8450521141e82dbac0c6ea8b205c0a4a4905182304608c0ec408871022044088110201740883d022254088890222b40883d0222d40881108a0b41e8150522b41e8111120f4308953d24a76a8b1da3124548a93d27a4fa880fcc08811022044088110f2044088110220444a84508a0542e8b50220442284507a1141484507a0441e8790daff59cd3916270624c8920b4e69c8c1181d884508a1142287902a1e4228150ba2d4228450f20544a87908a0544486d0fa1143c84507a1141484507a0b41e8790da9359ca4d163746e805920a9752ea5d031f9 = true := by decide +kernel
theorem c48 : R 48 4 0x204436811022044088100da0441e81112a0440881112a044308950220f4368110220441e81107a0444a8451da0b43887107a184589d91622c4bc9791627948c919232204350a20040280d00a0341a80d0101b40480900a0040280900a0040680500a0040680501a0d4108050020240a8050120340680d00a0540680d06a0700084d3726745481c0d21344884d09a1342684d0327283d07a0f41e8290681a41a8e907a3a43483d6d2595b483d07a594bc979053b848483d04a0f47483d07a1a48483507a3a41e8e907a3a43483ddba3e50082507a0a432c8d1f20d47486923b764748691d29b4b2b314f4088110220443c8b50220f45a95d0220440881116a1e40883d02204408845022054088450aa0f41683d04a4a59c9d93b24a76c929120194b086d031d8 = true := by decide +kernel
theorem c52 : R 52 4 0x20240480908a1140487501202404845002024228090120242280908a02404801012014048150120240080900a0240487d0121e40087d0121140083d012114008090020248490921242484909212424508a1032064508a15a4048090121d40480908a1e40480900202404809012024048790120540080900a024248090121e40487d0121140080900a024008090020240083d0121140083d012124849092124248490914228484909032064508a154c0280500a0140280501a0940280d06a0141a80d02a0140883500a0141480500a0340280d08a0140681500a0440280501a0140680501a0540281101a0140680501a0540281101a0140681500a0c412839032284208990ca1a4268910320640c81980c0080100200400801002124168010420041880502a00408831002004168010020040880100a00402815002044008010020040280100a05400811002004088050020140a801022014108490020440882106a0841a8291921348499d29a0a43484d1221344e84d03338 = true := by decide +kernel
theorem c56 : R 56 4 0x809012024048090221145a8090220240480908a0240080901202404811012044048090120240282d05202408809022024048090120340484501a1141e8b501204404845022034048010121f41c8192121943484d09a134c281924a1044cbae02408809012024048110220242480900202408809012024048090220240880901200424811012024048110120440480900a0243c809012014048090f2024228010fa024088010120541c8192121943484d1221103a8198f21044cb56024048090120242480901204422801012024048090120240480908a0242280d06a1e404809012024048450121140e8090f2024048450121e40481103a024008090021f4048790600140c9090ca1a4268910322740c81908226595012024048450f26b40484501202404879012024048010120242280908a02404809012004048050121e40087d0121140287907a6b4048450121e422801012014048010120040490921242484ee5dca424848a11420640c8a1142ca = true := by decide +kernel
theorem c60 : R 60 4 0x10121e404809012024468090120443c81d012024048090120243c8090121e40481103a1e4248090120240480908a0240881d012024048290121140482d0020341481d03a0741e81d0fa2c4588b11625e4bc8b1122384c68b11620640cb820240487901202404809012024048090f2024048090120243c80901204404801012024048050120240480901202408809012004009b95ca6e4dc9b9a4aec5d89f13e26e4dc9b93720640c9460445a811022044088110f20441e811022044080810220f45aa590220443c81116a0f4088451da0540a13d07a1f4589d91622c4bc97916224470ddd032063dd00a284148a100c0d40280500a014028054320f40e88d00a0340c86101a0a4028310523f4028a100a154588b100acd4028a100a284029b901a28402b3501a0643c81900a384508a100a0140280501a014068e100a064068550f01d40283100a0140680501a0f40281901a0a40282d01a0340683d28a0341480505a0740c80504a0341280505a034148e11c20341481903482 = true := by decide +kernel
theorem c64 : R 64 4 0x809022024048090120440880911a0240280902202404809012024088090220240880900a044228090120240880902202404805012024048010021e404845012114008150021e40a8b500a004589d91622c4bc979162244588b11c26340c8197b4048090220240480901204408809012044088b50121140480109204404809012024048110120240480108a004048090120240480900a0240480900a0040480908a0040a8010f2004048a119228774bd57aaf54848a114228450819032e080902202404809012024048110120440480900a02404809012044088090221804080900a0442a80902202404811012044088b501202402809012024008150021e4048450120a4008150021e40a87100a004589d91622c4bc979162244588b11c26340c819914068a104a28406ae501a0340680d03a0341281d0322340e88d01a0540e82501a0d4128d901a284068611622c406b3501a2840e8a101a6e40e8195cab94068e11422840e8a101acd40680d03a0340e8e101a0640e80d03a1842407901a0d40e80d03a0f40681903a0340e82501a0a42807d01a0640e80d0520747680d052074128e11c2074128190320741281d04c6c = true := by decide +kernel
theorem c68 : R 68 4 0x1012044088b50120440480901202404811022024048090220040480902202408809022024088090f20242280502a02408809012024048090120042280101202408809012014048090121d4028090220040490921242484a554aa4248490921228450819033228090aa024048090121142a95d012044048090120a40480d012024048081120f046809022024048091da024068290f20240a809022024048090120340480d07a0140a8090f21e40080505a034068b13b22c4589792f2134268b130a38492819033018090121140480901202404845012024048090120204280901204404809012024228090120040480901202422809012044048090120240480d0520240480900a004048090022c4648b11429552a9792f2134268b130a38470819032d5809012024048090220442e80902202404811012024008090120240481101204404809012024008450020240880902202404809012014048090f20242280502a0240880908a02402809022004008a11922852abb17628d51aa3546a2845081903301 = true := by decide +kernel
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
theorem c72 : R 72 4 0x10120243c809012024048090121e404809012024048790120240881d012024048090120240280901202404809012044008091326f4548a9133494e09c129a534aa89d132264208191dc028f100a0144c80508a0140280500c0f41e81d23a014068411f2034128050620144c8050520140280500a0340280d07a0142080d05201416805132015d68051320154c80d0c20144c80d0821e4208053422644c80500a0340280d07a0142080d0aa0141480d01a0341f03901a1540282d03a1040285901a1540282501a0a4d09a101a094208421ac008010b200400801002004008110220140080505a11400801002004008110020140080508a004008010020040280100a0040280d00a1d40087500a0341480502a0043a81d04a0040c8c91922643286509a244648c90326340c8196ac088110220443c8b50220f45a8c5022044088110f20441e8110220443c81107a0442285502a050ac83d0fa2c4588b13b25e4bc8b1123784c6819031d8 = true := by decide +kernel
theorem c76 : R 76 4 0x80900a1140480100a0540080500a0040280900a010488010120442880900a0241480900a004008010420140080505a0040080500201402815002004088050020840080500a035229a11336e52ac016ca674ce99d972685c2841032d5809012024048090220442e80902202404811012024008090120240481101204404811012024048010021240481101204404809012024028090121e40484500a0f4048110121e4048050120040489937a2652a9c13822a45494d29a554aa8410330180901202404809012044088090120040082901202404809022044048090220445a80908a024008010ea024048090120240480501202404805012024048450020240880101226774899132704e08a91522644c9552aa1040cafe0347c80d01a264069bd01a0340e80d0c20742091d03a4740681503a0940683501a2640682501a0340e80d03a0f40684103a0340e82501a0a40689901aeb40e89901aa640e84137a6f4069a11322640e9bd01a2640e80d03a0f40684103a0340e86101a0a46a85501a1040e80d0aa0743080d0aa074309a1342074128410820741281d04c1f = true := by decide +kernel
theorem c80 : R 80 4 0x80d01a3a4068210020140680d03a0340681d1d20040681501a0747480d01a0305280d01a014008050020740280101a054028010d27540e0690caec4349c10d21a4329e10d21a4328192340a95d02a0540a83102a3a40a83d02a0c05081507a0543e81512a0f40a83d02a0d47683d02a0f43e9110d275584b090ca5e4349b10ca19432818e6c748e904a3a49e8e927a7847493d0d23a5b4dd96d24f4748241282649e91d27a3a49e8651d21a49e8e911a474468e927a1a4309b1bb26c49e8611da7869e8251da1969e93d1da4f4349e127a4f49e86527a1a527012044088b50120440480901202404811022024048090220040480902202408809022024088090f20242280507a0240880901202408809012024008010f202404811012024028090120243a8050120040494d29a534a68994aa5377694d29a5544e84103322 = true := by decide +kernel
theorem c84 : R 84 4 0x4008310020042c8010020543e81d11a00402801002004008310020540e831002014008010020c40087d0020541886d00a0040280100a0340280100a0f40683500a0f40081500a004349d5612704329790d21a4348690ca8f4328196ac008010b20040080100205418805002014008010020b4008010fa0c40080102a0c4ae805052034028010020040087d00201400805002014068050020140683500a004028010caf54328650d2704348690d21a432de50ca0657f0020c400801002004008010620040a8210020140080102a054108310c028400805002004008150622540087d0020541889500a0040280100a0840280102a0141a8210520141e801092054448050021a4eab09382194bc8690d21a43486547a1940cc320347480d01a0340e88d01a0340a83d03a0341080d03a3a40681d1d20340a81d01a074060a503a0340e83d01a0540e80d03a0341481d07a0341681d01a0740e81d07a0743e8693aac24e08652f21a4d886547a1a434865032bf = true := by decide +kernel
theorem c88 : R 88 4 0x80102a1f4ae80102a004008010020043e8310020740087d00a00400815002054008150020540e8e901a0f40283d0020540080105a0043e80100a004028010020040280100a0040281d04a0141e80100a004348690d21a4329090d3bb4348690ca784328199140285500a0140280502a154ae80502a0340280d052014068050082b41e0b100a0541081d01a3b40280d00a0140a80502a034288ed01a0140680501a0f4028150423a47480d042034068693aac24e08652f21804c8690d219432865032e080500a0d40280500a0040281500201402804152004028150a20740280d0520140680500a01400801042004028150020140a80d0420340280d00a014008050021a4eab656ca194bc8696ca0304a8690d219432865032a9801002004008010620b4e480102a00400815042004028010020041680102a0040a8010fa0040281d00a0040081500205400801042004028010423a41083500a0f4008150420f410805002014008693aa195d88693820a04e8690d2194f086503301 = true := by decide +kernel
theorem c92 : R 92 4 0x20142a80500a0140280501a0140682900a0340a8050220a43880500a0840e80d1da0140682900a0441485d00a014068511da0340280d02a0140882100a0340280d02a0140882109212402821062124068490921850804d15213426860132134c284d19a1340ccb60140283500a014028050020240281100a0142881d00a0341480500a0341a80900a044028050420040480500a0341080d00a0040681501201408801012024048010120240480d3320302484d09a674ce80c12a134c284d13a1340cb560543681502a5740a8310f82943e83d02a0544a8150622540a86112a0541e8150c20541e89502a0d47683502a0d43e869b9ac26249652f21a4349b547a6d4407e60c40a8e92ba0541e81502a054188151d20541e8150fa0543683d02a0f40a8350aa0f40a83d0fb126e89b1db2194bc9b10d21951e865031b7 = true := by decide +kernel
theorem c96 : R 96 4 0x10020d400801002004008010020d40281102a0040080106a0040680500a0d4008110020040080100a1e40280502a004088010020340080502a004088050020140a8010922451490520a24448a0d3624e49c84d03224448ad2040688110220440881104a0441e81102204408811048334088110220f40883d0221141482d1127241e82518a2102889936a1a48c991102334408b0ec4220c908a1142282d08a1e42283d08a1142282c18a1143c8450fa1143e84507a1147684507a0b4c894520a415069b13224e48c8811222436f002004008010020040080102208400805062004088310ba0040082d002004008110020140e80502a00408801002004008210020140a801022004008050020140a801022084228210020440882102a0841a8280121351a99d1520a04e84d122134b084d03322 = true := by decide +kernel
theorem c100 : R 100 4 0x1042024288ad0120040280d00a0841482101208410801042014048090403640280101a024128050120240280101a014048210121d40280908a0040487501a0841a80d01a0140a80d002124280110a22a4268b10a21a4268cd09a135ab02217408811022044088490220d4088110220d40885d02204422811028314088450221740a8110620c44894520a4144889141a6c4c899109a0639b0020c400801002004008010620040882100201418801022004008010620b06a801022014188010220c42e801002004088010220c4448050020140a84419a00408801022004088050020c402815002044028490423b410835002124148d1052524268b10521a42684da1c008310020040080100200416801022034008310020040080101a0c400805062004088010020040083100a004028150020440080100a00402815002044028050020440880502a0042482801a3044c8191621943484d12206466819032e0 = true := by decide +kernel
theorem c104 : R 104 4 0x202418809012024048090121240481101202400809012024048310120440483101201400809012024088150e2024088090120042280101204404811012024028090420d42489128a41482891122834d89392724e49c84d09abf8201ba084288210a20842889104251476b910a2134b88512e20841885104a5c46e82106a144280e10a2084288910427f42884d042674288210a20941093d1aa0846a891042d446a99d042134288210a21846a8550a2514288910a20a42884d0a2144288250a20a42885528a5142884d122244288910a23b4c29850a23b42684d0a20942c8d90a2094768d90a2098d90121240480901202404809022114008090ea02404809092024048490120441080901202404809012114048110020b4048090120242280902200404801062024008150120c448a2920a4144889141a6c49c939122244268195fc048090920240480903a02404809012124048090120240484901202408809002024040d901202404809012024048090020040280104a7f61a9fd122134f89fd29a004349fd80a7f4fe84d0325c = true := by decide +kernel
theorem c108 : R 108 4 0x200400801062004088210620040283100204400801002004008310020441080100a0c400811002004008110020441887100a00402815088344008110020440081100a00402815002044028490422b410835002124140590524a4268b10526c4268cd8640483101202456809012024048ad0120041480102202404809062024088090620240280101202404811012044188710120240084500202408809022024048050120242280909200408811002024488910522a4488910521a4488912724e42681980c0480915a0240480901204424809012004008090121d404809012024088490ba0243a8090020b400879012024048110120240480100202404809012014048090121240081102200404891212244489911520b4348914524e6f484d032e080106200400801002004008310020441080100a004008010420c4300d50020141e80102200400801022004088311120140080508a00408801022004088310ba0140080502a004028490421d4008110220840089176a0a02a8911220a4348911224e49c84d0332d = true := by decide +kernel
theorem c112 : R 112 4 0x8010221f42e801022004008010020040081d0021f40287d0021f40081100204400811002044008110020440e84901a1e40287d02a0040082d0020040280100a1f40080100201400805002014008050021e40e801092cf59e84d1221348499d29a0d43484d13a1340cd0e0245680901202404809012044568b50120440487501200404809012020788441ea024088091da0241081d01202404811012044048090020b40e809022024088090120840482106a0c4108350120d4c2ad9412824c29854e21a4c29852724e426819864048090920240480901202408809012024048090103b40480902202404875012084108090120240480901202404809022024048110120240082101202404801012024c2ad9412824c29859732e53886930a6149c93909a0657f002004008010020040084905a3d400811042004028010220040082d002004008110020440281d00a0540080100200408801022084008050020040880102201400805002084248210920140a8150420d410b6db921351ab6d29a0a434b6d1230160284d03322 = true := by decide +kernel
theorem c116 : R 116 4 0x8301fa0c41483105a0c4168314321b4128dd0620a40c8e505a0b08082d0620b41882906a0a40c8310821641a8590621541a8290820d40c82d05a0a4148290da0b40c8550520a43694504a064128d9394008010b2004008010020140080508a004088010020b4008010020043e83100a0a40280505200408801002004008050020140a8010020040280100a0040280500a0540a80d0020d4148a1052324788990521a414a2904b7c4168196ac088710220442e8110220406c87d06a1f408889022044088ad1120441a8890220444481115a044149c90da11418815062164189e590a5a4549e53ca2f4349e5bda4644086a044088490ba0441a811022044088110920441a8110220442281102832408845022054088310624148289112224448a0d0d24e49c84d031b7 = true := by decide +kernel
theorem c120 : R 120 4 0x10020c4008010020040080100203400805062004088010020040080d06200402831002044008010020041880d0020140a8010220c42e8010020340080502a004088050920141a80505a0d4148851822640c8b10ca1a4269390323342684d75c00831002004008010020040080d00201418801022004008010020341880100a0c400811002004008010620340080502a004088310ba0040080d0020140a8010220841a84919a7446095531a6351ea3d19a4e40c81919a3357f0020c40080100200400801002084008050620040880100200400811022084188ac2120040283102a004008010020441888900a0040281508a1b400811002044008050020140a83512a004088050420140a8150420d400849052214148991e22c414869052240828cd05a066b30020c4008010b2004008010020040881501a184008050620a4008010020040683100201418801022004008010020c40280100a054228b50020440080100a004028150020440280500a0540a80d06a0042482910a0a44c8551620a4348291221846682d03322 = true := by decide +kernel
theorem c124 : R 124 4 0x4028050aa0140280d00a0340280d00a0442280500a0a40280501a0708880d00a1f41a80d00a0441a87100a0140680501a0140681500a0340280d00a0340280d00a0c4068350426345098d31a274aa98dbca136f48190322744eb2a0442e811022044088110920441a81102204424811022044228111120540884502205408831063508208c1183bd77aef1de3504488c1181b780506a0140280500a0140680501a0d40281101a0d40281100a0141080501a0d43c91100a0440280501a0142a80d08a0140880d02a0140880d00a034228050220340a8050220342480505a034188050620140881104a214608c10323843286509a2440c8cd1823067100a0d40280500a0140280d00a0341a8050220341a8050220140282100a0140884500a014068050aa0340a8050220340a8050220340280d02a0140880d02a0140880d0620141880d062014188cd3a23046098d31a8f51e8cd2720640c8c1182f6 = true := by decide +kernel
theorem c128 : R 128 4 0x100a0141a80500a0740680900a0140280506a0140680500a0341a80900a0440280423a0140280101200404801012074008090120240699909a1340c9b90822643286909a7f40c89d018524a300a0142a80500a0340280d00a0340281108a0140282900a0140681c232034128050fa0340281106a1c40280501a0140680501a0540280d00a0340280d00a0340283101a0d4108050220440c8a1032064209550ca1942684d0326341214175c0283500a0142a80500a014068050520140881500a0141080501a0d40280d06a0140880500a0340211501a0140681500a0440680501a0140681500a04406805062034188210ea334e88c12aa634c6a3d47a3349c81903233466b2a0140283500a0140e8090020140280500a0d40280d00a0140683501201408805008456e08050020240080900202400801012274e884d09a634dc89d13a784f089d80a0640c89d13a3b = true := by decide +kernel
theorem c132 : R 132 4 0x41080d00a084048210120140282101a15404821012014248050424f406805042154048090020240680d00a0841a809012004048090420041080901a1241080505a0040683104201418851422304608191c21943284d27214082b2a0141a80500a0140280501a1840280d04a0140880500a0840280d06a0140880d06a0140280501a0109080d08a0140880d00a0340280d08a0140880d00a034228050ea0340283100a044088cd19a304aa98d31a8f51e8cd27233466819032eb80500a0d40282101a0240280500a0141a80500a0341a80900a0440680500a01090dc100a0240480901202404809012014088010120244e89d09a134c69b913a274f09e113b0144e89d032064b900a0d4028050aa0140280501a0141480d04a0140880500a0840280d06a0140683500a0440280501a0108e80d00a0340a8050220340280d00a0340a8050220340282d01a0c41087500a044088254223044c8191621943484d1220646682429af6 = true := by decide +kernel
theorem c136 : R 136 4 0x404849012024048090120240480909202408821012024048090220441084901212404809012024088491120242280902212444801012024228090121140481109217400809002084008310420c4669d1182304c698d47a8f46693919a3340c81980c0282900a0141a80500a0141081d018484028790184740287900a1540280500a0849e80501a1540281101a1540281100a1540280d0aa0140880d0aa0140880d042034228050920340a805092034248211da084188050b0065089f53d24648c9b536a464f2c8a0140282100a0341a8050220341a8050220140280500a0340280d06a0140880d06a0140880500a0340282901a1140281101a0540281101a0140684500a0440681500a0440684900a1640683100a0c52ea5d0481940cde10ca194269397040281d06a0140e82103a0240e87903a0808c80900a0140280500a0140e80d06a0340287d03a0341a80d00a1f42881d012024008090120240080903a024048010120240e81d04a0040e83103a0800a84d09a064508412aa1943284d09ae0 = true := by decide +kernel
theorem c140 : R 140 4 0x8010020c4008010020240081101200400801002000928090020442881d00201418801002004048090420040080900204404801022014108050020240480100200400a654ca384709251c2e15c29250ca4944e84d2720640cafe02404809012024048090921d47a80902202404811042024048090ea024048090220240880908a0240081d012024048110120440480904202404811012044048090020241083503a0441082106a584e898d142e14aa9e13c2584b096180a0640cc06024248090122b4048090120240884501a02424809012024048090920240880d092024048090120242480908a024088490e200404809012024228090220040480100a00418805062334e88c12aa634c6a3d47a3349c8cd19a0640cb56024048ad0120240480901202408849002024048090ea024048090121e4248090120442485d0020141a8090120240480908a0240080901202404809002024008050020d40298d142634c689d2aa636f284dbd37c6f8819032bf = true := by decide +kernel
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
theorem c144 : R 144 4 0x10220442481106a17408811022044088490220d4088110221140887102a0442281102a044188311829746696131a6351ea3d19a4e40c818dbc048110f21740481101202404809012024048790920240e1110120240880902202408809022024088090220741a80d0fa02404875012024048790120040480901202404801012024048790020240083103a2744e89d13a6345089d13a784f089d13a0640cc8a0040887d0e200408801002004008010020141a80100a1f41a80100204400811002044008110020440081100a0d40087d00200416801002014008050fa0040080100a0040280100a0040280100a0044e9d1032064c68a113a274f09e113a4e40c81986400859002004008010020040885916a0040880500201416801002004001290284b4008110420740282d00200400801022004088050a23b402801002044008110420040280100a0d41880506a0841aa654ca304aa92524a4943292519a1349c8190330c = true := by decide +kernel
theorem c148 : R 148 4 0x102217408811022044088490220d4088110221209a81106a174888110221140888902a0442281102a254088310621b5928c12aa066ee8650ca134c8819031ee80506a0140280500a0140686100a0340281102a0341a82500a0141080501a0d40280d06a0140880500a0340213101a0140681500a0440680501a0140681500a0440680505a034188050220340a81504a844608990322c43286909a2440c8cd0320661900a0141a8050420240080501a0140280500a0d40280d00a01406835012014088050084c402805002024008090020240e80101209404801002034cc84d09a064dc8411321943484d3fa0644e819032728110e20440885d022044088490f04543c81111204408811092224088551120440888902215408845092054248310b233508c913d21348ca3d47a336f6881101f9 = true := by decide +kernel
theorem c152 : R 152 4 0x4028050420240080500a0140280900a014048010120740080900a044060290181740606d018294100d901848406130bac0280500a0140280501a094028050220540283500a0340280d00a0340a8050220140280d00a0340280d02a0140880d00a0340280d02a0140880d00a0c40681500a1244c9bd0820644c8a1382704a694d2ab1e44c89954c04809012024048090120240280901202404809022124388090120442485d002024048450120240484900202424801002044008210520b00e8581020b05082c1aa0b08485426a308010b200400801002004008490020b4108ed0020140a8010220b400801062004008010020840080502a00408801002004008050020140a801022004008210020140a801022014108290920141a82106a0b42e8550701f4508551321543485528a3b44e85509b2d = true := by decide +kernel
theorem c156 : R 156 4 0x20141a80500a1540280500a0340282901a0d41280d04a0140880500a0840280d06a0140880d06a0140280501a010a880d02a0140880d00a0340280d02a0140880d00a084188050220340282d04a214128990c22c4128681c22441281904a335ed0685041a82906a0a41a82506a364128191ba0946e8350ba0a41414d0520d41214904a0641a84104a0d42a8350c21543084106a0641283504a0a41286d052064128291d84e41481904a0a47e9720140283500a0140e80501a0340480500a0140283500a014068290120140880d00a0140215100a01400809002024008090020240e80d0720303880d3720344c80d0d2084fe80d0320344e9460140285500a0140680501a1e40281101a014028050520140280d0385140682500a0440682500a1f40280501a0140681500a0340280d00a0340280d00a0842c80501a01418825142094648f937a094ea0dd4520940c82513abf = true := by decide +kernel
theorem c160 : R 160 4 0x40484901202404809012024248750121d40481100a0242480901202424809022024048050920240480901211404811012024248010120242280902202404801012004188090220040082d10a3044c819162194348190321344881919ae080909202404829012024048090221140682501202424809012024048450120440080901202404809012114048110020240480901211404811002024008050020540283113226420819132284e09c129a5344c8992ab1e56901212404809012024048090120242480902203404809012024048090920240880d092024048090120242480908a0447a8090220340480901202422809022034048010620c40083100a0d41688505a264268b105a1a42689109a064268cd75c0283500a0140280500a0340280d06a0140880d06a0140880500a0840280d06a1e4068350f22540281100a014068050aa0340a8050220340a8050220340280d02a0140880d02a0140880d0620141680d0620141682510a3044c8e1162d55840e51223040c8c118338 = true := by decide +kernel
theorem c164 : R 164 4 0x2004008010020043e80100a004028150020040080100204402805052014008010020540680100a0041080500a0a40080d02a0041e0350782341e0b0168304300f50784b4350020040a8010120040880900200400821002004028290020240481d012024008110120740080502200400804072010308041120105680417a08078804251ee8010020240081101200400801012024028010020240081101200408805002014008090120040880903a0040281100200402031008214020910082a4020b90a03b4021250d408159022044088110221e408829022044088102aa2d43c8110504f408845022114088150220a40887d05a2c4ec8b11625e4bc8811022c448df6089d8 = true := by decide +kernel
theorem c168 : R 168 4 0x40885d0220440881102212408835022044088490220d42e89502204422811112054088450220540883105a1b4688c1baa38458b556103e4488c1a81d88110ba174088110220442481106a044088110920441a85d022044088450222240a81108a0440a8110620b436a751834e4708b16ab12074a0d1834b3b10020443e871002044008010020040080100a0d4008050fa0043e80102200408801022004088010220040880506a0043e8050fa0540080105a004008050020143e8010020040280100a0040280100a004028010680f40c819032284209550ca194269390322765b002004008010020040081105a2d40081100a00402831002004188010020440a8b50020441080100a004008010020440081100a0740280100204400811042004028010420c42489937a1040c899142704e08a9152534a69552aaca = true := by decide +kernel
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d4
def R := chunk book fu10d4 fu10d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d5 i = some t → ¬Possible full target t) : SafeN fu10d4 i n := chunkSafe later ok
end Lu10d4
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d4
theorem c0 : R 0 4 0x40280500a0140e82900a0341480510a0341480500a014028050520340280d07a0144280d00a0140280d00a034688053120340280d01a0140a94501a0f54280501a0f40288501a0743080d052214cf01202456809012024a2809012024048a50120e4068090120240480901202404839012294008090120240480901229404839002024049450120242294501a514028090720241c80d0a20041c80d05a0a438a2200400801002004008010fa0041c81d04a8e4028010020040080100204400aa5042004188050020040087d0020e400815042004028310020140080507a00424805072004188010920e4028012e40e8b11628a61c80d192034848c93b2074068091920740681d04a144648055b2b6406a290a20740e80d03a0746483903a0741281d1920740e81d049d8 = true := by decide +kernel
theorem c4 : R 4 4 0x809012024048110222d4048090220445a8090120140480902202404809022024048110020240480908a014008090121e40280100a034648c910a75442bb510a2143cd4905a0646101a84406a11423b050882119a07466df971ae3406b8d71a0040683101a034068cd01a0040688101a3362280d002034408cd8820140080d1023382680500a08440881bf37e4068cd19a0340283110203440a22034cc8093326669089d03a745329994ca084cc8a503a0341a8213326646aa2d2c22740280113a58402801042275fc805002275328214ca01410829042084110490422744e82100a0c410946245148510a22142880d0a28a6a2851a8a0344281d00223406a29122344c481d01a8a428c3d87a2151494500ab656c8514528a51481d0a20940e80d0a20740683d03a2144285110a0742881d0c267 = true := by decide +kernel
theorem c8 : R 8 4 0x40680d01a0240680d01a0340480d01202402809042084008012524a4649d910b73442c85422e3508a11018142bf01a0340680d0120340680d012034048090420240080d02a0840280d01a0340e9bd03a2c40e8690a35140e8cd03a84406880c5c0680d0a20340e82501a0741280d10a0741280d01a0340e80c0220740681d07a0344281d01a0740681d01a0746880d3120740681d01a1540e88501a1640e86101a0741e81d04a0741288528c0680d01a0341280d03a0340681d04a0e40683901a0741280d01a03008b452820141c83914a2941c821072004068150420140680d071ac = true := by decide +kernel
theorem c12 : R 12 4 0x20140a8050720141c80514a014528050720341c80506a034e883d01a0d41c8050720140285500a0140680501a7440280d00a0140280d00a0340280d00a0340280d00a0340280d00a0341a80501a0341a89d44404809012024048090f20240480d07a0240480901202404809022024048090120440480900a0440480900a4a5249d93b2214ea80801a2156ca114ca0140c7ba02404809012044048090f20240480d0120240483d01202404809002024048090121e40480d07a024048450120340280d01a0f464c7d1a2750000091a2b65c6a6507a064350120240480901202404809012044048090220240480901200404809012024088090120240481101202402811012024028c98fa0e522a8d3aa020028395b2665328050321a = true := by decide +kernel
theorem c16 : R 16 4 0x2024068791520346080101a0542680501a0a4549750a22a4068a9292854068a9152304068c10420146099d01a674028c101a13400ef91837f41084d0020042680d01a0a4268c109a034060412e4048a901a3840080d02a1340280d06a2a82880d3e20147099d3e22a4ba81d1522a50a8e11522a76680dd92134548051c203426801df2385a085109a0040084d01a0341a84d1c21340680c07a5c80102a0044280102a0044280110a004c480110a0041880c0220046880102a004008010020540080d02a00402815002204008150020340080502a004408010020140080502a00440805042014188011020144080c0a2a980102a0041c8010720045280114a0041c82104a0741c8050620e4008390020042c8010020051680100a004028010020040080100a004028010020041880500201400805042234028310020c40282009a7d = true := by decide +kernel
theorem c20 : R 20 4 0x101202404809012024048090120240480901202404811012024008093d26f76a8b1da3124548a93d27a4f49e93ea202eb012024048090120440490501202404a4d01205402f019120240480920a027008292d20240480949a1f44c8094ba0182c82901241404b5d01202404a4d0129340680901241404a0901a4140282901297404a4d01a0241480ddfa03526b820140280500a0140880520a1440280d00a0340282900a0140290500a5a41496901a0140687d00a3040294d052014828052ea0a4ba80d00a0344c80501a014069050a2824028c120a014268a90a2014068910a20a406b51532035950022640a899002554008010020040080101a004028810020440a86d00226400bad00226400a99002054aa955002264008010020040680100a05400881002004029f60aa0140a801102034028051020041281408a0341e814092ca = true := by decide +kernel
theorem c24 : R 24 4 0x20240480901202404809012024048090120240480901202408805012014068b11622c4589792f22c4f29192322c4589191018b8520d203434b6903ada40e9792f3b848480d00a1a48480d00a1a76f06501a01782f050cb2343481d01a0143480d0d20740e8e90d20740e8e8e140480901202404879012584048790124a40eeb5672024048090121e4048cd013114049290141840e809012024048cd012fe40492901417400809012584048550124a40484503a0340e83d03a5840e92903a095270120142280900a0140080502a024008210020140080900a114028010020240280908a0240080900a0840680500a0140a80d49238450b5561203454851412304608c10321a = true := by decide +kernel
theorem c28 : R 28 4 0x228402e060e20040285103206402805002014168a100a2c458b35142284dc8a166a064508a11c26e4dc8e1032014048290020140c8050041b5b08050020640680502a014108051c24d402819032678090f2024048090120243c80903212404849012044008090f2024048090120240c8090820240480d06a8e404809012114048190120240e8090f2024148090320240484503a0240e84101206400809394048450120240480901286422809092024048190f2004048450120240480901202404819012104028314720240480901202422809032034048790120240081528a034048090320243c801012004208090328880d0421340e81d0020340280d06a034588b11230e42699d00a424ce84d01a0140284d01a0140683500a134108051220342684d01a0341a80d019cd = true := by decide +kernel
theorem c32 : R 32 4 0x20240480906a024048090121e40480d0120240483d0120240480901a024048090120940480d08a014048450120040287d01a03450c7d2f25e4508a146a244508a1032064350120241e809012024228090120240480901202404825012024068090120240880901202404811012014008090022c4ec8b11425e4bc80802a2c4488e124a0640c812024048090120440480901202404809022024048110120240480901a024048090120440480901202408809002024048011431f4508a12f25e4508a146a244508a103206435012024048090120240480900a02404811012024048110120240880501202404815002054008790120241280102a0043c8050028d4649792f28d448a3546aac4508190321a = true := by decide +kernel
theorem c36 : R 36 4 0x80500a0140280500b2341080501a1a402b6906ada40680500a0141480591a0140681d01a1940286901a014028050420140686900a6c406805043234108050cb234068050421a41086901a0140686501a1a51101a1840680d01a0740681d47a0340e86901ada412b6903a0341081d03b8240681d0ca034d88253620740681d0a23b40e80d03a194069b103a03410a3de1203410865e120741081d0d28f40e81d03a1940e86949c0680d1d20340680d3c21a5b480d6d21440ee0903b8240686503a1943480d0d20740680e0ea0843286903a0840e80d0d2074349b101a6c40e80d3c34f432d3d0d27843286912c0480508a024028050020240080d00a0040080900a114028010020240280908a02402801002024028210020140280d48b6e450c016ca0345499d322685c284103204 = true := by decide +kernel
theorem c40 : R 40 4 0x100a0141e8050020140a80100a0840280501a0940280d00a0040081d0020740280d02a01402801002044028693aac25848652f20301086936219432865031ee80500a00402815002014028050020040680100a0540080502a0340280d00a0340280103a0140681500a01400801022014349d50ca5e434b65018074348690ca194328190d40680d0420040280d01a0340680101a0040681d00a0040681500a004348696131240e9790d21a4da9e10d21a4da880bac008010020040080101a004028010020040a8310da004008150625740280100a0040280502a0140081500a08412805002124028010ea1a4ea8652f21a4d88690d21943286503230 = true := by decide +kernel
theorem c44 : R 44 4 0x2024028450120140080900a04402809042024028090ea0240280103a0040480101a05404809002004008090120300680d1520300a80c042084c880c06a0140c7e60240480500202402811012014048010120140480d012024048010020240480101a05404809002004008090120300280d1420345480c03a144c880c0620140c7e6024028450120140280100a0540480504201400805012014228050180a400821012014048750120141080d00a01402815018004068a1018064289910180b3dd00a0140283500a0340280d07a0140680500a0140a80d01a0940680501a0141080d01a0940280d0081540e83d00a0340e80d01a1a4ea8652f00655a869362194328650321a = true := by decide +kernel
theorem c48 : R 48 4 0x10120440480901202404809012014048090120240880901202404809022014048090120040881100a0040a88502a554da869232644408191022c39b01202404845012024048090120240480901201404809012004048050120040480500241482c9525283434c95272464408911219680908a024048090120240480900a02404809012024228090121140080900a0240080900a004c894520a415069b13226448c88112224359012024048090120240484501200404845012024048090ea0240480100a0440480901202406025012024228090420240080908a1f0048a9142ad55a8a93222a4540390321a = true := by decide +kernel
theorem c52 : R 52 4 0x2355149fd002674068050a28a59e82167a144ce85103a0342882503aef51499d01a01514bbd01a01402e0dc1a8a70682187b0f41080d0020d40682106a033dd0120240480903a024048090120240480901202404809012004008050021e4f2d452d22a4f29e50021a4f2d4d3ca7948c880c5c008010020040080101a00402801002004008010220c42e805002014228010220040083100a0041880502a004028210520040881101a0042489176a24448829362244489913221340c91a024048090120240880901202404809012024028090120240480900a02404809002044088050020544c8152526d4d891992a204b0881161b7 = true := by decide +kernel
theorem c56 : R 56 4 0x40480901202408809012024048090120240480901202408809012044048090020840480901204404809022024008090122456c891122644c8a710d2644c89392721340c86a0078084d002004008010020c400a0d042004028c100204400801002ef400a0d0420c4008050620046080100200506801e220c7888050020140a8450da0046080141a005de8050020140a801182015068214e208460801092bf8211224142680104200460805123c34268a90422a4a480104230448d510435442699d00a0040680904a3048289100a1340280101a3040290520a1344889100a2444882130a6146084d09a034008491820846080d0021256904235448945042e44268510a2004068510c201448b510421341082100a244f28213ca1348c80d012094029451220142680d00a014a294509a24448891042614c282109a134068010920341083501a72 = true := by decide +kernel
theorem c60 : R 60 4 0x2004008590020040080100a004028450021040080105a00400801002ae41880505201402829002104008010020040280100a10400801002014008050020140280502aa140680106a3b80106200400801002004008910024141080100a3040081100200400891003c341084d2920141880118200400801122006a8831aa20140080502a11022801182004828011220140080502a0046080520a0844882118200424afe024048090120243c8090121140480101202404809012044048090021f4028090121140480901a024048290120340e80d01211448ad9122245389b13226449c93909a064350120242280901202408809012024048090120a40480d03a024048090120240481101202408809002024048915b2825048911229c4d89913224e49c84d031ee = true := by decide +kernel
theorem c64 : R 64 4 0x40083100200400801002004008210020140c801022004008010027b4968210622a4a480100a06454801002004009690625a40280100a06422881002104009050020140080502a0d44a8010320141080526a414108190021257f012024048090120240480900a00404809012024088310e20240480108a00408809022024048090620141a8010120240880502a0540080108a0a44294946a0a4349491225245482d0324682119c1e41080103201708c090422a4548cd042004548a90322a4b48212d233622805002064048810837f466c4100a004068210c20646682100a0849adfd0320840c80d19a3340682105206402819394008310020042c80100200400801432054068610020140c8290020040080101a0c4008050620040c8010020040083100a0040281908a204008810020040280100a0540081900a0140281528a0340c80109288 = true := by decide +kernel
theorem c68 : R 68 4 0x40280503a0340480500a0140280900a014048010120740080901202406b8d3ea7a48c8b136a1a48c9e510233406050bac0280d01a0740e85103a0740e81d04a0040e809012134268197aa104a68650d21342681913a080264fa0140281d0120040280500a0140480500a02400809002004048cd423244f484d2328f51e8cdbda204408cd1995f80501a0140e81d0a20740e81d03a0040e89d09a6345089d13a784f089d13a0640c89d1391d = true := by decide +kernel
end Lu10d4
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d4
theorem c72 : R 72 4 0x4008010020040087d0020140080502a004008010020040880500a0a4028010020040a80d0020140082100a0140a80100a05406a654ca494509250c80b45484d2720640c86a0040081500202400811012004008010420040080502a0040480903a024048010220240e80100202400a654ca3046092524a4943280406a1349c819031e38010020240081101200400801012024028010020240081101200408805002014008090120040880903a0040080900299532925142e15c29250ca0101884d2720640c83e0140282101a0240280500a0240280500a0240480901202402811002024048cd19a7d4f49192328f4f08cda9a334668811018b = true := by decide +kernel
theorem c76 : R 76 4 0x1012044048090120240480901201404809012024088110121e4048090120240480101204400809002014588c91622c4bc97910220458891beb7739b0021640080100200400801092004168211da00402819002064168010020c4008010020041080100a064008410020040080100a00402841002064008010420040281500206402821522d84028190420d41685d49c04809012024048090120240280901202404809022124388090120442485d00202404845012024048490020b404801062004008150020b6a48191421943284d3220b4548190323080500a0840480100a0340280500a0140480500a0240080903a0040487d0120040080d4227d4f49191626d4349193ca20466881101a1 = true := by decide +kernel
theorem c80 : R 80 4 0x100a0d4028050aa0140280501a0141480d0320940682500a044028050420140683500a0640683500a0140280d0081440681900a2040680501a0140681500a064068050420c40281901a014169720140283500a0140e81901a0340480500a0140283500a014068290320140c80d00a0140205140a5040c841082064008190020640e6860140e8215420340685103a0740081d03a07412821192085ea85129a0843482167a0840c8211393380500a1540280501a0140687900a1040680500a0141480500a0340e04d01a0940284101a0940287d00a0140680501a1040280d00a0340280d00a034028210b20140680506225 = true := by decide +kernel
theorem c84 : R 84 3 0x404809012044088090120140880901202404809012024028090120240480900202400809002004588b1162764bc97910220458891bea6336f0120440480901202404809012014048090120240481100a044048090120440480900202404809022004048010028e5528b1144204348140928e4c907d139ee80500a0740280d01a0240280500a0240280500a024008090020240e80d10a034f480d162034348213ca0344080d19975 = true := by decide +kernel
end Lu10d4
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d5
def R := chunk book fu10d5 fu10d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu10d6 i = some t → ¬Possible full target t) : SafeN fu10d5 i n := chunkSafe later ok
end Lu10d5
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d5
theorem c0 : R 0 4 0x80901202404809012044048850120240287d01202442aa510a02468f1564a2140488510ac95928850020140857e024048090138540480901202552805012024048090120200080900202404b250120240480500202404d4900a006a48010021e32d0120270a8a5072024048090120240483901229404801012294048a5072c941c8090720e592b2507200402810afc04809012345528090120243e8d10126278a809012024048110120240287d012024688091a2344048d101a3440080d07980 = true := by decide +kernel
theorem c4 : R 4 4 0x1002ad4068696b2035acab501aec43286903aad400ab50d2ad4d8ab556a034008690ca1a43480101a19576868afc0080d0faad4068696b2035acab501a084329b1042ad40680105aad55a805018024068690ca1a43480d0d203432aed0d1808a10122884680916330404cc115228451089012284510850322a4048a12f20270c8b10122c6f08051622c4049791617580d01a0340688501a0340688501a214c482110a004068150420140680d108f1 = true := by decide +kernel
theorem c8 : R 8 4 0x40480508a2a402925e3a0178e8a900a08492b851520240284524a0378c8190422a40280908a2a4029250324940c8050318080500a0140081d00a0040480500a034c480d1420345482192a0378c8050d0f180d01a0340e80101a0340681c0022a4508a93222a45480c00a0300436e0040687d56a03434b5901ad6410ab501a00416ab50caad55a80d03a194348010d21943486900203432aed0d15f = true := by decide +kernel
theorem c12 : R 12 4 0x4048a900a064048050222a4029f10321045497501a2a454a150322a40c8a90020340a8190124d40c819012022bf012014228a900a0640080502a2a4028210321045497500a5d40280c00a064108a900a2a4a4a1500a4d40c81900a0140a6020240284515201466d2d00bc84548090422a40280908a2a4668a903a3344e8cd01a3384a80919a0646681900a062d50122a40289da5a017908a900a7c44e89d152024068a90122a44e8a92c22a44e80d13c2440489d0322740c8050316a = true := by decide +kernel
theorem c16 : R 16 4 0x40281d042a840680d0a28b40e80103a0740e8244cc04811012024048090120240480501202404809012a64048110120144094d0120240480900a0f4048090120040088100a0031701204404809012024048090120140480901202404809102a240480901202402809012024009f578201400552024028451520140c80900a044549750422a4028a92928540c8a903a0642080101a0540c80926a0640c8090115f = true := by decide +kernel
theorem c20 : R 20 2 0x8010020040481d0020040086a13ad64bc80400a0100486a132d65ac36e0140281d1020340680900a0140288100a0140288100220400881038db = true := by decide +kernel
end Lu10d5
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d6
def R := chunk book fu10d6 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), (fun _ => none) i = some t → ¬Possible full target t) : SafeN fu10d6 i n := chunkSafe later ok
end Lu10d6
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d6
theorem c0 : R 0 3 0x20140280503a1a402aed2ea014021b60149080500207402aa963a484021b785404b2564a0259280500057 = true := by decide +kernel
end Lu10d6
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0 noNext)
end Lu10d6
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0 Lu10d6.safe) (appendSafe (cs c4 Lu10d6.safe) (cs c8 Lu10d6.safe))) (appendSafe (cs c12 Lu10d6.safe) (appendSafe (cs c16 Lu10d6.safe) (cs c20 Lu10d6.safe))))
end Lu10d5
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu10d5.safe) (cs c4 Lu10d5.safe)) (appendSafe (cs c8 Lu10d5.safe) (appendSafe (cs c12 Lu10d5.safe) (cs c16 Lu10d5.safe)))) (appendSafe (appendSafe (cs c20 Lu10d5.safe) (appendSafe (cs c24 Lu10d5.safe) (cs c28 Lu10d5.safe))) (appendSafe (cs c32 Lu10d5.safe) (appendSafe (cs c36 Lu10d5.safe) (cs c40 Lu10d5.safe))))) (appendSafe (appendSafe (appendSafe (cs c44 Lu10d5.safe) (cs c48 Lu10d5.safe)) (appendSafe (cs c52 Lu10d5.safe) (appendSafe (cs c56 Lu10d5.safe) (cs c60 Lu10d5.safe)))) (appendSafe (appendSafe (cs c64 Lu10d5.safe) (appendSafe (cs c68 Lu10d5.safe) (cs c72 Lu10d5.safe))) (appendSafe (cs c76 Lu10d5.safe) (appendSafe (cs c80 Lu10d5.safe) (cs c84 Lu10d5.safe))))))
end Lu10d4
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu10d4.safe) (cs c4 Lu10d4.safe)) (appendSafe (cs c8 Lu10d4.safe) (appendSafe (cs c12 Lu10d4.safe) (cs c16 Lu10d4.safe)))) (appendSafe (appendSafe (cs c20 Lu10d4.safe) (cs c24 Lu10d4.safe)) (appendSafe (cs c28 Lu10d4.safe) (appendSafe (cs c32 Lu10d4.safe) (cs c36 Lu10d4.safe))))) (appendSafe (appendSafe (appendSafe (cs c40 Lu10d4.safe) (cs c44 Lu10d4.safe)) (appendSafe (cs c48 Lu10d4.safe) (appendSafe (cs c52 Lu10d4.safe) (cs c56 Lu10d4.safe)))) (appendSafe (appendSafe (cs c60 Lu10d4.safe) (appendSafe (cs c64 Lu10d4.safe) (cs c68 Lu10d4.safe))) (appendSafe (cs c72 Lu10d4.safe) (appendSafe (cs c76 Lu10d4.safe) (cs c80 Lu10d4.safe)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c84 Lu10d4.safe) (cs c88 Lu10d4.safe)) (appendSafe (cs c92 Lu10d4.safe) (appendSafe (cs c96 Lu10d4.safe) (cs c100 Lu10d4.safe)))) (appendSafe (appendSafe (cs c104 Lu10d4.safe) (appendSafe (cs c108 Lu10d4.safe) (cs c112 Lu10d4.safe))) (appendSafe (cs c116 Lu10d4.safe) (appendSafe (cs c120 Lu10d4.safe) (cs c124 Lu10d4.safe))))) (appendSafe (appendSafe (appendSafe (cs c128 Lu10d4.safe) (cs c132 Lu10d4.safe)) (appendSafe (cs c136 Lu10d4.safe) (appendSafe (cs c140 Lu10d4.safe) (cs c144 Lu10d4.safe)))) (appendSafe (appendSafe (cs c148 Lu10d4.safe) (appendSafe (cs c152 Lu10d4.safe) (cs c156 Lu10d4.safe))) (appendSafe (cs c160 Lu10d4.safe) (appendSafe (cs c164 Lu10d4.safe) (cs c168 Lu10d4.safe)))))))
end Lu10d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu10d3.safe) (appendSafe (cs c4 Lu10d3.safe) (cs c8 Lu10d3.safe))) (appendSafe (appendSafe (cs c12 Lu10d3.safe) (cs c16 Lu10d3.safe)) (appendSafe (cs c20 Lu10d3.safe) (cs c24 Lu10d3.safe)))) (appendSafe (appendSafe (appendSafe (cs c28 Lu10d3.safe) (cs c32 Lu10d3.safe)) (appendSafe (cs c36 Lu10d3.safe) (cs c40 Lu10d3.safe))) (appendSafe (appendSafe (cs c44 Lu10d3.safe) (cs c48 Lu10d3.safe)) (appendSafe (cs c52 Lu10d3.safe) (cs c56 Lu10d3.safe))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c60 Lu10d3.safe) (cs c64 Lu10d3.safe)) (appendSafe (cs c68 Lu10d3.safe) (cs c72 Lu10d3.safe))) (appendSafe (appendSafe (cs c76 Lu10d3.safe) (cs c80 Lu10d3.safe)) (appendSafe (cs c84 Lu10d3.safe) (cs c88 Lu10d3.safe)))) (appendSafe (appendSafe (appendSafe (cs c92 Lu10d3.safe) (cs c96 Lu10d3.safe)) (appendSafe (cs c100 Lu10d3.safe) (cs c104 Lu10d3.safe))) (appendSafe (appendSafe (cs c108 Lu10d3.safe) (cs c112 Lu10d3.safe)) (appendSafe (cs c116 Lu10d3.safe) (cs c120 Lu10d3.safe))))))
end Lu10d2
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0 Lu10d2.safe) (cs c4 Lu10d2.safe)) (appendSafe (cs c8 Lu10d2.safe) (appendSafe (cs c12 Lu10d2.safe) (cs c16 Lu10d2.safe))))
end Lu10d1
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu10d0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu10d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0 Lu10d1.safe)
end Lu10d0
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d0
def R := chunk book fu11d0 fu11d1 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d1 i = some t → ¬Possible full target t) : SafeN fu11d0 i n := chunkSafe later ok
end Lu11d0
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d0
theorem c0 : R 0 1 0x220640681801405c0381600805406014034f261480602600c090090200140780201d0a1e4bac0160040400041c8191421044c8650d213448819139d3 = true := by decide +kernel
end Lu11d0
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d1
def R := chunk book fu11d1 fu11d2 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d2 i = some t → ¬Possible full target t) : SafeN fu11d1 i n := chunkSafe later ok
end Lu11d1
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d1
theorem c0 : R 0 4 0x10da1b53e86d12a1b06a86c1a21b4620cd0da4544a0e41da254369581c30c636c714fa9f570a7d6402953e8c58529f4be0e99325644a8c5752314988952a03c64cb201ba314980d83b80541c8191421044c8650d2134488192c20640cb82d44a8bd12a2f44a0ac1782a05c9653f22548a8bd4483045e895462895900a544a59614a244f22f45ea2185a8c53e97d3f288518965752594988bd2fa7e18eb20162594fca303a00441c819142104aa8650d21344881913a0640cb46246ca301323946c08412a3746c8dd3f23648ab7d932ea04809d7523651808d6430c46e9318609d518a314628c590a311ba7e51897d4628c46e8e51ba4c47297d74ae05c000d072064508411321943484d1220644e819032bbb81649883808a0e4988a53f22949883805a0e498070038064988380801b03a9f92600a0340140cab340c0610800e02a0240a004026acd0801240cc2d3f2b301eacc0127e40c00c06ab3002031032b340c02029a99 = true := by decide +kernel
theorem c4 : R 4 4 0x1a033a5b0c896d3525b4b691555a3708e96c3186b0d89a92da6a0d49a95586914e0d51b0624d21543323757e1952f82b4d29a93526a5569a92a2434720851ca374fc8e43c80b41c8191421044c8650d21344807c1020644eaf23d47a16d1ea4447a9a91ea965568f52284647a9102e05d4888f598b46638959a3aaf55eabd98a96556abd2fb2d64ca3157a96488a5955a444a8cb59325655ea3174a56498ba57000a41c8191421044c8650d2134488190320644eb56714889c5222714881542c29a57e911228450ae9c5788594e291157af1534aad788a157e2c55c2f14e29c557a5f57ea2185aaf534abd4d2bf4e297d5f8c8510abd460565109f94f873012839032284208990ca1a4268910821040c89d704c46c1291b23946c8dc23a3646c9152604909e1411ca3608c1381a2360640cc268a00909a42284b0549a41427e4d297d1ba3946e8e51ba4c47297d1ba390a28dd3f2390f401c032064508411321943484d1220644e819032bc = true := by decide +kernel
theorem c8 : R 8 4 0x44a2245c88917087444915172224728891ca2245c88845a7756a8895aa43444ad55788a5d48fd1725f45c97d1722e4beabd172ea45cabc2a22e4a88e56fa2e4729312623948603d07206450841132194328650ca134488197f2c88710e22e43887122a9e4d48711ca1c444888432224388892a21c48a9113ba2547e8b9172224a88b92fa7145c8bd17244444895172445568892a2254988b8442394869f914a06450841132194349f80f21344881913aa98b91122e4448b91122e4a8889228624441211122e44420d1722245c951110aa55e9dd4fa7745ca614c27145c8bd1727145c8bd1727157e8b92fa2f4988b92fa8c0f603907206450841132194348410821344881913aa9fe8fc3ea3f4868fd21a540f0f291fa454728fd1c85147e1f0408824868fc3a87647e9157488006e8fc3daba0e297c393ca574a602b07e058ae921a5448695174a4347290d74ae05c0035072064508411321943484d09a134c281924add = true := by decide +kernel
theorem c12 : R 12 4 0x9445c8b84922248a8b91122e4441984a84b4449dd7a22256a9dd110b44ee88998a7753e9dd1725445ca614603145ca611722e55e97d5fa8c45cbc51722f45ca303f01441c819142134268415321943484d6a20644ea9e411122e11c88922a2e4448b9112694449a5112775e88895aa774442cd5d22255e9dd4fa5645c9511725f55e1691729845c8b957a2e53e97d3f27145c9a51728c57404d072064508410821044c8650d2134488192c2a78b8462224449152a22e4441911104a4448b91108d45cad53b8af45c8882da7753e9dd1722e4e28b917a2e45c9511725f4e2afd5789345e9f91708f4e28b917a2e5181f408a0e40c8a1082264208410ca1a426891032275690e21c45c871112b54389151121c0c687024a1c4ee97d2fa224389113ba254ee8b9172714ee8bd3ba224a88714c2445569dc48a256149dd85a44444895172ea0f8041072064508411320640c8650d21344881913a9e = true := by decide +kernel
theorem c16 : R 16 4 0xa414a28c5122e48a2651727745c9dd1706a152138542774be9dd5aa771089519327748a0f41f27748a9dd3b8b91643193ba77662d198e0384ee9dd3baf14eea253baf1662a2445023100069072134268193721044c8650d2134fe81913ae99c84fa7248a25d172774e48fd392364e48d9392774be9c95aa3f4a89c95ab470bc9c922a774ee2e11fa7268e9dd8631b6389dd2b2f14eea252b23647e8d91fb0c47e0650720640c81966a1044c8650d21344881913aa985d22a9845c2310ba1c42e1a033a1709885c4da1c1342dd0e21747a2650d897438ad5110b615c2f10e25442e9151eaab1302990d83312cc6d1722e4e22501689047a8710d8890441fc0b81640c8a1032064208990ca1a426891032275c11722245c97d1124545c889172224d288934a224eebd1112b545c8885aa2e4be88957a7753e95938abf45ca6117a7e45c97d172985309c51722f45c9c51725f45e8b92fa8c574055072064508650ca105d6865e5a1344881913aca = true := by decide +kernel
theorem c20 : R 20 4 0x10baf442e9151125f42e9152d86e42e9151b2df42e9150ba1744485d0e24553c96d0ba3642e8710e0c243885d1ea2e4369c91122248888912a2247a8710da2246c8fd0ca194988390324242094d0ca19426891032275530b89c42e9151125f42e9150e25442e9151b05242e9150ba1744485d0e2174b691555a3642e9150e0b01828710ba3d15286d392224441604a82f4448f50e21b4440951fa134269300e20648484129a1943484d41a0644ead2175e885d22a224be85d22a1c4a885d22a5b0da85d22a1713685d1121743885d2da1748a8d922a4c4388706021c42e8f45421b4e4889110574440b91123d43886d1123647e9300024c41c8191421044c8650d2134c88195a2bf870568ac1568712289a45c88846a1c1868890e06b16013d0e2224be8715a85f0c08715a83f08410021a1c56a9dd2fa5f4ee8702e2771640e53ba221068885aaf10b28885a28906088859af1444a251102410206d07238470819162104d08650d21344881913b2d = true := by decide +kernel
theorem c24 : R 24 3 0x1762e8628b71882186106c1821406008517e1845f0410882f52fa5f0ba2e46303b170afd2fa7e11609c4101d4428c1132064588650d213448819199d68892fa1748a8712a21748a96c3821748a8d96fa1748a85d22a9844485d0e2174b685d1b2174388b86221c42e8f51721b45c8891124445c8951123d43886d1123647e8e11c24c41c8191c21044c8650d21344881913aa985d7a21748a8712a21748a96c37a1748a8d96fa1748a85d0ba2248a9510e2174b685d1b21743887061a1c42e8f51721b4e4889112444448951123d43886d1102647e9a13424c452819142104aa8650d2134c881913aa9 = true := by decide +kernel
end Lu11d1
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d2
def R := chunk book fu11d2 fu11d3 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d3 i = some t → ¬Possible full target t) : SafeN fu11d2 i n := chunkSafe later ok
end Lu11d2
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d2
theorem c0 : R 0 4 0x1048114128391e20e42a8a50c2294128391e20e42a04d11aa741283911a5941c83904a1b46e9310c21502886104a3c02488d04a2346282430a2340c8250823c4788f11e22347888d2ca3c45e8f90823c40c8f11e22343088d18a1845e88d1ba1840c971582ca47c0151e20644681911a3744681918a064468dd2c8a97bb0da1b45e86d12a4c436e1d21a1b46e86d0da0670e8951280e44a86d2b2894628d918a0643684117a2f5108bd2ca2f46284117a064ac89518a2f46e8e518a4c48681918a0646e4151dc360290da2f4368950da4349886d2623700e86d0da064988940600d44a86d2b00b4628d918a0643684117a2f0100240322f46284117a064ac89518a2f46293112a0600a8e518a0646e411261b24cf0d8024368bd0da2543690d0da4c46e89d59a1b4368192622544a01112a1b4ac00d18a364628190da1045e8bc00a2f0008bd18a1045e8192b2254628bd18a4c44a8191ba3946293121a0646e44913a72 = true := by decide +kernel
theorem c4 : R 4 4 0x10482e4128dd0c02b4128dd0c2b84128dd11aa74128dd04a1b46eaad0c21806c86104a2306688d04a234628243222340c8250823e41291d1f22341288d2ca0945e88d0820940c88d0c22343088d18a1845e88d1ba1840c88d0c2394469650c2434468dd0c20644681918a064468dd11a3746e449cdd40d01aab846e0a01902046e0780f83141ca9c1802959009c16818590059072c8452a9c162a7570a9d5c2a7452ae1072a7570a9d5c03754e8395c04a54e01d5c2a7566a9c71aa71c683926c1e8c507a0e41e83907a2941e8a507a0e42a83907a3144608107a0e4748c5b781f41e86d0720e41e83d2ca0f41e8350520954ac0d1d20641e84107a0f48e83d1181741e8e918a0f45e8c52623a42083d0320d41e8e907a3a46283d12a314988e918a0f40c88d0c23a46285424a3a4628550323a40c88c5823a40c8c50323a4628c45bc1483c0ca0f41c83d0720f45283d14a0f41c8f10721503488c0c20941c8e92ca0e41c83d0da2945283d0781b41e83d11a0f44605d07a3a46283c3123a40c83d0820f41e83534a3c47cb0d5e23a42083d0320d4788e90c23a46283d17a590ee8e92ca0f40c88d1f23a4b28f02423e00c8f10322340c88c5523a40c8c50323a4b296457409 = true := by decide +kernel
theorem c8 : R 8 4 0x82c2220b41c8610720b45285914a0b41c82d0da434a888d53a0b41c8590b04542c82d0b20b42c95905a1b42a8250aa064168412020948082d11a884168bd1e20942a84104a0642c8590b25642c8950aa1842a90d0b2064788610aa434629310b2064469650c23942c81921a0642a81911a377210fa5643e8390fa0e43e8a50fa2943e8390b20e43e9590625641c8390fa1b4ac9311182843e8390fa1f51087d0fa0b50294106a0941a8190fa1043e87d2021f4189590fa2f4ac93111a1f41a8410fa0641887d0625643e8952b24c41a87d06a5643e8191e21841a9590b20641a8c50c23941a81918a064188412b21041a819119078130fb6b43e8390fa0e43e8a50fa2943e8392020e42c0f50628841c8390fa1b5109312382742c8390fa1f07c87d0fa4043e8312b21f0caa203724743e8350321f42087d0fa404f692d06a694808350821f40c8312020c51087d17a880f08352020d51087d0323c47c8f00424040c8352ca3e472835082314208310328840c8f10324720d052090728250721841c82514a184528250722341c8251ba2346ea9c17a2354e8250da0e41c8610c03b4308251183a4468c504a2544682511a3741243d1f20948e8f923a594128bd11a094468dd0490b44686111a314308bd11a184468dd0c2394b80550c2254468611ca2346e8611ca2346e8c52639b = true := by decide +kernel
theorem c12 : R 12 4 0x2050a48150720541c81514a0545ea2428a05436839072054528150721841c81517a185708150720540a89502a2540a89502a0544a87c29a0f41483d0320542081517a0545e81502a2f4808150c20541e84102a064800f102a2541e8bd18a4c40a81917a064308dd02a186aae2107a2f40a8190c21541e8bd0aa0641e8190c2397fd02a8940a83902a0e40a8a502a2940a83902a2541c83902a1b552aa52020e40a8bd1f02940a83902a0544a81502a0544a81512a1f40a83d02a0f40c81508205664b1d0fa0541e81507a1040a8190fa0541e81507a2f40a8190fa8840a8bd07a3140a8bd07a1046284102a0644a8191e23c41e8bd2020641e8191f1087bb0504c4148390aa0e4148a50aa294148390aa2553e9f90521b41c8390c20e4148e50c2395700dd0520e42a13827a1541485512a0a43686026a184148610320a4208f10523c45e965a2a0a4368f825a3e4148610820a40c85512a1544a9710aa1842a8611ca1540c8611ca314988550322540c971582ca4308e50aa064308190c2394726ce0fc1611905a0e42a83905a2942c8a505a0e42c90d0720e42c83905a1b4869310c2b84168390b21608e85905a164ac82d0da164168550521540c82d082404149014420b43690105a3c4148550820a40c8592b21644a8590b21542a85521a1640c8611ba1644a8f10aa154868c52621540c8611cb90 = true := by decide +kernel
theorem c16 : R 16 4 0x40a15502a0e40a8bd4485440a86d0720e40a83902a2940a8a502a0e41283902a2f412b2102a0e40a86d02a2540a81512a0540a87d02a0f40a83d0320542081512a0545e9002020543683d082314208150322f40c81502a4040a8f961abc41e84102a0643e81507a0541e8bd02a0647882907a2f41481907a064129a5eec0aa2502a0e40a8bd0720e40a83902a1b4528a502a2940a83904a0e40a8bd0482c40a83902a2540a89502a0544a81502a1f40a83d02a0f40c81532a0544a81517a4007e8150da0903881517a0540a87d02a0f40a83d792315e487d02a0f40a83d17a0540c8f10520f45e8290320f40c82485b9081544a0541c8150daa955281516a0541c8610720545e86015a0541c81502a2540a8950286c40a8150fa0541e81507a0640a84102a0543e81507a0541e84118a1040a81902a2540a8bd0fa8840a15d07a5940a8bd02a0645e8190fa0541e81507a2f40a8191e21541e8bd0aa0641e8190c10a72102a2540a83902a0e40a8a502a2541c83902a1b4528a502a2940a8390b20e40a8950c02a40a83902a2551c81502a1f40a83d02a0f40c8150820540a87d02a0f40a83d0820540c81512a0543687d2b2050ac83d18a054d283d0323140c81532a254ca87d02a0f40a83d12a0540c8610aa0f44a8590320f40c86084bd2 = true := by decide +kernel
theorem c20 : R 20 4 0x40a86d0da8740aa2502a1b40a89502a1b41611102a1b4120b902a1b40a81517a0540a87d02a0f40a83d0326b40c8150820544a81512a2549881512a0543687d2b20c0d283d18a0d46c8150821b42081502a1f40a83d02a0f4208150321f40a83d02a0f4368150320941483d0da0b40c83d0320921ce9a250be1c512a1b4ac1791885c462acd0da1044a8391787045288512a294368392b20e0ba1a11881f0b68390da1041ca2544b6b0b00642aa31420a252b22546214918a250221311880a08c8c41c90d4e502a8940a83902a2f45ab0102a1b41c83902a0e40a8a502a2940a83904a0e40a8bd04ac840a83902a1b40a89502a0544a81517a0543e81507a0541e81902a1043ea2102a1b41e96502a2f41e8bd18a4c40a81917a0640acc963a1f40a83d02a0f4208150321f40a8bd07a0545e83d17a0540c8f10520f45e8290320f40c82534bfe8142c20541c8150da0e41c8150da294528150720545281514a0541c82d072050b28f816a0541c8150da0544a81502a2540a8150fa0541e81507a0640a84102a2540a86d1e01d40a86d07a2f46293102a0643681902a054809ed25a3c40a83d0820540c87d02a0f40a83d17a0540c8f025a0f01282d0320f40c8f8863dd = true := by decide +kernel
theorem c24 : R 24 4 0x40a8951286b40a86d0720e40a17d02a0e40a8950720e40a86d14a2140a8a502a0e42c8390286d4300d102a0e40a8bd02a2542c10902a254308941182540a89507a2546293102a0644a81902a2551c81502a1f40a1bd07a0541e81902a1040a89502a2543e0f902a2541e06d02a2541e84118a1040a81912a0643e81507a0541e89502a0642a1390780c42c81907a0643044646c0a86c3386640a86d0720e40a17902a0e40a83902a2940a8a502a0e4168390606a0660c90620e40a8bd02a2540a14112a4c40a86c1082240a86d0780f46293102a0643681902a050e61bc3b20540a82d40a5041481507a0640a84102a0543e81507a0541e84102a0643e82d0785341ea2502a060241350500b4168190520607444204c0a8951b06340a86d0720e40a17102a0e40a83902a2940a8a502a0e41283906a364128dd06a0e40a8bd02a2540a89502a2547610502a1b41e81918a0640a84112a1040a8143920540a82502a0954ac0d07a0640a84102a0543e81507a0541e84102a0643e82907a0a41e8d902a0641282904a3641481904a064128d9eec0a86d0d85a40a86d02a1b41c83902a0e40a8a502a2940a83905a0e40a86d0483040a83902a2540a89502a2540a86d0fa5640a86d07a3140a89502a0545e81502a1f40a83d02a0f4ca9ad32a0540a87d02a0f40a83d082054ca87d02a0f40a83d0da054208250520f43682d0820f42082487b90 = true := by decide +kernel
theorem c28 : R 28 4 0x20b12682d0c20b42c82d05a864ac88d53a0b42a8194fa0642c8584a21641685905a1648682c4e2154128550320b42090104a4041688d1ba0b1308f104a154208250321642c85921a164868550c2154868590323c43085521a6a49888d1ba1847288d0322346ecb61b4368bd0da25436f31c3a434368dd0da3140ca8d12a251088950da565128c51b23140c86d0822f45ea2117a5945e9650821b40c95912a3145e8c52627546e8e518a4c44a8192ca064acaad2e4361d10da3445e1c512a2144a8850da6208a8851287506c0d50da3444a86c21a1b0480990da3102086d0322f436a20398764b21c92ca0645e881442254b28951880e44a8180a04f4b203423a064628181d9145270d86043683917a0e4368a512a294368391b83843683918a4c41c8943687544a86d2b06a4628d918a1b45e8bc1e8590348bd18a2f4ac89518a2f46289409a3946293121a4c4628dc89a46 = true := by decide +kernel
theorem c32 : R 32 4 0x80105a1648680105a0040080100200400801002034008052020043c9014d20042c80105a0048085921a0041680d04a0049e80100240416299002004009010b20340080506200408801002004008050020140a8010220040080d0020140a801302084809000920e42684d0326e4208990ca1a4269fd0322740c819e940083506a0042c801002004009010020340083500a0540081106a174008010aa004008010020340080502a004088010520041682d1b20041480106a0041280105a0341280506a0140a8250da004088350e2004008010020140080502a004088010020340080502a00408821062124120450322840c8190822643286909a2440c89d0320683f002404008010020040080105a1640e91d00201412801092164b68010020b400801002004008250024040e80100a0b4004c1002004008010021640085900a004028250022b400859002004128010b20740080505a004148510521d40282501a1542a8fd00a094128950021d42c96d1e20e40c8a10822643286909a244782390322740c81a0fcd89a47e25d1fa4347e90d1fa864988dc48a3f4728184489613c27d21a3f486274482361108191fa1012a9a44909911e9a443a104d281921a434728e51ca4c4868184723947293128a3740c8dc8aa70 = true := by decide +kernel
theorem c36 : R 36 4 0x20c14a8310aa0c41683105a0c4128310521b41885d1ca5441683105a0c4128e50620a4728310ba1541882d200a64308550521b42a8b91c9a241682d04a0b41486d05a1c4b890d218144428c1132064588650d21344881919a0640cb560041a80105a0042c80106a0042c80105a0341280105a0140a82512a0040882d0ba0040080105a0c4008010020040680100a0540081105a17400801062004008010020340080502a00408801002004008050020140a8010220040080d0020140a801022084168493426842a8a5032284209550ca1a4269910322740c819f4400f350020b4008590020b4008590020d4108250020b400801002004008010020b42c8210020b40282d0020441685d00200418801002004008210020140a80199a004008010020140080505a004088010020840080502a004088210521242684d0a81340c9090825343286909a8340c89d032067370020b41690d0020b4008010020b4008310020040080101a00402815002044168710021640082d0021640082d01a0b4129a50020b40282d04a3640081105a1c40082d062004008010020b40680100a0540081105a1c40082d0020b40082d0020b4028250020b4028150521b40081105a1c40080101a00402815002044288290521541c8e11c2064588413421943484d1220644e819034ae = true := by decide +kernel
theorem c40 : R 40 4 0x20047c801002004008010020b42c81d23a034028250021240080055a004008010020041280102a0743080100a0b4004c5002004008590020043e8010b20341a8790020040087d0021640280d00a0b4008290b23640280d00a0940087500a0940685500a0941e8950021d42c8711e20e40c8a10825543286909a2447823d0322740c81a0a40680d01a0340680d03a4740680d06a0f40e82501a0d41289501a0341280d01a0740681d04a0340e82501a0540e82501a0d40680d03a2340680d0aa1e40e83d01a1543c91103a0340e80d0520741e80d0520741280d0520946c81d01a1540e82501a1640e8250a0ec40e82507a2540e82504a36446061032284209550ca1a4268910322740c8190320689708a1142284508a114308450f21141e84508a1145e84508a1e40a87d02a2e45e84508a1f5108450fa114448bd0f21143e84534a1f4228bd0fa8041e9010fa094d28bd2a01741c819562105448650d2134488190320640cad20340680d01a0340681d11a0340683507a0340682501a0340e80d03a0340e82501a0540e82501a0d40680d03a0340e80d01a1543c86d03a0340e80d03a0f40682903a0940682904a3640e80d0520741280d0b20741285075a2302c8191421044c8650d21344881913a0640c8190336f = true := by decide +kernel
theorem c44 : R 44 4 0x4008350020540082d02a2540082d0020540083501a0940282900a0b41e8950020441685d002004008010020040082d0b20340282900a0b40081105a17400800562004008010020342280100a054006050020040082d002014088450020040280500a0540081105a1c40280500a0b40084909a1342a069032424209550ca1a426a0d0322740c81a1ac0283500a0540281500a0a40281500a0d40685900a0a40283500a0140280500a0340282901a0d41e80d06a0140880500a0d40280501a0140684500a0340a8050fa0140280d04a0140281108a0340280d00a0340a8050220d43880d00a0340a820a4a09000825072064508412aa1943484d3220640c819033bc80102a05400815002004008011f20040680506a0140a8010220542e80100205400801002004068450020140a801022052fe80102a0040a8150da0040a80102a0041280105a0341280506a0140a83d0da00408815442004008010fa0040281108a0040080500a0140a8010220544480500a0140a8010920f0328191420640c8412aa1943484d1220644e8190346180500a0140280500a0142c8614420141480d00a0342a80501a0a40283100a014b880500a0141480502a0341080d4020140682900a4740280500a0542a89500a154068610420142c84500a054028550a20140680501a1540282d0aa3f42885504a0342a8514023e41c819142104aa8650d21342684d30a0640c819033dd = true := by decide +kernel
theorem c48 : R 48 4 0x81502a0540a81502a0b15e81504a0543681502a2540a8150fa0c41e83502a0542c81504a0541e86d02a224369150fa0541e81507a1b40a8710da4541282907a1b41653d0d9af46207d032284208990ca1a4268910322740c8196540680d01a0340680d03a2340680d02a0f40680d0c20340681d01a0740680d06a0943680d01a0740681d01a0741280d02a0741280d0aa0946c81d01a0740681d07a0340a81d04a034148251b20740682903a0940682d03a094283b5048fd446079032284208990ca1a4268910322740c8190320673706a0d42c82d0520d41282d04a0d4129a506a174148291ca0a41a8252020947a83504a1b41a8b90b21642c90d0b20942a88904a2542c8890b20a41282904a1b41488904a805748251b21658c075072064508415321943484d1220644e819032f681512a0540a81502a051562b104a0d41e86d02a1740a8152024340a82517a0547a81502a1840a8bd0c22f40a83d0da0545c87d0520f41483d0da054388bcd5a094b883d0da404d406d14a304aa8191621943484d1220644e819032d5 = true := by decide +kernel
theorem c52 : R 52 4 0x100a0140280500a014028150aa2540281501a0140682900a034148050620140285500a0140281500a0d40682100a0c42280500a0142a83d2ca0140a80d0420350080501a0a4029710534a40281500a0542880501a0140682900a0b4148fd0a20a43a80d05214500861072064508411321943484d09a134c281924a0640cfa2004008010020040080105a1646280102a004008150a20040282d002124008010b20040080102a004188010fa0041093d05a004008010aa0040a8010021450080100a0b400971059524008150020540080100a0040282d0021d4165510a2094288290a20942880505a0f436855072064508411321943484d09a135b68192c20640d02600416801002004008010020541681d11a0040282d0a8af4008490020042c801002004008010fa0041880d06a1e400801002004008250020540e8610020141680115a0b4b68010020043e80102a0140080505a0043a82d2da0740680505a0043a81d04a0341480505a0f4368010ea0b29c855072064508411321943484d122151208192c20640d0d60340680d01a0340681d11a0340681507a0741280d06a0944a80d01a1840680d03a034068350f20741e80d06a0943680d01a0740681d04a0340e82501a0540e82501a154128d903a0340e80d03a0f40681503a0940682904a3640e80d0520741280d05a074128507720741283d0da074128251b2230408191421044c8650d2134488192c20640c8190344b = true := by decide +kernel
theorem c56 : R 56 4 0x8145a20540a81502a0542c8150c20541e89502a1740a814592054308e502a0544a8150fa1616a8551fa3943e81507a0541e86d02a1c44a9510c21541e86d0b1534b28851822640c8b10ca1a4268910323340c8194f40a81502a0540a81505a0541281507a1b40a85d02a0544a81502a1f4188353921b40a8150c2054129a502a1f40a83d02a0f4368150e21b48a8250520f43682ca92314688191421044c8650d2134488192c20640ca7a0040a81459a0040a8010020040a80102a004008010020340080502a0040880102a0040a80058a0040a80d02a094d280102a0040a815002054008010023c40281102a0040a80102a0047c80102a0342286117a0040a80502a0f436801022054388010020140080502a004088150e20340280502a002a083d07238470819162104d08650d2134488192c20640d1860041883134a0040a801002004008010020040080d002014188010f20042a80102a004188150da0040a80d04a0141a801002164782d50020040083105a014088310020040080101a0540080502a00408831172004008050020140a8010920c53480d042014188010920a41c84d09a064dc8411321943484d3fa064b0819033f3 = true := by decide +kernel
theorem c60 : R 60 4 0x2014148291ca0141480500a0141480506a0140280d00a03414805022034148050220142a80505214190805052014088290e20141483500a014068051e20340a8050220340a805022014148050520347c8050520340a82517a014088290e20340a82517a014088290e20340280d02a0140880d02a014088290e2034168046ca03416850af21841c8e11c2064588413421943484d1220640c819034cf83506a1541482906a1855082506a091768350ba0a4788e50520d5008f104a0d4388250da0d45c8550aa1842a82512a154128950aa2247c85504a0a41286d05222412a015d20946ca00a882241c8191421044c8650d2134488192c20640cbae014148551ca0141480500a0140280500a0840e80d00a031748050f20142a805052014788f05f2014148050223c42e80500a3c4782fd00a0141093d04a0340281101a0c40281100a0140680501a0540280d02a0140880d0420340280d02a014c080d042474069010421204283909a1340c9b90822643286909a7f40c961032067fd02a0540a81502a0541681504a0541e86d02a1740a81512a0540a87d0620d4e48f502a0543081504a6940a83d0da0544486d22a1f40a83d02a0941483d0da0b2a88c589a064508411321943284d122064b08190329e = true := by decide +kernel
theorem c64 : R 64 4 0x3710e2224388890e0d44383010e22e43837d1121c19e8b934a2e444889222ab4448bd1125448888912a224a89a46b82541c819562105448650d213448819031f78110e21c4a88110e2044088110e20442e8110221d408829022044448110e21d1a28110e20443885d02204422811172054088110e20443884538a0443881517a0443884502205408871058d644a8391c23840c8b10826843286909a2440c8197b41a33106a15414829068cb19a82463a0d42e82462a0d42e829068c919483506a1745e85506a184783390c23942a8b90c22542a8b91f20a4128bd0521c4128950521c4726b104a394b836d04a394b8580122214609550322c43286909a2440c8190320662f06a0d42a8290520d430829048c641a871048c341a85d0520a47282906a0947882534a0d4388250da0d45c8550aa1846e85504a2f42a88917a0944a8551126948a8610aa0944a82911209436829112694a882534a801b48251b2802be08d072064508412aa1943484d1220640c8190337a = true := by decide +kernel
theorem c68 : R 68 4 0x10c0e91d486104a231d088d04a2341288c57a0947c825238e74468f923a094468f92e21844686111a1844686123a1847288d2e26a4d488d0c23947288d0c26a472a1d032284208990ca194268915389140c98d0320655301a0340680d01a0340e88d01a0741280d06a0342287d01a0343080d01a0849e82503a0340e87d01a0d40680d1aa0340e82501a154128d903a0340e82501a1140e80d03a0940682904a3640e80d03a1f4068450a20341481d0fa0343a81d04a034148291fa0743e8250da034148291fa230508191421044c8650d2134488190320644e8190342a80d01a0340680d01a0748e85103a0940683501a1d43e80d018e440680d1aa0340e825018f34303e103a0340e85901a1140680d1aa1543081d11a0340e87d01a2b40e80d03a184068290c23640e80d03a1f4068ad03a0342a81d0b23545681d04a0342a8291fa0743e82512a034568291124704e8191421044c8650d2134488410820644e8190343585c6f2171ba8890e2171aa38060a1743885c690d342e8b90b8d045c3851ca2e4e287117a1c1c48e46c0264688c1512064588650d213448819031cd = true := by decide +kernel
end Lu11d2
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d2
theorem c72 : R 72 4 0x20140280506a3c1e280506a0140280500a081ce80500a0440a80506a0141480500a0a40280501a0140680501a0540281100a0a40283501a0940283501a164129a500a0441a85d00a0146a8550c20340280d0b20140880d00a0340280d02a0140880d040fe4068150421247c0b50322842684d082a643286909ad440c89d032067fd00a0a40280506a1540280501a18402805022054028050520141480506a0140280d00a0340280d02a0140880500a0340280d00a0340a8050220d4448050520141a80d04a011e480d04a014088351120340a82512a014088351120340280d00a0340a8050220340282d01a054028ad0c02b40c8a1082264208410ca1a4268910322740c81a0fc0280500a0140282900a0d40280501a184028050220540282906a0140280d00a0340280d02a0140880500a0340280d00a0340a8050220141480506a034128047820341280506a0340a8250da014088352b20340280d00a0340a8050220340282d01a054028750c02a40c8a10822640c8190ca1a4268910322740c819eec0280500a0140280500a0a40283501a3e40280502205402805052014028050520141480d00a0340280d02a0140880506a0f40680501a0140681500a0440680501a0140681500a0440686100a1540682500a0a40681504a1b402811052224068050b20340a80515a3e0528191421044c8650d21042084d1220644e819033e8 = true := by decide +kernel
theorem c76 : R 76 4 0x80506a0a1ee80506a014028050520141a80500a031d280500a0440a8050aa0141a85072a0141480d0520918c80506a0341482461a014088350e20141483500a014068047ca0340280d02a014088050520141480c7220141480d04a0141480d02a094368050220a43880d00a0340280d02a0140880d00900406815009674300d11c23840c8b10826843286909a2440c89d0320693100a0d1ea3d100a0d40280500a01402805040e840e8050f20540285500a0a4023bd0523640283501a09402835018ba4122ed00a0441a85d00a011f43e47e20140282127a0940680501a0c40281100a0140680501a0140681500a0440682101a0140681500a604068207fa03480821092233600cc192134268193721044c8650d2134fe81913a0640d1020141a80506a0141a80500a0140280501a094028050fa0540282900a0d40282900a0d40682500a0d40682500a0d4028050aa0140280d00a0341280501a0d41286d00a0140680501a0140681500a0440680501a0140681500a0c4068050620341a805062090628190320640c8411321943484d1220644e819033c780506a0d40282900a0140280d04a0140281102a0140285500a0140680501a0140681500a0441a88900a0a4028290523640282900a0d406825038f640682500a1f41a9c901a0541286d00a0441a87100a0140680501a0140681500a0440680501a0140681500a044068050620340a8050920905c8191420640c8411321943484d1220644e81903435 = true := by decide +kernel
theorem c80 : R 80 4 0x10e21a8d8852364728d91ba362268dd030e346e38d1b2452124448a23946c41c880b640c8d9080b046c421349062182b50826940c2a934a374728dd2623940c8dd1c8a71508e5032374726cd2dc1a8350aa0d4148350c23741a82506a1746c8251b20d42e8d922a0a41440d0520d41240904a0d41286d06a2e42a8350c21541283504a2541a88904a0a41282904a1b41488904a0a47e8251b20a4b68dc1c2064508411321943484d1220644e8190330c8310620b41882d0620b4868310ba0a4728310590020282d0620b4188287fa0a4188590621644a8310a8fe41483105a0b47682d0520b4148fd05a3906e92166abd7129210d24944e84d30a4849099e0d1f68350aa0a4148350c0ea4148350ba254148347320d41231d06a0918a8350ba1541a8607d0fc4308550c22542a8b90c20a41282904a1b41487104a152028250da152d00d81aa3044c8191621943484d12206466819032bf = true := by decide +kernel
theorem c84 : R 84 4 0x1012154048450121d4229110121d4048450121d4048ad0121d4048350f2444048110ea1740485501202404809012024048750120d4048110ea174068750fa0240484901202404809012114046150e9934008050120240481102203412809012024048450120443a87100202400805002054028310b00142c839032284208990ca1a4269910821040cad225c0280500a0140280500a2b478a6900a1d40685101a0a40283101a1540280500918402805009174028451aa144068290096c42a5cd01a0140280500a1142a91100a2b46a8ed2020343080500a114028ad1aa0140685500a0b42a8fd01a0146a85515a0342a80505a3e41c8191421044c8650d21342684d30a1042081924be8809302024048090120240487515a024128090922b47a81d23a024048090ea024048090120245680908a0243a8089922b26c80101202404809092044048790122b408911002164048090120243c80915a024568090522b46c8010120040680904a1e4888090ea2b4b68010b20342a80104a03414901072064508411321943484d122401248410820644f12e2b43a8ad0ea2b43a8ad1fa1d4569110ea1747687515a1d22c8ad0ea2b4c08ad1ea6045ca0127a2b4568ad15a2b4888ad112164568ad15a1b4568f515a224768ad0b23b4448591b23b47e0f1072064508411321943484d41a8c14881913aeb = true := by decide +kernel
theorem c88 : R 88 4 0x40484501202422845012024048090121140481101a0240480908a0242280908a0240480902204400809012024048090121140481108a2240080901211404845012094048450121143c8f5012044225f9002094048450120240484501204422889002024008050020540282d0fa0e40c8a1082264208410ca1a4268910320640c89e04c5687515a1d45687515a1d4568d90ea1743087515a1d2348ad0ea2b4c08ad1ea6045c86127a2b4568ad15a1745691115a2242c90d15a2b4568ad1ea2b44485915a164768710b23642a8fc2020e40c8a10822643286909a24420841032275d708a4442284508a114228750921e4e28450b8e442484508a1d4228f51f27146eaad08a1142287508a7143c8f508a2e4e268d1f21143c8750f23d422871389ad43e8750591843e86d1e14807c8851822640c8b10ca1a4268910821040c8cd75c04465012114048450121d4048450121d4288610121d404809012024048090121d4568090ea024088510121d4048090920240480901202422808c321d328801012024048090220440082d0120240480908a024088750e2004048010a200416851062134268581ea0648484129a1943484dc521042081913bbc = true := by decide +kernel
theorem c92 : R 92 4 0x4048750ea6a404875012024048750121240480901202404875012044288090122b4048750120443a8710a21d1903450121d404875092024048090120443a8b9012114048110ea2e4008090121d4048750121d4048110ea1c4048450ea714048110ea1c4009010121d404845012024228090221d4388010120042880105a142b885907238470819162104d08650d21344885850a0644f2ba2b43a8ad0ea2b43a8ad0ea2b4888750ba3b43a8ad0e91c45687515a6045c8ad1ea6045ca0127a2b4568ad15a2b4888ad112164568ad15a2b47a8ad112164568591da5b42c8d91da3f082839032284208990ca1a4268910320640c89d7042246d08a1142284508a1d4228791ea1143886108a1142287508a181a084508a1145696d38a1f42a87908a1e4888450e2444a887d08a0b42a87d0da15486a2110a3044c8191621943484d1220640c81919a8880908a114d480908a0240480908a024228090120240480908a0240880d0120242280908a0245680908a0342282467a0242280908a11404809012044228010120242280908a0243a80908a024228791ea024088450e20043080908a0240480908a024088450e20040480100a0040a8052021f41c8e11c2064588413421943484d1220640c81913c35 = true := by decide +kernel
theorem c96 : R 96 4 0x20243a80901202404875012124048090120442280d0c2024048750920240480901202422809022004048090120240480908a024088010120243a8090920243a809092024228751ea024088490ba0041680906a0240480908a024088010120040280102a01416859072064508411320640c8650d2134488584b20644ef76024c0809012024048090121d4048490120442280d1f2024048090ea024048090ea0243a80901202422809022004048090920f404809012114048110020240480901211404811002024048ad0121d4048450ea3d4048110ea1c40082d0120a400805002054028592020e40c8a108226432869082104268912009540c89df4424495091244248750921d4248748fa124383990921d4248490ba2e192348650d34249810921d4c08b89412a43a9113022e24e68c5926043a9c50ea1d4e28750e12935c9010ea0b24482d1c9212ba10d10a3044c8191621943484d120a014681919b0c91a1d45687515a1d45687515a3643a85c72a1d4c08749322b43a8ad3022e45c8ad1ea6045c9a92a0b14c08ad15a2b4568891722b4888ad1126a48a85921a2b45691115a2b4888ad1126a4a885915a164b88591b25c47e109072064508411321943484d1228c14481913b4d = true := by decide +kernel
theorem c100 : R 100 4 0x21d25c4e10ea1243a8490ea1242e4bd05a0d43a8ac9ba1d4248750913c26887509217266a61058af41a98106a604248252221247c8350ea1d43a87505a0a48082904a0a2c88191420640c8411321943284d1209313481931abf809092024048490121240480901202404811092081ce809012124048490120243a8090120240480908a024088010120243a8090920041280909202404809092044048ad01204400809012024048450120440080900208400815041634168390322842684d082a643286909ad4416265032277210121240480909202424809092024048090120442280d1f202404849012124048090ea0240480901202422809022004048090ea024248090ea024248010b202424809012024088090122b4089110020240480901211404811002024008050020540285905a0e40c8a1342684209550ca1a4268910589840c89de3c04829012024248ad0120240481115a034308090120243a8090ea0241a8090120240480908a024088010120240480901202422809022124448010120243a80906a02412809022124d480908a094888090221242e80104a0241a809012024228090220040480100a0040a80505a1841c8191421044c8410821943484d1221812e81913c14 = true := by decide +kernel
theorem c104 : R 104 4 0x80906a1d26a8090920225c8090121d4048490120240481108a031d28090122b4048350122b4048490121d4128d90120442487101a1d4303510120d404875092024048090121d4048450120443a8b9002024048750121d4048750121d4048450ea714048110ea1c4002ad0121d40480901211404811002024008050020540282d0b20e4708e10322c4209a10ca1a4268910b09e40c89e574048490913340484901212404809012024048090f2124103a101202456809092024248752da024248210c2024248090122b43a4ed0120240484902202424809022004048090120240480908a024088010120240480908a0242480101200410801202082ca82d072134268193721044c8650d2134fe82c4ea0644ef4a0242484899a024248090921225e809012024048090121e42280d04a024048290121240487501212404875012124068250121240480915a1d27480901202408809012124088f500202404809012024048450120440080901202404845012124008090020140083500a0c4168391c23840c8e10822643286909a24416271032277fd01212424809052024248090ea02424809022124068250121240480915a02404809012024228090221242e8010120243a8090ea1d4b68090ea024248090ea0243c8489ea024228751ea024088490ba0041680506a024048090120242280902200404809012024228090220040480100a0040a8050620b0888191420640c8411321943484d1220b13681913c56 = true := by decide +kernel
theorem c108 : R 108 4 0x2124248ad0921d4248750921743a96d092174308490ea1d2828750921d4248751ea1245c82d0522b4568ad092174569110922242c8ad0ea1d43a8f50ea1c4168ad0b21542c8950aa3f486839032284208990ca1a4268912188b40c89d7042484915a1243a8490ea1242e8752da1242e8ed0921d43a5010ea1243a8490ea3d4248b905a4f4568ad15a124569110922242c8ad0ea1d4388751ea1d43882d15a1646c8ed0b2254768fd21a0e40c8a10822643286909a13486231032275d70913e4248ad0921d424875092174b68752da1242e96d22a184868490ea1d27e8750921d4248751ea1245c82d27a2b4568ad0922b488849112164568751ea1d43a8f50ea1c4168ad0b23b4388591b21547e90d072064508411321943484d1224311a81913b228489ca124564e10921d4248490e23d4303a90921d4248750921d23e8490b8cb1aa84915a1243a8ac9da1d47a8ad1113a34c8590aa1d43a8751ea1d4388590ea0b42a82d0da152cc11510a3044c8191621943484d1209413e81919ad5 = true := by decide +kernel
theorem c112 : R 112 4 0x10620c41683105a0c416889062174148310523f41882d2014841683105a1c4189c9052404148310b20c42c88912a874188890aa5c42a8952220c41687105a2242a82d0520b42a9a905a3f42a90d05a3941c8191421044c8650d21042084d12206492c320540a81502a0545a8bd8ea0543687d02a0f40a83d12a0540a8150294540a8b50f9462ea83d1e20f40a87d0ba0544a85902a2543081507a0542a8f10aa05430895222594528192121943484d09a1045484d30a06492aa60040080102a0040a801002004089010ba0041680105a004188050020142c8010020540051d002004005110020440082d0016f40285100a004008590020540085902a2d4028551aa3c40285500205400811002164008590020b42c8fd1aa0040280100a1546aa0100a1540082d1aa164568f1072064508410821943484d09a1042084d30a064930d61258c8490521243a8490ea1242e8752da1242e8250921d43a5090ea1243a8490e21d47a8490ba0b41a8ad06a2b4248252221244485906a1d43a8751ea1d43882d0521641482512a0a47e90d072064508411321943484d1224311481913aeb = true := by decide +kernel
theorem c116 : R 116 4 0x8490922b4248750921d29a52ca621242e875092171dc8490e9502a68750921d4388491721d47a84905a474568ad15a2242488915a125009710ea1c43a8710ea1d4168ad402695008fd40225500125072064508411321943484d09a135b68192c30181102204408811022044388110ba1d408829022044088890222d4088450914a40a8311ea044088110e2044448714c117408829022044388110e21c48a845022054088451ea1d2a28150da0b47ea0105a2541c8191421044c8650d20640c84d122064b0c5e004008010020040080102216444801022004168010620140080505a004008010b20040a8010020c40a8b500a08478805002054008010014440a5150020440082d0016b4165d100a08402801002044008110020b40082d05a3f42880100a004028290a2804028290020b42882d0ea1541c8191421044c8650d213426819032134c281924c1f8490922b4248750921d4388490ba1d4243b0a4a1d4c09a90ea1243a8710921c43a849402604568ad15a224e2a1d092224569111721242c9710ea1c43a8710ea1d42ca010b2695008fd0b269500121072064508415321943484d09a1358881913b01 = true := by decide +kernel
theorem c120 : R 120 4 0x1002004008010020040082d0020c4008112022d40081100a00402859002004005a50020040082d001704008110020440285100a004008310fa00408859112004088051aa01400801022004088d500201400801022164448010220b4388050aa354768050aa004168d50b22b478839032284208990ca1a42084109a1342698503249813092124568490ea1243a8713528742485d0ea5b4d48490520c4b6874b396843a8490ea1c42485d0ea1236082d0622b4188ad1121242e8ad092164188750e21d4388750ea0b4168291b20b47e8ed2da0b486129032284208990ca1a42684d09a9c40c89d8bc185910620b41882d0620b43890d43a0c42e8290623f4148fd1ca0c41682cb320b41882d0e20c42e828b2a0a418859062164448310ba152c68550620b43882d0e23b41682905a154b682d1fa1547e82d1ca0e40c8a1082264328691c886426891032b462f0b1612c485905a1644482d16a164168550521541690105a4042e8bd8ea0b45a85905a3c41486105a164448591121642c8610b21542c8550b2154868590c22544a8191421044c8650ca13426a7d3321353881924a9e = true := by decide +kernel
theorem c124 : R 124 4 0x400831062004168010020040081105a1c40081100a0a40080506200418801002164008010020440081100a074028010020b40082d05a3f40082d0020c40081105a1c40087d0627240282903a182dc6c500a0a4008310020040081102a2d40081100a0740280100204400811042004028010420c424828262064508190321044c8650d21342684d30a0649315a0740e81d062074188d503a0840e8210920a47a81d0220840e8207f20740e83103a474108512e20840e8210220740882103a0840e8211da074188210928058c81d0220c42e8210aa8057481d0623546a8d515a3c45a81d022354769010423541081104204410821042084108550a84b41c819142134268415321943484d09a1358881924c1f80105a0040083105a004008010221645a8010220140080505a004008010b20041680106200400801022004088050420140080100200408815112004088051aa0140080105a004188010220b4448010220c42e8050520848e80505200418801022004088510020140085105a1d42a839032284208990821043286909a1342698503249829002004008010020b400831002004008110b22d40081100a0040282d0020042c859002004008110020440282100a004008010020440a8b50020440282100a0040082d0020c40081105a1c40081106217402829042474028290020c4008110020442880100a0042882d0ea1541c8191421044c8190321943484d09a134c281924bfe = true := by decide +kernel
theorem c128 : R 128 4 0x204438811022044088110221c40885d0ea044148110220442e8750220a438811022044088710221742281117205408845022054088451ea044388150da0443882cb4a254428c1132064588650d21060084d12206466aa6162ec82d0b20b42c82d0b2222c4a7905a1c42a82d0a9014165a9059562b455cada0b42e4894025c1b682d0b21642c8890b22242a970bba1542c859112164389710b21542c97121a4309e8851822640c8b10ca1a42684d09a6140c92570400830b9171400831002004008590020b400801002042c28b500204402801009004008010b200418800ac1552b28010220c42e8512e20848e8046ca801b48010620042c8590020040081100204402b892e201400800b4a0042c8010214745c801022164388048c2144b88052e20042c80102200408851002014008510520a09c8391c23840c8b10826843286909a134269850324994703a0c4465b503a0c40e81d0420741081d042124148f503a1e41081d04a081fe81d0a21640e91d04247476d2903a0c4108494015140e8110621741091d402ba40e831042e24b8970bba0840e8210923c29481d0220849e8290420742881d0a2044788b903a0442881d0420741081104212410821042084109012004d41c84d09a064dc8411321943484d09a135b681924c82 = true := by decide +kernel
theorem c132 : R 132 4 0x81102204408811022174148e50220a408871022044388110e204438811022112f481506204444811112044088ad0220a4088110e204444829222044388291b2044448290220a40882905a2f0a28191421044c8bc41a1943484d1220644ebae044388110220440885d16a1d408829022044088110e20442e8750220a438811022044088710222242281117205408845022054088451ea044448150da0443882d0b2254428c1132064588650d22510884d12206466aa604438811022044088110221c40885d0ea04414811022174388750220a4388110220442e8111120442e8450222e40a81108a71408815022114e28110e20544a8110e20b2d489510a3044c819162195acb556aa1344881919abf8110e2224a88110ba04408811022044088490f0ef43c811112044388f05f2044388110222e45c5e102204424a811ea0c40881102211408815022114248152024048e141072134268193721044ca2442a134fe81913aa9 = true := by decide +kernel
theorem c136 : R 136 4 0x408871022044088110e20442e8110221d408829022044388110ba0440885d0ea044148710220444485d2a20442e81102217422980bda0542c8748b2044388751ca044148710da0b42c8951a23044c819162194328650ca13448819882e08090622b57480902202404809012022f48090f2024048090120140480915a02408809302602f28090220442e8093020b47e80902201414801062024049810e97b404849012044048093020249e829002004048110120440480930202404805012024c0809092024c080900a1f4188010405341c84d09a064dc841132194328650ca134fe8197f435809022044048110120240880902202404809052024028090220240481101204408871012044048090220240480100202408809022044388090220443880902204438809022024088110e2024228090ea0040a8010620240880902202404811012024028090122b4048110120d404805022054008010285240c8a1032064208990ca1943286509a2440cbfa2b408811022044088890221740881105204414889022044088710221c4088710220442290102a0c4088890222240881115a044148110221c408889052364088710520441495d0220a4168bd072064508411322f1048650d21344881a152e0 = true := by decide +kernel
theorem c140 : R 140 4 0x2042f88110222240885d0220440881106a0441a8890220442e8110e2044088710220442290102a1f40888902222408871022224569a90221740881115a0442a88902211408815022164188bd072064508410821044c8650d2134488195a2eb811172044088110e20440883534a0441a8111120442e8110e2044088710220442281102a04408889022224088710222241a8d90221741a8d90222240881115a0442a81108a0440a8110b20c45e151032284208410822643286909a2440c89d7b40887102217408871022044088750220a4088110221d4088290e2044088710222e40881108a0445c815022044388110e2114e2811352054368110e2114088150220b42c8950723044c819162204408650d21344881919ab48110221c4088110e22240881108a0440a8110220443885d022044448892a20440884515a0541881102211408815022044088452220440a810be211408815022164168191420640c84149a104208650ca1344881931aa9 = true := by decide +kernel
end Lu11d2
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d2
theorem c144 : R 144 4 0x8110220442e8110ba04408811022124d48107920440885d0221c408811352044088450f2054c0811112044448110e20442e85934a0442e8110222b5408110b20442281102a0442c91c2ba0e40c90909a134208990ca1a426a0d032275c102217408811022174088110920442e83478a0440885d022174088110e20440884502205408811112044448110e20442e8492da0453483534a0442e8110222b408835022114088150220d41886d0720645086c40a1044c8650d21344881913af68110220442e8110ba044088110221243c3c10f20442e811172044088b91720440884950204418811022224088890221c40885d0b26940885d02204456a8102216408845092054568592385641c819212134268411321943484d6e20644ebae02408811012044088b9012044048110120240480906a0240280902202408809022024048110120240480900202404811022174048110221c4048110120440887101204404811012114045f50020540087d012044048110122b4048110120240480900a0442280901200404801002050aa8191420640c8410821044c8650d2134488192c41f = true := by decide +kernel
theorem c148 : R 148 4 0x4048110120440885d01204408809022024048090120d4048050021f40481101204404811012044048ad012044048090220432c809012024048050221140481101204408959012044048110120d40460d00a0d40087d0120240480900202404809002004008010285c40c819032cd40c8190822643286909a2440c89deec008110020443e85d0021f43e8010620040080100a0d4008050fa0043e80102200408801022004088010220040880506a0043e8010021640080100a0040287d002004188010620c4ac8010620043e80506a033048050fa0d4e48010020140080500201400805002014008342da0640c8191420640c8411321943484d3220640cffa02408809022024088114d2024088110ba024088110ba02408809022024088050aa02408809012024088110ba024088090120240480902212402809022024088090220240481101202404809002024048110120440082d0120440480901204408801012024048010120040e84d09a050b2819212134268415321943484d41a0644f026024088110120440885d01204404811012024048090920240280902202408809022024048110120240480900202404811022174048110221c4048110120440887101204404811012114048790020540082d012044048110020d40481101202404811022004048090120040480103a050b08191420640c84d09a1054c8650d2135a881913c1f = true := by decide +kernel
theorem c152 : R 152 4 0x4088110ba04444811022044244f9022044088890220442287902a1f408811112044088450f18e40a86d0fa044088550220d408845022054088350621b0048191420640c8412aa1943284d322065689ca0240881111202408809022044048110221c404811012024044b901201404811012044048110112340481100a0441a371012044048110220240880901202408801012044048110221c40481102217404811012044048450118c4008150020c404811012044048450120440081501204404809002024008010285f4708e10322c40c8190826843286909a2440c89e36404811022174048110120440880902202404809012124048050121e404811012044048110221740481100a0d40481101202408810cba0240880901204424801012024088090220445c809022024088090920243c8010620047c80901202404801012024048010120040e8142f2134268193720640c8411321943484d3fa0644effa024088790ba024088090f21e4048ad012024048090f21227880903a0243c80902202408809022024088090220240881d06a0343e8090122b4048090121e40480101202424809092123308090920243c8090f2125408010620330480901202404801012024048790020240081d0c20c0ba84d09a06484819032104a68650d21342681913c1f = true := by decide +kernel
theorem c156 : R 156 4 0x2044089c9022224088110220d46c87d06a1f42e8110ba0445c811112044388110e2044388352221f42e8351b21f4e48110221740881106a0441a8110220442281102a0442283102a0c41a8311286340c819032284208990ca1a426891032275ed0221c40885d0217f408811022044084c4c0a0d43e8111120445c8712a2044388110e2604d48110e20d45c9a52a2044e48111120445c8110220d4088b906a2e4d2811022044229c5022054088b908a6040a83106a470c48390320640c8190825543286909a2440c89da1c0887102217408811022044088109833341a811022224088710221c4088713026a4088b906a694089c90220445c870d1204444811302444088350da0440881108a0440a81108a6040a83106a470c28390320640cc390822643286909a2440c89d80c088110ba0442e8110ba044088110221247a81106a0442e8110222240881108a1e3008150fa044388111121c48a8110e20442e8451ea1e31a8150da1f4e48110211940883502211408815023cd41886c302064508190321044c8650d21344881913b0c = true := by decide +kernel
theorem c160 : R 160 4 0x2044448110e2044448892a20442e8551ca0442e811022044088110221243c2e4c42044088710e1a4408811092a047a83102204408845022054088450920545685911a134261f9192064dc8411321943484d3fa0644eaa61742e8890e21c42e4ccc38b83128711125443885d632224d28b9112224888b912a2e488b190daba4865b43ea3240c8a10822643286909aef40c89cec4088711118440885d0222240887102204408810991861e6615022224088b90e2544088890221c4c09a90222e4789a5022724088890222e45c68d02222408871302444088b91e2394088b9022044228111720545e81108a6040a9812016c0ca8391c23840c8e10822643286909a2440c89dc2c0887102217408889022044088110220d43e8350fa044448110e2044388110e20d4d48110ba0d46c811392044088b90220441a81106a1b40881102211408815022114188150620d4181910720640c8190321044c8650d21344881913ae0 = true := by decide +kernel
theorem c164 : R 164 4 0x20442e85d4c20442e8110ba17408811022044088490f20d43c811112044388110e20442e8492da0445c83534a0442e8110222245c699022044248f50220c40881102211408815022114248150624041886d072384708191c21044c8650d21344881913b178790b9875308790ba1e43c8750f21243c8489e93443c3d90f18e43c85d0f22e43a8890f21c4248710f2171782f4c5a72424630cca1243c8495021e41860d0ea1d43a8790597d4248494b20c43a82cb71b10d21a109a1340c9090825343286909a1340c89d9140885d022174088890221c408871022174244cd0f21741a3d10f21740885d022174088890221c4088710221742496d0f18d41a2ed0fa72408811112044088490220c40881102211408815022114248150620b41886c3321b1008191421044c8650d21344881913b388090220442e8090220240880902202408809022024088090920243c8047aa0243c809022024088090220443880902201414809022024088090220240880902202408809022024248090f201174800c7a02404811021a54048090120440880101202404809012004048090120040480103a050ce84d09a050fe8193721044c8650d2134fe81913c35 = true := by decide +kernel
theorem c168 : R 168 4 0x889112224386691121c23a6406121c45c870cda224389a9170b345c889112444448bd11244444895112432e21e51920645084149a1943484d1220644e78e0442e8110ba04408811022044088750220a4088111120442e8712a2044448110ba114d48110e2054368110e20442e8110ba0445a81108a0445c815022044088b508a0440a81108a0440a8110597044a8391c23840c8b10822643286909a2440c89d864048790f18d404811022174048790f1804048110120440481101204404879039024048790121e43c85d01204404809012024048090121e42481d0121e404875012044048790221740481103aa84048110120243a848d52024048090f20440080901202404809002024048090f20040480103a0942684d0606a42684d0326e42094d0ca1a42684d032278970121e43c6290120440885d0121e4048110120440481101204404879012124048790121e43c85d01204404879012024048090120240487900a1e40a8090ea024088090f20442e8090220141a8010fa02404875091a94048090121e40880100202404809012014048090120040480103a0c006831072134268193721044c8650d2134fe8195a42a = true := by decide +kernel
theorem c172 : R 172 4 0x4088711125440885d02222438811022044388110220d408835022044448111721c4a88110e2044388353520443883534a044388110e20445c811022114088b902a0440881108a0440a81108a0440a81105a0c0d88391c23840c8e10822643286909a2440c89d96c088710e25440885d022044088710ba0442e8110221d4088290220442e8110e2044448110e21d4d48110e20a4d28110e2044388110ba04408845022054088110e2044388451ea044388150da044388450220540882d05a254529a1342064508413421943484d3220644ed3a044448110e2044448110ba1c4088890221c41a4d50221c41a3dd0221c40885d0222e408889022174389150221c40887106a36408871068c34088710220442e8110221140881502204408845022054088450220540882d062250d68943d2064508411321943484d1220644ed66044448110e21d4d48110e20a4388e52a204438811022044388110ba044088750220a4088110e21740881108a04444815022044388110e2114888110e20544a8110e2114088150220b2e48e11c225464819162104d08650d21344881913aeb = true := by decide +kernel
theorem c176 : R 176 4 0x408871022044088110e20442e8110221d4088290220443888922a0442e8110221d4088290e22f4088111121740885d02204422811172054088110e2044388748d2044388450220540882d0b2254428e1132064588413421943484d122064b0bda044448110221c408811172044448110221d4243e50920445c8b92a2044088110ea2e45c8111e22e408811172224088b90222e4088f10220445c811172114e28111720545e8111721143a8150ea0b4b81bd072384dc99d1621079cb050d2674fe84113b17888c921c4448711121c26c6507c1934448b8d1a224389a91723945c8891124445c95112a4c444911352254d490cb986e41c8e11421044cb050d267448841139f9809022043228090220442e80902202408809022044388090220442e80902202408805052024088090220443880902202404809022024088090120240884500a02408809022024088090ea024088050220a438809022024088110120240480909200404809022024088090920240880056202408809012004048010021342681436a38470819162104d08650d21350681913c8d = true := by decide +kernel
theorem c180 : R 180 4 0x20432a8110221c42e8110222b2708110aa04444811021244088546ea044088890221140865d02a0432c8110e20442e8451ea2b33281512a16486845022054088550b22f0e28c1132064588190321943484d12206466aa6044388110221c42e8110221d26e81105204444811022224088110ea044148110220442281102a04408871022174228f50919840a86d0625642281102a0441682d128706088990322840c8190ca1a4269910322753d0221c408811022044388110ba044088750220a4088110e22248a8110ba044388890221d4088290e2044088890ba0442e811172044228111720540884538a0443881517a044388450221c40a8110e20b42c89514a305d681916219432865e5a134488192c3228110e2044088110221c40885d0220443a811052044088711124540885d0220443a871172044148710220444485d0221740881108a0445c815022044388110e20a4728110e2114088150220b4b88950723854c819162134268650d2135a881913b01 = true := by decide +kernel
theorem c184 : R 184 4 0x8110ba174086550221c408871022174244e50219d41a3ed022174088110920441a85d02204444811172044388110ba1223e810d020d18a8110ba04408845021a840a81108a0440a811062164361d1182264361f10322c43286909a2440c8cd7b43885c92a171983790b9954388710b91e3383110ba2242e46d111a71688892221c44a8705297652ea4c3da4a40c8b10ca6c4268910323336f022224088111121c4a88110e20432e811112044088ad0e8fa43a8111720442e8110226045c8111e22e408811172224a88110ba3c4728111120445c8111722b4b69c50b0b54088b908a2b40a9812025c0e68d11822642684d0323843286909a7940c8cd8bc088890220442e8110e20432c8110220442a82d0aa0b4088b9022174088113020442a8b9022044448110ba60238811112044088550222e42a8fd1ca1142c8150b21542c1c910a3044c8190320640c8650d21344881988ab4 = true := by decide +kernel
theorem c188 : R 188 4 0x20442e85cd0a0442e8110ba044088110220442481106a0442485c9612d40885d06a174729510221740885d0e2124088350ba044088b9022114088b902a044228110ba0540885d0620b4368850ca19460bad0322c43286909a2440c8cd7040885d0ba5440885d02217408811022044088490220d4088110ba1c4a88110ba0d42e8e52a20442e8110221242e8b906a17408811022114088b902a0442281102a04418a010da3442684d182a640c8b10ca1a426b510323357f0221742e67d0221740885d0220440881102212408835022044388110ba122568110ba044088490220d42e8bd02204422811172054088450220540883105a1b4428c11823044c8191621943484d12206466a221733485d0e21c43885d2da1c46c85d112174a88710b92042e8e50ba1c42e911172254ac8f50e21b4388d91fa4c442c11132064508650d2134c8819139e3 = true := by decide +kernel
theorem c192 : R 192 4 0x8110ba1748a8110ba0442e88902217408871022174245050221741a8e50221740885d0ba044088110220442481106a044088110920441a85d022044088450222240a81108a0440a8110620b608c110da214709550322c43286909a6440c89d7b40885d0221740885d1125440885d0914040885d06a3940885d022174088110220442e8b50920441a8110220442481106a174088110221140888902a0442281102a0441882d0ca194369891822640c8b10ca194268910323357f0219e40885d022224088710222240885d051034088710219d408811022044088490e23d4148110e204408849020cd1c081102204422874d52054168450220540883105a134268943aa3044c8191621943484d41a064b0ad20442e8110ba044448110e2044388110ba1227e8110e20442e811022224088110221240887106a1744a811022124088350ba0440881108a1d35281505a114088150220c41686c0221b4688c1132064588650d21364a8195a2bf = true := by decide +kernel
theorem c196 : R 196 4 0x11121c4448711121c46c8711b21c444870d5a2e4389a9172694e488911244444895112444448951123647e1dd0720645084175a1943484de7a0644e7635069d111a5348889172222766a87e1a945c68d1722e45c4a09522e19c3851722e2f08b85fa2e4e29a91797b14c5dc3b2214fa9e92322c4da869232794408ccfc4088710221742450d0221741a85d1ca5440885d0221742e811022044088490220d408811022124088350ba0440881108a04444815022114088150220c4168c11821b4688c12aa064588650d21344881919a888111720442e8111120442e848a12044388291ca044388110e2044088710ba044088490220a408811022124088291120440881108a04444815022114088150220c4168e11c2254428c1132064bc8650d21344881919aa9 = true := by decide +kernel
theorem c200 : R 200 1 0x4448711121c4448711b21c46c8711121c35a8890e26a45c8e539222444911112254449111122544490d1f87841c9cd1421044caed0d2f34489cd139d8 = true := by decide +kernel
end Lu11d2
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
def R := chunk book fu11d3 fu11d4 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d4 i = some t → ¬Possible full target t) : SafeN fu11d3 i n := chunkSafe later ok
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
theorem c0 : R 0 4 0x2004188310da0040a80106200400801002004008010620344e83d0020040c831002164008150020c40a86d0020540682500a0d40283107a1b400819062064008010b20b0088010020065ec8100a01402819002104008010020040680100a104008190020040280100a0540081900a08402815002064065b913bc781502a2f40a8150fa0c41e83507a0542081502a2f40a8150fa0c00483d18a0d40a8410da0540a8f902a0940a83d0820543e81507a0541e81504a0a41e86d05a092c689d0d4008f90020040080100200400859002094008150b21b40e89d06a004008190b20040082d002004008010021f4000050b00340280d00a0640084100200400e2d8120744680100a104008190b2064008010021f4008150b22540280100a1f40081900a0340287d0020640283d01a0a40284107a1040081904a0640e86113be880d04a0340680d01a0340e80d0c20744e8e901a0741280d02a0340c82501a0341280d01a0740681d0fa0340e83d01a0d40e81901a1040680d03a2340680e15ab140e84101a0640e80d03a0340e83d01a0541289503a0f40681903a0340e83d0a00040e83d01a0640e82513a0741282512b85 = true := by decide +kernel
theorem c4 : R 4 4 0x8600580c4308251180a44682511a3141288d04a3e412e3004a4741291d04a2347c88d0c22343088d0c2234309710c2394b886121a234468dd1ba4c4468dd1b94e4090080540280500a0140280515a0142a81d23a0340685500a054028190aa0140201900a0140280503a1f40280d07a0101a80d0320142080500a0142a80501ac357880d0820140c80500a0340680d07a0140a85512a0341e8050320340680d0aa0141680d0320743085512a0340c83d0320342a854823a68051e20140280500a014028ad00a1542897100a0342a80502a15436805032154028050520140280500a1440280d07a0162880d0320142080500a0140280d00a0342a80502a034208050320140285100a0341e80502a0342a80503214548b6101a064288ed0aa2540681907a064068550a8fd72102a1b40a81517a0540a81505a0544a82519a5940a8150321b40a81505a0541286d02a0f4368150320540a87d0b00441e85507a0640a8810fa0541e81507a1b40a8190521541e89505a064125e119a72 = true := by decide +kernel
theorem c8 : R 8 4 0x8010620c01e80102a00418801002004008010020c4008310400a4008010320c4008590020540083102a1b400815042904008150020042c82c0a2004008018aa5040280100a064008410020040080100a00402841002064008010620140080502a0040c8050422340281904151418709bd40a81517a0540a87d0620f41a83d02a1040a81517a0540a87d0601041e8c506a0542086d02a0548081402a0541e84102a1f40a83d02a0f40a8f10520f4125410d9c141f0020540080102a0040a8010020040080102a0040a80c04a0040081902a0040a80102a004008150020040080100a00402819002104008150020540285500205400801003d049680500201420801032004008050020140a801032014108050320329e814e032280120200400801002004008ad002164008590020542c86d1ab8c4008010321640080105a004008010020043e800072160248050020140c80108200400801e824b402855002014208010324b4968010020043e80102a1644a8050020143e8010320146a8050aa354148050820f4208010321640c80503235430859223dd = true := by decide +kernel
theorem c12 : R 12 4 0x20040a8140b20040aac95920040a8015920056480193a0064e801592005648010620302a8015920040cac9002054008150020540a86d002054068610020540080102a0502e8010020050294100a00402819002104008010020040280100a104008190020040280100a0540081900a0840283100206402819019557a502a1b40a81502a054368159a20b40a82502a0540ccd102a0541681504a1b40a83d0da0540c81502a1f40a8bd07a0541e81902a2043e81507a0541485507a2541681907a064125511dc0a04d02a0545e81502a0541689502a2543003102a0540c89502a054168140380840a83d12a0540c81502a1f42c05107a1541e81902a2044a8810fa0541e81507a2540a8190521541e8190c15344a7113ec00815028114008150020540080102a0040a8010020040a80102a030168010020640a80102a0040a8010b20040a80d02a1844a80102a0140a83d0da0040c8150320040aa390020040080105a01400805032004208150820040a80102a0041680102a0100c80102a0142083d0820040c815032004008050020140a80103201402805032032a4814e1c40 = true := by decide +kernel
theorem c16 : R 16 4 0x2017a48050720141c80514a01452805072144468050720342a83900a0141480500a0140285100a0341e8058a20340280500a0140280d00a0342a80502a0340280500a1440280d07a0140a80d00a14560add01a1540285501a1447680d07a0342a8548131780500a154028390720141c83914a2941c83900a0741c8050720e4008050620140280500a1540281d00a014068550320140c80500a0a7a294100a0040c84100a0042081900a00402819583574028190320340c80503201402405654028051f20140280500a0740280d07a0140a80d0f2014208050720142a8a510a014528050720141c8050aa0744680d0720341e8390720140a82512a0142083900a0140280501a0140683d00a0540684100a0140281d00a0341e80502a03402851582b74068f100a0340e82501a0f40682507a2f73702a1b43606502af640a8bd02a9d40aa7502b56416a7502a2541206102af640a8197b20540a82d02a0943681502a0543e8140d20f40a83d0320544087d02a0f40a83d0da0540c8290aa0f44a82d0320f40c824ab29e = true := by decide +kernel
theorem c20 : R 20 4 0x40087d0020e400839002294008a50020e4008390021f4008310020e406839002294008010fa0040080100201402a950fa0140c8010820040080106a0040280161a1f4028410020640080100a0043e8050021f40287d0020640280101a0140287d0020640281d07a0f44a8050320043c8050320341ee9a0740e88d03a0741081d0420741088d03a0e41088d03a0941081d03a0741081d0420740eaa558ab141081d0420741081d0421e40e8390422340e86111a3741081d042074308210720747882111a3506e82123a0741088d0422341088d0720844688c82b178051e20141c8050720145280514a0141c80505a0e41c8050aa144b88050720341e8390720140a8550da0140282900a014028050a20140683d00a0540685500a0b40280500a0140680501a0f40281501a1540285900a0142880501a0f40281501a1540285901a14560add01a1540285905a5b4068250a20942a86d01a154288ed01a1541e86d01a1541e8962b40282900a344028f900a2140288500a6240288500a0a40e88d00a3440683d10a214028150521b40280500a0140e82900a0341480502a034148050320140280500a0a40e80501a0f4028150521b40681900a2040280503a0140683d00a0540682900a06428bdd652034148050320340c81d04a0340c83d0320341483d0dbe8 = true := by decide +kernel
theorem c24 : R 24 4 0x40283d00a2940283d00a294028a500a0e4028a50081b40e88d01a2940683d0720e40281514a2140280500a1540281d07a0157880d07a0140c80500a0140283d03a1f40280d07a0140a80d0320144080500a0340680d07a0140a83d0da0341e8050320340680d07a0142c80c0320140c81d0320741280d0320f40c80d07a0f436ffa014128050720142a8390720145280514a0141c81d11a0341c80d0aa0e41c80502a2945280d0aa0e4028040da0140280500a0743e80501a0f40219501a0140280500a1540280d61ab140680500a0140680d01a0f4028150aa2540680501a0340685500a0b40685500a1540e81d0c20341e80d0aa1520cec60140283d00a0140280503a1f40280d07a0140a83c322034248050820141c80507a2945280514a0141c8050720142a81d11a0341c80d07a0e41c80502a294528050820e40280500a0d40280d61ab140684100a0140280d01a0341e80502a0f45e80d00a0340680d07a0141680c02a0140e81d04a0341e80d07a0f45ef760740e88d03a0741081d0422340e82111a0741c82111a0741282103a0740e8214020740eb0e1620841c81d14ab156282103a0840e82103a184108a503a0e41088d03a184468dd0420741081d1f20841c81d1e2084468d41c20848e81d0422341088d0422341c839042234528a50422341c82111a0844688c82bc7 = true := by decide +kernel
theorem c28 : R 28 4 0x107a0f4b283d07a0d4148e904a3a41e83d07a3c41e88d07a3a41c83d14a314428e907a0d41e8e907a3a45283d072316268e907a234308e9072150ac8c43ca3a4628551d2232128e918a0e4a303a0748e81d03a0840e82103a07412bb9c6a0840e81d03a0840e82103a0844681d07a0844681d1f22346e82103a0840e82103a0847481d07a0844681d0c22346e82103a0840e8610422340e8550422346a0e51184741088d03a0847482111a0844688c84a0844688c85b4e80504a0141c8050720145280514a0141c8050720142a81d11a0341c80d04a0e41c80502a2945280500a0940280500a0140e87d00a0341e80502a0340c8050820140280525a0140680d61a0341e80502a034208050320140281d01a0341e80502a0341280503203428ac101a0940282d01a1540281903a0640e82501a0641e81901a094124221540682501a0e40683901a294068a501a0e40e83901a1840e8251181c40683903a0f41c83901a0541c83901a0341280d01a0740681d0fa0340e83d01a0540e81901a1040680d03a0340e80e16a0741e80d02a0742080d0320740681d01a0741e80d02a0741280d0320740681d07a0341481d0c20340c81d0320741282481a0740c83d0320741283d12c40 = true := by decide +kernel
theorem c32 : R 32 4 0x80d04a0341c80d0720345280d14a0341c81d0720343081d04a2304e80d02a0e41c81d04a2304a80d02a0e41c80d01a0940680d03a0340e83d01a0540e83d01a0540e81901a1040680d03a2340681d07a0340aaf103a0f40681504a1b40e84101a0640e80d03a0f40681503a0f40681504a2540e82501a0640e82501a1540e8250a05a40e86101a0640e81907a0640e8250492340e81907a0640e8250493e9e101a0940683901a0e4068a501a2940683903a0e410a4103a2340683903a0944607501a0541c83901a0343080d01a1440681d01aa540e83d01a0540e81901a1040680d03a0340e83d01a0741e80d02a0742080d0320740681d01a0741e80d02a0741280d0320742882903a0942882d0a29040681903a0640e82503a0641e81903a0941244a0fc0680d0c20341c83901a0e41c8a514a0e41c82103a0e40681c0f20041c83901a0340680c10a0354a80d52a0340e8610320340c80d0182250294152a01400819082014028010820640280101a064108050020840c81901a0640281901a03222bda0740e91d03a0741081d03aa56068211d20741cbb9c6a0840e81d03a0840e82111a0741083903a2941088d03a3e4468dd0420741081d042074108a503a0e41088d03a184468dd0420741081d0c20841c81d0aa084468d41d20844681d0423a41088d042234748c50422341c8390422341c82111a0844688c85bc7 = true := by decide +kernel
theorem c36 : R 36 4 0x20740e0d103a075c481d0422340e0f92384141081d0423c40e8390420740e81d7127b4968214020741083903a2941081d0420741091d03a1848e8dd042074108a503a0e41081d0420747c821072e2480b89c620741088d03a3e4308e50420e44683903a404308bd0422341088d0423c41091d0424741cec60543681510a050628151a2054688153120b442814192090488151a20540a82c1620541e86d02a0640a8150fa0506683d02a0f40c8151021f40a83d02a1b41e86d02a064140b90780841681907a0641246d4440a0c102a0e40a83902a2940a8a502a0e42c83902a2541208d02a0e40a8150da0540a87d02a0f40a83d0320542081502a1f4ac81507a0544a83d0820540c87d02a0f40a89507a2540a8190482d41e8950b20641e8190491a57f01a094068d101a3e40688501a2140698903a214060a903a094460a101a054688d103a0944609901a0544288501a034280a501a0340aaf103a0940681901a0340e80c15a0741e80d02a0741e80d02a0740c80d1020740681d07a0340a81d07a0340a8250da0741280d0320741480c17a074148502da0700e80d0320740c83d032074128249220740c83d032074128249fc82 = true := by decide +kernel
theorem c40 : R 40 4 0x20340686101a1840682501a0340e80d03a0340e83d01a0e40e81901a0340681d01a0740681d0720355282554a0742480d0320343080d04a0744680c1ea0744680d02a094e281d0722341c80d02a0945e80d0320940e80d03a0340e84501a0e40e80d03a0342a81d0720348081d1f20340e83d03a1840e861073c780d0c28e40680d03a0340e80d03a0f40683903a0340680d03a0340e80d03a0e4068a503a0340686101a0940e88d0183c40e88d01a0940e83911a0e4068a504a2940e88d01a1840e80d03a0340e8a501a0e40e80d03a0342a81d0720342c81d0c20340e83d03a1840e8610735980d01a1840680d01a1840686103a0340e80d03a0f40683903a03406cca1720740681d01a0741c80d14a0740681d01a0740681d14a0341c81d01a0748e80d1f20744680d0c20741c88d0720355286154a0744680d0c2074068f103a0e40690103a3e40681d07a0747c81d1f20e6c903a0748e81d03a145a29410420741083503a0e41081d03a075c481d0422340e8f911a3741081d0420e40e8a50420741081d0422340e86111a3741081d0422940e8390420746a81d0c20841c81d0b20844681d0422340e8610c23941083911a0e40e8610c23941088d042234108350422341088d073a6 = true := by decide +kernel
theorem c44 : R 44 4 0x4308602221841288c2022341288d18a0941c88d04a3e41291d1f22341288d0720945288d04a2343088d0c2234528610722343088d0c2394468390c2434468dd0c22346288d1ba2346e83928c0680d1f20340681d01a0740681d07a0340a8251ea0742480d0820343080d0c21846e80d0c20341281d11a0807e81d11a0341a8251ea0741e88d18a0340a82512a0342082501a0340e80d03a0340e83d01a0540e84101a0740681d01a0741e80d02a0740681d01a0a40e83d01a0b40e82501a0741e81d04a07412824b1be880d04a0343080d01a1840680d03a0340e80d03a0f40683903a0340686101a0940e88d01a0940e83911a0e4068a504a2940e8f911a3740682501a035c49ed25a0740681d0720345281d01a0740681d01a0745280d0720740681d0a04840e8390a20b40e0250a20741e81d1f20747c839bd40686101a0940680d0c20340681d01a0740681d07a0341c81d01a0343080d04a144b880d04a0741288c0e20341281d0722341c80d0720941c80d01a0740681d01a0741c80d14a0945281e1842f40e80d03a0340e8a501a0e40e80d03a0341481d0720348081d1f20340e83d03a0940e82507390 = true := by decide +kernel
theorem c48 : R 48 4 0x20340682501a0341280d01a0340680d01a1441080101a1140680d01a0341280d03a0340681d04a0040681501a0741281901a0640680c232814a0805002064208050021040c8050020340c82100a004068150420640c8050320340680cb72eb80d1f20343080c1da1846e80d04a0744680d04a0703c88c0ea0341c8250720702a88d1ba0341280d0184308411501a03428b452820740681d0520341c81d01a0340681d01a0740681d0720345281d01a0742881d01a0745280d0720740681d0a04940e8390a20b5001e90a00a42881d0520728081ca020e77901a1840682501a1840682503a2340682503a2340682503a2340682501a0347c80d01a0740681d7720340e8257738d40e80d04a0340681d01a0740681d0720345281d01a0740681d01a0745280d0720740681d01a0a40e83901a0a40e82501a0741281d04a07412839a1c0686101a0940686101a0940e88d01a0940e83d11a3140682503a0f4468c501a0e41283901a0347c80d01a0740681d01a0741e80d0720941c81de9c3140680d03a0340e80d03a0e4068a503a0340e80d03a0340e8a501a0e40e80d03a0341481d0720341681d04a0340e83d03a0940e82507390 = true := by decide +kernel
theorem c52 : R 52 4 0x21509412d0aa0a42a8290c0494308290c20a4788291e2594148f8242184148610521542a9710aa1842a8610aa184728c555a154308390aa184728550c23941c7e60341280d04a0347c80d0c20343080d04a0748e80d0c20340a8250da0340685101a0741280d03a0940681503a0940681901a0340e80c2320740681d07a0340a81d0320344081d01a0740681d07a0340a81d04a0340c81d01a1540e83d01a1640e86101a0640e81907a0640e82503a094125e1c84308241b2094460a104a2304c82510a230308251f20948e10c22a4747c91d2ca3e44291d1f24743088d0c2234688613122343088d1f04b4468851f05d48e0311f22346288ca0a2328288528c068f901a0946a0d501a1840e8611182740682503a1844609501a0e41283903a184468dd01a094068614720340681d0184240e80d03a0f40683903a0340686101a1840e0d101a1840e88d01a1840e83911a0e4068a50c22140e88d01a1840e80d03a0340e8a501a0e40e80d03a0309481d072030b881c05a0340e83d03a1840e86107414 = true := by decide +kernel
theorem c56 : R 56 4 0x40682501a344068f901a2140688501a6240e88501a1840e8251184440e88d01a054688d101a0342880d03a0940681503a0940681d04a0341a80d01a0740613d03a0f40681503a0340e86101a1540e80d03a0f40681503a0340e82501a0a42882901a0540e80d0aa0743080d0aa0741283d0db9080d01a094068390720341c83914a2941c8390420340e10103a0041c83901a0340680d04a0340681d0c20040681503a0340681d04a0140683501a0309ea052820140080d00a0140080d00a0140080d00a0140082104208406805062d580d01a3e40680d03a0340e83d0625740681503a0340e8250923740683501a0e40686114a214068a501a0e40e8390404e40e83d11a314068150720e40e88d01a0d41c83901a0d41c80d01a0740681d07a0340a81d01a0741280d06a0740681d07a0340a81d01a0741280d0521447880d02a0740682903a0940682903a097a8fce184301350c20944613111a094468c504a0e4468251f20948e8f911a0944683904a294468f911a1844686111a2943083911a184468611ca2341c86121a2346e8f911a314468dd11a0e4468dd07267 = true := by decide +kernel
theorem c60 : R 60 4 0x1002404008390020e4008a5002294008390020a41c8390021640087d0720e4008150b21b4289710020e40080105a004008010020043e80102a01400805032004ca80100200400b490021f40081500a00402bc9002064008010021f40081500a004028590020640285100a164008190520640283d0a20a40285907a1b4008190fa064028190a23b86b0021f4008d10021f400885002214009890022140082d0021f4428850020543e86d038344008d10020040080125a0743e88d2b20040287d002064008010020043e8010fa0040a87c3a201400805032004208010020043e80102a1f4368050020143e8010320140680505a0040c80507a034148050820f4208010321f40c805032072af052000a08010720041c80114a004528010723548e8010720142c83900200416801002004008010fa000d085836a0140080500200400801692dd402855002014008010020043e80102a1644a805002014008051aa0142c8010b20142a8d50520141e8010b20146aa419c4009010020e400839002294008a50020e4008290720e4008590021f41c8390020542c86d0a25c40083900200416801002004008010fa0040a8050020140c801082004008010020043e80102a014008050820040c8010043240087d0020542880100a1640081900a1440a8050b20040c829032014128510520142c83d0da0040c87d0320140c8511dc40 = true := by decide +kernel
theorem c64 : R 64 4 0x2004168011a2000a480110a004428013120044280105a0041688510a0040a82d12a1406c8011a2004008013da4b42882c1482c40080505a0040c801002004008150585340087d002054161d100a004028190022040087d0020043e80102a0b436805002014168010320142880505a0040c8050521442a80505a0f44a8010320b40c805032142b30d6000a28010720041c80114a004528010720041c8010b2004128390720040a8590da3506a8010720040082d0020040080102a5040087d0020542c89500a0040281900210400801002004f692d0021f4008150b21b402855002014208010320043e8010021f4008150b22540280100a1640081900a35402859002064028251aa0a40285907a1b40081904a064028191a958905002404008390020e4008a5002294008390020e4008590021f41c8390020542c86d0a25c4008390020041680100200400f450021f4008150a200402819002104008010020040087d0020540280100a104008190020040087d0020540280100a1640081900a145948050b20040c80504a144148050320f40c8010821f42080503214477052004808010720041c80114a004528010720041c8010b2004128390720040a8590da0748e8010720040082d002004008010021f40081500a0040281900210400801002004f68010fa0040a8055e200402841002064008010021f40081500a00402859002064028516520142c8010320141280d0520142083d0820040c8250320140c81d0c41f = true := by decide +kernel
theorem c68 : R 68 4 0x80105a004688012020044280110a004c480105a2144280110a0040a82d12a0347c8011a20040080105a0040a8010020341680100a0b4008190020040087d0020540080105a01400805032004408010fa0040a8010020140080505a0040c8050520040a80500a0141683d12a0140c80d0ab85801002404008010021f40a95d0020540080100a004028450021040083900216452885002294008390021f41c8390020541c8390020e4008310587840285500a0e400841072004008010fa0040a801002014008050820040087d0020540080100a0040280100a0940081500a01402815c7201406829d340082d00234400901002214008d10026240081505a1c40e91d002344008010020040082d0020540e82d00201416801032004008010020b40087d0020541689500a00402819002204008010021f40081500a0040282d0020640280d00a0b41e8950020640283d01a0a40081905a0640281903a1873700200480801002004008010fa0040a82d0da014008050321140c8010820041c8010b22944280114a0041c8010720041882c2a20043e8390720040a82d0da0142a80d07200420839002004008010021f40081500a00402841002064008010021f40081500a0040282d0020640280d00a0b41e86d0020640283d01a0a40081905a0140c81d04c2a = true := by decide +kernel
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
theorem c72 : R 72 4 0x41083900a0e41c80514a2941c8a514a0e40085105a0041c839072084108502420e4028210a200400819082144028010a20b40080502ab0428ac100a084068290320140c80101a05400ca125a1040c8010020840c82100a0540c801032b062c82103206410820e2b388582e05d42c82d0b2254168390b20b0f4855052154169010524041c82d14a404168f10521548085914a1641c8590b21542a8550b21846e855072154868390b20e4b8add0aa1548685921a184308e53940082d0020e400839002294008a50020e40082d0b0554008150720e4008390020541686d0a03a4008390020042c8010020040a80102a0050280100a0840281900210400801002054008150020042880100a10400819002054008150020040280100a0b4008190a20942882900a0b41e86d002064168190a35742880505a0f4368010320140c850ae44080105a0041c8010720045280114a0041c80102a0e41c80102a29452801072004168501c20841c80100216400801002054008150020042880100a06400841002004008150fa574008150032849680100a35402841002064008150020540080100a1440282d002064028250a20a40282d07a1b40081902a06402c590a2014168010321440c850ad435 = true := by decide +kernel
theorem c76 : R 76 4 0x4028f100a344028f100a2140288500a624028151e22f40281510a2140688500a154068551f04b4028d100a01402161078594028150a2084060bd00a0342a8050320140280502a0140a80d1a85f40680501a0640288100a054028150a20140680501a1540281901a1541e89500a0640a8190a2f759480d0aa0140c80d0320342a854e4c1480500a0a4028390720141c8050720e4028a510a2941c80100a054008390720e4028050184a41c80500a0140215d0020140a8d50420140685500a014068290320140c80547200400851032104028050020140a80100a0540685101a0142080d082064028190020040281900a0140a81900206560b2900a0640c805009c87d100a084148050720e41083907229452839002144168010720e41c81d0422341085024a0e402821042144768050021441680100a054108510520141080d052064028191aa140be80101a1f400a052820642080101a0540084103200400821032084028310320040cac1aba0841088d03206410820e3ba680500a3c40280500a0540281501a0840680501a1e40284100a0e40285514a214028a500a0e4028150aa254028350720e406839042470bc1ed01a1840283900a1041c80500a0140a83d2ba0140a80d0420340280d0820140281500a0542880501a0140680501a0a41e86d00a05428ac15ba0341480501a03414828e33dd = true := by decide +kernel
theorem c80 : R 80 4 0x8010020a4008390720041c83914a004001890020e41c8a50720e40080d072004008010006140080102a004008290020340280100a0540c8010320040082d00200400a0528206420801002004208190020040080506206400819003557108010320040c81900b2d8010020540081502a254008150020040a801002014028050f2004208010720040a8a510a0040a81512a0040a8390720045280102a0e6268010720042c80507a0141c8010820e4008150020540080102a0040080d002014208010024040081500a0f4008150020940080e1a43340280100a0140281500201406829e940a81512a0544a8150720540a87c3120f41483d02a0541c81514a0540a90102a1840a83d02a054528150721841c81512a1846e815072056b08390c20543081507a056b08610aa0f45e85507a184729ca0040a81512a0040a8390720040a8010720041c80114a004528010720041c801062030768010720040a80102a0304280102a0140a83d0da0040c8150320040081502860400801002814a08050020140c80108200400801002014008050820040c8010020140280502a0040c805042014188010320140c80caf3c7 = true := by decide +kernel
theorem c84 : R 84 4 0x80102a0041c80102a0e41c80102a05436801072005528010220041c80102a0e41c80102a0307a8010720040a80102a004008150020040080100a004028190021040081500205400815002054028250020540281507a1b40081902a06400801002d240080500201420801032004008050020140a8010320141080502a0040c8150320140c80cb043580102a0041c80102a0e41c80102a294528010720045280114a0041c8010720041880c1e20041c80102a0040a8010020551c8010020050280100a004028190021040081500205400815002054028250020540281507a1b40081902a064008010032840080500201420801032004008050020140a801032014108050620040c805032032bf07e0040a80102a004008150020040080100a004028790021040081502a1b4008150720e40083900205452885002294008390020e40018d00a0f4028390021041c80102a0040a8012020040a8050820f42080102a0040080100203586ac500a10400801002014008050020140280502a0040280d06b9b8150da0541c81502a2540a8150fa0541e81507a0640a8150720545281514a0541c825072054368251ba0541c8150320e40a8152020547c81507a0540c87d02a0f40a83d02a3c41483d17a0a41e82534a7d = true := by decide +kernel
theorem c88 : R 88 4 0x40281500a0540281500a0540281500a0540682500a0d40683d00a1040a84100a0147880500a0340280dc7a0140687900a1040283900a0a45288500a2940283901a0e40e19901b8f412d6500a1041c80500a0340280d00a0342080501a0140680501a0140680501a0d40280d01a0d41a729c2c0a81517a0540a87d02a0f40a83d35a054208150720544a8a510a054528150721f41c83034a0f4628350720542083902a0543e81507a0541e84102a1f40a83d02a0f40a8250520f43682d07a092c69ca0040a8010720040a8390720040a8a514a0049683925a0045280114a0041c80d1f20041c80502a0e4008150020540080102a00400801002014008050020040a80102a0142a80102a0140a83d0da0040a801002005a4b7500a004028010020040280100a0040282100a0540081500a032c4e160040a80102a004008150020040080100a00402845002104008150720e40081514a29400839002054528a5002294008390020e40083100a0f4028390021041c80102a0040a80504a0040a80502a0f43680102a00400801692dd40280100a10400801002014008050020141080502a0040280cb0b9b = true := by decide +kernel
theorem c92 : R 92 4 0x40081500205400145002054068150483040081500a0541e86d002054008154720040a8010020040a8050020540283d002104008150723440081514a214008a50020e4008390006b40283d00a0e4008410720040a80102a0043e80102a0141e80102a0142083dc820040a801002014008050020140280502a0040280cb33e880102a0040a80102a0543680102a0341280102a0140a83d0da0040a8010020540a1bd0025040080168a5040280100a0f4008410020e40081514a214008a50020e4008390020c40282900a0e40084107200400801002014008050820040080100a0040280100a0840283100201406595bd40081500205400815002054008150020541082503a0d40283107a1b400815002004808010020051680100a004028450021040082d0020b4161c10020b4008310028b416a2d00a0a40e1990021041880100200400805002014208010020041880500201400805042474028310020c402820b239080102a0040a80102a0040a8012020040a80507a00420815082004008150286e40080100200406a9581a0143c8010820041c80102a2944280114a0041c801072000ce80d04a0141c8010820e4008010020040280100a10400801002014028050020140280506a0040680d06b59 = true := by decide +kernel
theorem c96 : R 96 4 0x8150da0541c8150720545281514a0541c8250720d4368251ba0d41c8150820e40a8150da0540a82502a0940a83d02a1040a8150fa0541e81507a1040a87d0520f41483d02a0941482512a0a4128251b27d80102a0544a80102a0e41c80102a050c88010720041c80114a004528010720041c80032a034128050720040a80102a0543680102a0040a8010b20040a80d02a0944a80102a0140c83d03200420815082007ac80102a0040080100205406a9507a004028190021040a8410020040087d00201400af100a104008190020040280500a0540081900a014020350020640681901a0d9310020540a8950020541c839002054008390020e4008a5002294008390020e400c5101a0940083900205400815002054008150021640081501a0940081500a0641e8190021040a8410020040a8150da004a08010025040080deaa00402819002104008010020040280100a104008190020040280100a0540081900a08402c510020640281901a0d86b02a0545e81502a1f41894107a0d41e8c502a0541c81517a2944281514a0541c87d0720c0d283d18a0d41c83d0720541c8150285040a82502a0f40a87d02a0f40a83d02bd241483d0da0b41e824b3a72 = true := by decide +kernel
theorem c100 : R 100 4 0x4008150020540081502a2540081501a1840081500a0541e0590020640a819002054008390020e4008a5002294008390020e4008310181e4028390020641c8010020540a1d500200400a0528201400805032004208010020040080500201420801032004008050020140a801032014108050620040c805032032d6f4a054368150720541c81514a054528150720b41c83034a0903a8350720540c83902a0545e81502a0b40a82902a0f40c8150820540a87d02a0f40a83d0820540c87d05a0f41483d0da0540c8550520a01e82d0320a40c824b52bf80102a0544a80102a0e41c80102a0545e80102a0e41c8010720045280114a0041c801072000d080c1f20041c80102a0040a8150da0040a80102a0042c80102a0341280102a0140a83d0da0040c8150320040a80102a050e880102a0040a8010fa0040a8050c20040a8050320f4ca801082054208010020040092d00a0f4008050820040c8010020140080502a0040c80500a0101c8010320140c80cb4ce580102a0544a80102a0e41c80102a0547a8010720041c80114a004528010720041c80106a034128050720040a80102a0040a80102a0043e80102a0341280102a0140c83d03200420815082004008150020040080101aee4008050320042081508200400801002014008050820040c8010020140080502a0040c80500a0141a8010320340c80d06c35 = true := by decide +kernel
theorem c104 : R 104 4 0x2054368150720541c8150da2944281514a0541c8250720544a82412a0541c8150320e40a8150da0540a87d02a0f40a83d0320542081502a1f40a83d02a0f4208c50820540c87d02a0f40a83d12a0540c8550520f0228290320f40c824b82eb8010620c0d280102a0e41c8012820c4a08010720041c80114a004528010720809880107201418839002164008150020c40a86d00205410a410020540283107a1b4008310020042c82c3ba0040080145b9140280100a004008010020040280100a00400801062014008050020141088d00a0c40083100a082def1e0040a8310da0040a8310da004188010620042c801062004168010620041882c2a2004188201fa0041880102a0040a80102a0040a80102a0040a82104a0741a8050620f4368010320540c801002164008010028b4008050020140c80108200400801002014008050820040c8010020c40280100a0c40081900a084468050620040c8310320140c820b6c4b8310da0c41c8590720c45282d14a0c41c0800f86a41c8280820e4188390586b0e282d0620b516831050674148310b21642c8310a86341485905a0b5748290b20a4168542f07b41404105878414138b627d = true := by decide +kernel
theorem c108 : R 108 4 0x80102a0041c80102a0041c80102a0e55280102a2944280114a0041c8010720041680c2120041c80102a0544a80100200400815282004068150020140a8010820040aa39002054008150020340080502a0042080102a0040a8010fa0040a80507a0040a8050820f42080132a054ca8010020140080502a004208050a2014168010820142080cb9c3581517a0541c8150720545281514a0541c8590720b0da86020a0b41c8150287440a8150b20543081507a2540a84102a0543e81525a0f46281507a1040a9950fa1641e85907a2540a8410aa1542a0490b21042a8410c1725690020540a1b10020541c839002054008390020541c839002054528850022940083901a1840083900a0541c80102a0040a8010b20040a80d02a1844a80102a0140a83d0da0040a80102a8e400801002004168050020140080102a0040a80105a0040a8040da0040a80507a0040a801002014008050020140280502a0040a805019718130020540a8950020541c8390020540a8bd0020e40083900205452885002294008390020e40081501a094008390020540081502a1b40081500205400825002054068250020540281907a0640081902a064010d5002054008010020040a8050020140c8010820542080100200400805002014208790820040c8010020140080502a0040c80500a0140a8010320140c80d06c82 = true := by decide +kernel
theorem c112 : R 112 4 0x1002054008d10020540a8bd002054688850020540a1bd002054428850023440098900234400859018434008d100205400815002004008150020340a80100a054008190020540a895002054068610020540281507a2540081902a0640081500205400bc10fa0142a80102a0140c83d10200440815102004008050020140a8010320146a8050b20040c805032032ed1b20040a80110a0040a8150da0040a8851a20040a8143720044280110a004c480110a0042a80d1f20146880102a0040a8010020040080d02a00402815002064008150020540082d0020540281907a0640088102a204008010020040a80dc920f4028190022040a8810020040280500a0540081900a014028550020640681901a157fd02a050a48151f03140a83d17a0540a8bd02a1f40a1bd07a050dc83d2ca0557c81510a054c487d10a400e283d2ca3c4688155f22143e81507a0541e8151f23c41e8bd2020f47c5d51dc0a81517a0540a85902a1840a83d0820540a8150fa0541e81507a6b40aaf902a2140aa510fa214161c107a3141488502abe44287d02a0f40a83d02a1542a83d17a1641e860ba230 = true := by decide +kernel
theorem c116 : R 116 4 0x40a8bd02a0e40a83902c3640a8b502a0e41283902a254128dd02a0e40a8150da0540a87d02a0f40a83d0320542081502a1f40a83d02a0f4208150321f40a83d02a0f44a8150320941483d12a0a40c83d0320946ca7a050ec81510a050ea81510a054428153120b4428303b84608a8311a2050e881502a0541614d0282b0668150781a40a8810286040a08902a0f02e8151021f41683d05a0f45e8151020a0be8280a20b4408291004f2f4aa6050e481510a0545e81510a054428153121809a81510a0f44a88502a054168141503240a83d12a0540a8150fa160ee83d0aa0f40a87d02a0f40a83d02a0a42a83d12a0b44a83d0c17948d02a0541681504a1b40a83d0da310328150320545e8151a2054688154a20b44281439a0904c8151a20540c88502a0543e8143b20f40a83d0320544087d02a0f40a83d0da0540c8291e20f02682d0320f40c824bba9e = true := by decide +kernel
theorem c120 : R 120 4 0x81502a0b40a8250da0541e86d1881940a21d02a9240aa4902b354169290288841220d02a9240a8150fa0511483d02a0f40c81532a1f40a83d02a0f4368150320a47883c3f20b40c83d032092f899e0545e81519205464815ad29140aa4502a324128c902a2541221102a3241e8191920540a86d02a0543e81507a0541e81902a1040a8150fa0541e81507a104de8150321f40a83d02a0f4368150321541483c3ea0a40c83d0320946cb560545e815192054648150da9149481548a054648251920510c8244120546481502a1b40a8150fa0541e81507a0640a84102a0543e81507a0541e84118a1040a8190fa0541e81507a2540a8190aa0a41e1f10520641e8190497b59502a2f40a83902a0e40a8a502a2940a83904a0e40a89504a3740a83902a0543681502a1f40a83d02a0f4e68150820540a87d02a0f40a83d082054e687d02a0f40a83d12a054e68550520f44a82939a0f4e68251b29e = true := by decide +kernel
theorem c124 : R 124 4 0x10020540a86d002054648c9002054008c9002324009d9002044008c900232400831018934008c900a0646480102a0040a80102a0544a80102a0343080102a0140a83d0da0040081502896400801002814a08050020140c80108200400801002014008050820040c8010020140080502a0040c805042014188010320340c80cc03fe80102a0040a80102a0544a80102a0343080102a0140a83c0b20040a801192004648013b20040880119200464801062031228051920040081502895400801002814a08050020140c80108200400801002014008050820040c8010020140080502a0040c805042014188010320340c80cbfb858150da05464815192054ec81516a0546482d1920c1288244820d46481502a2f40a81505a0541481507a0640a84102a0543e81507a0541e84102a0643e82d07a0a41e86d02a0642a8290500f41681904a064125f94f40a86d02b5a52481443a05494815252055ca82d2520511282442a0552483d0329240a81505a0541286d02a0f4369bd02a0543e81445a0f40a83d0320544087d02a0f40a83d0da0540c8290aa0f0fe82d0320f40c824beab4 = true := by decide +kernel
theorem c128 : R 128 4 0x102a0540a81502a0554682551a0541281551a0f40ca8d02a0543681502a1f13283d06a0f40c8150820540a85902a0940a83d0820540c82502a0940a83d0da0540c8250520f44a8290320f40c8251ea7281502a0540a81502a0940a82513a0541e81902a0640a8150da0540a87d1e20f41a83d0320542081502a1640a82502a0f4208150320940a82513a0541e86d02a0641282907a2541481904a3d44e99e0543681502a0566c81502a0b40a86d0489740a83d0329140a8150da0540a87d02a0f40a83d0320542081502a1640a82502a0f4208150321f40a83d02a0f4368150320941483d0da0b40c83d0320946c9f605436815192054648153b20545a8151920b4648310da091248311920f40c8c902a0544a81502a0b40a82902a0f40c8150820540a87d02a0f40a83d0820540c87d05a0f41483d0da0540c8550520a43682d0320940c8251b2bf = true := by decide +kernel
theorem c132 : R 132 4 0x20141480500a1e40280500a01402a1907a0748e80501a1043080d0520141880500a0a40280500a0140680501a0a40284101a0a40283100a0140283d00a034028057921e5e480500a0340280d07a0142080d0520141680d01a0341494501a0a40283103a1040285901a0a402825b241a27d06a0a41a82906a0941a8d904a2746e83504a0641a8191b20a4142850520d41228104a0d41281906a1042a8350c09e43083504a1042a8191da0a41282904a1b4148190c2274148250da1540c8251b22752702a1b44a93102a5740a81502a0541887c4e21f41e81502a2540a86d1f09b40a86d07b294b2ca502a0545e8bc4ea0c5029c906a0541e8150fa0541e81507a0547891d06a0547c87d1dc0a86d02a0540a81502bcc66882d02a0940a83d0343740a81505a0541286d02a0f4368150320540a87d02a2f41e81507a0640a8810fa0541e81507a1b4ea8290aa0f44a8150320f40c87d1ea5c = true := by decide +kernel
theorem c136 : R 136 4 0x4188310b20c41683105a0c4828610620a40c8310820b41630105a0c4168310520a4148190621042c8590b20c4f68550b20a40c8590320b4168290b20a43682d0321542a829c9a414308190b2364cf064384188290620b41882d062864128310520641881905a0b17e82d0620b418a050520d4148190621042c8350b20c42a8350521041a81905a0b4148290521b4168190aa0a41493528a0940c8251b2728550a8bd42a8290aa0a4308250c20a4302dd0523c4128f10523e41286104a184788550aa184308610aa1842a8f90c218462a850521b5c888d11a374308e5119f980508a0a17280500a0140280500a0150c83d03a2340280d032184068290c0b740283100a0142a8445d20140280508a0140680500a6542299500a0140280501a0140682900a0640682900a164148fd00a0140680501a0f40281901a0a40282d01a0340683d28a034148050620740c80504a0341480504bb1 = true := by decide +kernel
theorem c140 : R 140 4 0x100a3e40280500a0140280500a8642a81d23a0340682500a0c4068191f20140231100a0140280503a1840280d052011a080d0320142080500a0142a80501ac357880d0820140c80500a0340680d052014148551b20341e8050320340680d04a0141680d0aa5140e81900a164068190520640285904a3676300a3c40280500a0140280500a5142a81d23a0140682500a0c42a8fd01a0647c80500a0a40280500a0140e80501a0a40233d01a0640284100a0140280501a0140682500a1640684100a0640294500a0740280d0520141480d04a0140c851052ca40685528a0740c8ad0320142c80d0320a40c8050b20946cef20c1848310b20c41683105a0c4a28fd0c2394188290323941881905a0b18682d0620b41882927a0a40c8310821642c8590621542c8290821640c82d28a0b4148590521b4168190aa3b7288290da4e4308190b23653d0620c42c83105a0c4168314323b4188290320c42e82d058c141683105a0c41493d052064189350b21642c8310aa164148190b39341682deba0a42c8290320b40c85528a3b41481928a3b40c8591b272 = true := by decide +kernel
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
theorem c144 : R 144 4 0x1002004808010020040080105a0041882c672014008050321140c80108200400859002004008015720b40082d0020c41634900a154068050321540c8010820040080100200412801062014008050820040c8010020041680105a0140080505a0040c80501a014168750da0141280d0520740c80104ba68012020040080100200400801caa164008250020c42c86d03a474008050323c40080105a004008010020041680068a161aa8050020140c801082004008013da4b4028550020142083d0820040c8010020042c8010521646c8050020143e801032014068050b2ed40282501a0a4028410521040081906a0640e8190022b7d10c0cb19886104a2319488d04a2318a82511a0947c825238c948e82511a3e48e8252e21844686111a1844686123a1847288d2e2435c89711baa14468dd11a374468e511a3744b00a0a40280500a0140280500a8641481d11a014068290c0c540283101a0643080500a1540280500a01406a9581a0340c8050820140280500a0743080501a0a4028590523f40684100a0640280501a0140682900a0b4148fd01a0f40281903a0340682900a0b40683d28a0740c81d04a0340c8290320141682d2dbd2 = true := by decide +kernel
theorem c148 : R 148 4 0x10020a4008021cb364008010020050c85901a184008050321840080105a0041680106a00400801002014008050320042080100200400805002014208790820040c80105a0041a80104a0050c8314320141280106a0140c8290320040c835032004008050020140a8010320140280502a514068190020a7630020b40080100200416801062004008010028640a80d0c2004028190aa00416a390020040080100a00402819002104008010020040280100a104008190020b4008310020b40083100a0a40083500a06414819002654189950020040280100a0540081900a0140281528a0340c8010537a801202004008010020040082d0020c400801432054068f90020140c8f1002004168010020041680105a004008050020140c80108200664b1d0020040280100a104008190020040280100a054008190021640082d00a0a40082900a104148410020641681900a0140281528a0340c80115b8580105a00400901002004008014321f40e91d0020140c85503200400801002004168010620741680100a0b4008190020040080105a004168010b20b1b28050020140c845102004408010020041680105a0140080505a0040c80501a0141682912a0141480d0aa0740c8010eb59 = true := by decide +kernel
theorem c152 : R 152 4 0x8021d20c4008290020c40082d0020c40082d0028641880d04a004188050320a4008010b200400801002014008050321140c8010820041680105a0b47e80105a0041880105a0055c8315720141480506a0140c8290320042083108200400801002014008050820040c8010020140080502a0040c80500a0140a94501a06400835ff4163346ba0b41882d0620a41a8285ca0c42082d0b0d641683105a0c55c34d050c541a8285ba0c42090106a404188f906a0a42083505a0b4148290520b4788290521b542825049814770020c40080106200418801002004008010028641882064a00402819052004188010620040082d0020040080100a004028190021040082d0020c4028250020c4028310521b4008010027b49680500201420801032004008050020140a8010320141080502a514108190022b6b30020c40080106200418801062004008010020050c81501a3e4008050320a4008310020c40080105a00400801002014008050320042080105a0041880105a004188050aa004188050820a4208010020040a80100a00402841002064188190020040280100a0540081900a0140281528a0340c80115ba6 = true := by decide +kernel
theorem c156 : R 156 4 0x418361062161ae83105a0c4168314321b4303310620a40c2f505a0c416830630c84188285e20c40c8590620b42c3690aa1542a8185d22041888105a0b42a82d0521b4168190521541489528a1840c82cc1a8880106a0b1a88010620019a8010020b400831002004008014320540632d0020140c855002164008350021640083101a0b43031d0020d40282d050bb40081906a0640082d472004008010020b40280100a064228190021040082d0020b40082d0020b4023110020b4028410521040081905a0640080100a004028150020640280500a054a280d0320043b12e004188306920041880106200400801002004008015720c4103290020140c829002164008310020c4168fd0020c4108610020c4028310521b4008010b20b1b48010020050294100a00402819002104008010020040280100a104008190020040280100a0540081900a0840283167a0840c800c139b8010620c1a4801062004188306720040080100200400801432054068250020140c8290020a4008310020b4008310020b40083101a0940083100a064148190020042c82c6ca0040080102a0040280100a06400841062104008010020040280100a104008190020040280100a0540081900a0140283167a0340c80106bdd = true := by decide +kernel
theorem c160 : R 160 4 0x4183b5060ec41882d0620b41839d0620a40c8310e20b41882d0627b49638872a2a4a4831052064549010620b4809687825a1be9011e2061708810621041690505a3c416829178b416c82d0320a1d482926a411668190598457fd682d0b20b42c82d0b20b1cc82d0aa0641685d2020b1dc85905a16480b41280de4808f10327c4168410b21642c8593da4b42a8a90b21540c8a90b20642c9050b21542c85512a39498859032154b885526a414b88190b23657b0020b41690d0020b4008010020b400831002004008010a200402819002044008590020b4008590027b4169ed0a20b1c23910020b4028190aa0640082d47200400801002d0416b4100a0040281908a104008410020b40082d0020b4009ed05a7b4028f10020b4028190520640081905a064009050020140080502a0a45e8010320142880526a414288190021d8c30020b40080100200400801002004168010621440080503200424801002004f692d0a20b1c038d0020140c85503200400801002404163a10020b400901058ef40280100a064228810021040082d0020041680105a0b1e2805002014168285aa0040c8050a20149a82926a0141485074a1440c8010eba6 = true := by decide +kernel
theorem c164 : R 164 4 0x2081f08210a2084288210a21d4108ed0a23b4b83dd0a25c41082d0a2094108351da364288507ca144108510421452082105a1441085104a082d08d5042354108d50aa0842c851042354308d50aa144288511da1442c8510a21441285105214476add6c2144288ed5bab74288250a2094768d9c8400831002004188010020040080101a004028310021e41896d0020c4008010020041880101a0c400805062004088010b2004068010020040680100a054008490420d42c82910a7d4f49191626d4349193ca20466881102b48010020040080d06200402831002044008010020040080101a004028150020441885d002004008010620340080502a004088310ba0040080d0020140a8010220841a8354ba934149290322c4329b109a2440c8cd032065690b20b42c82d0b20b42c93905a3b4168550320b42e859058f642c82d0b24050093d1e2064169350b21642c8590aa1642a8190b39342c8592723b42c8550321640c8551da4e42a8192723b40c8591ea72 = true := by decide +kernel
theorem c168 : R 168 4 0x2004008010020740080900200400801012004008010020540480101200400801012004248010120140280100a05404801022014528c12aa064588650d2134488046220644e8190323b80d04a0340680d01a0340e80d0c20740c88d03a2340683503a0940683501a0341280d01a0740681d0320342081d04a0340e82501a0d40680d03a2340681d0820340c80d61abc40e80d03a0f40681903a0341481d04a034148251b21442a80d0320740685503a09428569a740a8bd02a0e40a83902a2940a8a502a0e412839059024128dd06a0e41e8190720540a86d02a0543e40504a0d41e81902a1040a8150b20541281507a1040a8190fa0541281507a1b40a81904a0a5608547ea0a40c8250320946cb2a161f482d0b20b42c82d0b25b4163f91d8f74168550320b40c3f90b20b1fe85905a161f8a4127a1540c3ed0821642c8590b21542c8550821640c8590b23b42c8550da1640c8551daa45b08550323b46c40122a93 = true := by decide +kernel
theorem c172 : R 172 4 0x200400859002004008010020040280d002004008010020040e80100a00416801002004008050020140082d03a034028010ea0b31681d01a0a4028010ea0b47a8191421044c8650ca1344885462a064c68190329381517a0540a83902a0540a8250590641241506a0f40c83902a0543681502a0940a82502a0f40c8150820540a87d0b20f41a83d0820540c87d0520f41483d0da0540c825052158768290320940c8251b27d80d1f20340687901a0340681d01a1840e84123a0748e80d0520741280d06a0340682501a0340e80d03a9040684103a0340e82501a0a40680d0f20744680d01af2562b9903a0356281d01a0741e80d0820740681d0c2034148d50aa0342081d01a1540e8611a95b40e82503a096c9002004188010020040080101a0140080502a024008110020040080500202400811002004048010120040480101200408801012134268040da304aa8191621943484d41a0663c81903246 = true := by decide +kernel
theorem c176 : R 176 4 0x200400801002054008010020040680100a054008110020040a80108a0040080100a044228010020040080d08a004028150020440a8710020040280100a0540081102a1c40680500a0540064907a3240c8a10829343286909a2440c961032065ed002004008010120040080101a1540080100215400801002154048010020040080102a0040480109200404800c3a0340280100a05404800c8a014428c1132064588650d2134488046fa064668190327280100200404801012004008ad0020040082901202400801002004008150120342c8010120043a8010020040081500202400875002024008ed01a0140080502a0240063d00a0e40c8a10822643286909a244023790325840c8196540682501a0340680d01a0740682503a0644681d11a0340a81d04a2321280d06a0340686101a0340e80d03a0640684101aa560680d01a0740681d0820340c81d04a0340e82501a154128d903a0340e83d01a0640e80d03a0940682904a36428a4101a0640e80d05207412850ae364 = true := by decide +kernel
theorem c180 : R 180 4 0x20543681502a0540a81505a0543682485a0541e81918a0540a89502a0543e83107a0d41e81902a1040a8150b20541281507a1040a8190fa0541e81507a1b40a81904a0a41e86d05a0641e81904a364e501a1e41242901a0340680d01a0740682503a0644681d11a0340a81d04a2321280d06a0340686101a0340e80d01a655dcf6103a035dc80d01a0740681d4820340c81d01a0741280d0aa0946c81d01a0741e80d0320740681d04a034148514820340c81d01a0a40e8250a15d40e82503a0970b0020a40080106a004008010020040680100a05400879002154008010020042a80101a1540080105a0543680101a0140a8010020140080502a0042482d2da0342880502a0043a85510a7d4f49191626d4349193ca20466881102ca8010020040080d02a004008010020040080101a00402815002044008150020040082900a0440a8010020140080502a004088150ba0340280502a00326a5d49a0f494819162194d884d122064668190327d = true := by decide +kernel
theorem c184 : R 184 4 0x40280500a0140280501a0940e80d00a054028050520140280d00a0340280d02a0140880500a0340280d00a0340a8050220340280d00a0340a8050220340283101a0541084906a17412075032284208990ca1a4268910322740c8196ac0280506a0141080100a0140280506a0140680500a0121a80500a004048010120040481d002024028110181e42684d0326e4208990ca1a4269fd0322740c818fcc0280500a0141480501a014108010020140243100a014008090020240080903a004048050221342680c48a064dc8411321943484d3fa0644e819031d880500a0140280500a0341281d00a1f40a80500a1540280501a0140680501a0c40281100a0140680501a0140681500a0440680501a0140681500a0c4068050620341a8210920d42e824482064508411321943484d77a0644e819032d5 = true := by decide +kernel
theorem c188 : R 188 4 0x40282900a0141a80500a0142882101a0140643500a1e40285500a014028d50aa0140685500a0342a8050220142a854872014028110aa0342880d00a0340a805092034288ed01a0c428874112214fa9e92322c4da869232794408cd102205d700a0140280500a0141081d01a0140683500a044028050aa1521c80500a0843a80501a0140880d02a0140880500a0340280d02a0140681500a0440682101a0142c80d02a0145680d0422340682d042120428390326e4208991f09b4269fd0325840c8198bc0280500a0140280501a1840e80d00a0d40683500a0441a85d00a0141480500a0840280d00a0340a8050220140280d00a0340280d02a0140882100a0340280d02a0140880d0420c42480d06a084248350ba0903e8191421044c8650d21344881913a0640cc8a0140e82903a0741081d03a0240e87903a014028050420140681d0fa1440e8010120040481d0020240e81d04a0040481d0f20804084d09a0648484129a1943484d09a0644e8190323b = true := by decide +kernel
theorem c192 : R 192 4 0x20140280500a0140280d04a014068050220540280506a0140280d00a0340280d02a0140880500a0340280d00a0340a8050220d42e80d00a0340280d02a014088350e20340283101a054108490482540c8a10822643286909a2440c89d032065ed00a0140280506a0140280d04a0140281102a0140283500a0140680501a0140681500a0440280501a0140680501a0540281106a1c40680501a0140681500a0441a87101a0141880d02a0843a8244120645084149a1943484d1220644e819032f680506a0140280500a0140645100a0140881500a0141044d00a0140280d0091540680501a0540281101a0140680506a0340a8050220d42e80d0411940681504135412091182a240c8b10ca1a4268910320640c8194f40280500a0140280501a184028050220540280506a0140280d00a0340280d02a0140880500a0341280501a0141a80d02a014088350e20340280d00a0d40681500a0441a87101a0823080d02a0843a82411a065588415121943484d1220640c8190330c = true := by decide +kernel
theorem c196 : R 196 4 0x80506a0140280500a0140647500a0340281108a014028208e20140683500a0442280500a0340247901a0540281101a0140680501a0540281101a0141a80d02a0126e80d0414b40683501a0d41a85d048284609550322c43286909a2440c8190320661900a0140280500a0140686100a0340281108a0140283500a0140680501a0540281101a0140280501a0940280d02a0140884501a0141a80d00a0340a8050220340283501a0540287501a0829480d06a0341a8350ba0904e819562104aa8650d2134488190320640cce20141a80500a0140280501a1840280d00a0440a80500a0840280d06a0140280501a0122e80d00a0340a8050220340280d00a0340a8050220d42e80d00a0b4068150421d4120991822640c8b10ca1a4268910323340c8195a4028050420140683500a0140280500a0343080500a0440a80500a0340245901a0140681500a0440680501a0140681500a0441a85d01a0142c80d02a08358a5d49a09106819162194d884d1220646681903288 = true := by decide +kernel
theorem c200 : R 200 4 0x20340680501a0340e4750120340e861012014068050120241080d00a034148010120040480d00a004048010120342480100a0041080101a054028050620040681500a0141881d10a304aa8191621943484d1220718c8190320640cb560140280500a01402851042032388050920340280500a034028550a9224068d50a92046c80d0aa0142480d00a2b40686100a1442848501a1640287501a0142a80d05a0142c80d00a1642a80d05a1442c84501a1430c860d202944281946a1943484d120e04548190320640cd660841047d042034028210120840485104201402809042124028210aa034028210aa00404801012034068050420d40080900202410849002084008210418840080d062084028ed00203418821009a34288851823040c8b10ca1a4268910a0e240c819032066450a2084068050a20242880900a0840280515a03402851052004048010121442885100a0140685104a014288350020342c8090a21d40080d05a0242887501a03402851052004048010121443a8010a2004288511da004068350a20141680101a0d428804cf23541c819142104d08650d2134488d470a0640c819033d2 = true := by decide +kernel
theorem c204 : R 204 4 0x2024048090120240480901202422809022034048090121140480901204422801012024048090ea024048450120442287100202422809012024228090221143880101211400821002054028310fa0e40cab1082a243286909a2440c819032065ed00a0a40280506a014028050420740647900a1e40645d00a1e4028550aa3640280500a0842a854912014028110b20142a80501a1540281101a1540281101a0840681500a1240681500a1242a6f101a0c4108ed01a0c4108ec15a214fa9e92322c4da86923279440819102206b300a0141480500a0140280500a0341a80900a0440280d06a0240281100a0140680501201408805012014088050120240e80101200404801012004048050220040080103a1342680c152304aa8191621943484d41a0640c819032ca8050520141047d00a0140884500a0140280501a0140683500a0440683500a0440280501a0141480d02a0140880d02a0140880d00a0340a8050220340a8050220d42e80d0620127080d0620835aa5d18209494819162194d884d1220640c81903301 = true := by decide +kernel
theorem c208 : R 208 4 0x9321243a8490ea1243a84889a124568490ea2b4444a89821d45688894a4542a8ad0ea4443a8750e92c42c87495a0b42c4bd059252680b110a0651a8650d21344838d2920640c8be0242484893a024248090120240480901202424809022084048090ea0242480902212404809012024088491120242280902212444801012024228090121140481109217400809092004104b90020c4104cd05a344608c10322c43286909a2441639503206645012024048750121240480901202404875012044288090121d404849012024048090221d44480908a024088750e2004048090ea0243a8090ea024088750121143a8f50120443a871002164048750121140480908a024088750e2004048750021425a80106a14264859072065588413421943484d122161c8819033d280908a02404809012024048090121140481101a024048090121d40480901202408845002024048090121140481108a1740080908a0041080102a0141687d1a2305448191621943484d1220640c8190327d = true := by decide +kernel
theorem c212 : R 212 4 0x103a07428821042074108110522d40e8110420741046103a084108ed0420741081103a0441081d042074288510a20442a88903a0442885903a0842888d042044108110420841082111a0841683416a0e40cab1082a243286909a13426b1103206603042084768210420740480502202410851042004284c9012074088210a12d40e82103a02404821042084048210220241081104208410821012024108010021441c8e11c2064588413421943484d09a135888190329e809092024044c50120240480902211406451012024048090ea02404849012044048090120242480908a024088491120040480901202422809022004048490020840081500a0c416885182a240c8b10ca1a426891058c840c81965404855012024048090120240884501a1840480901212404809012024048450120440080901202404879012024228090220040487501202404845012044008090ea0041080102a01416859072065588415121943484d1221618e819032e0 = true := by decide +kernel
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
theorem c216 : R 216 4 0x200270801002004008010020442a8b50020440280100a0b400801002002668549a2004088210b2074008010020440081100a1447680500200408801022084008050023b4108350402f4428c1512064588650d30560a84d30a0640cb5600400801002004008010220a45a80102201400805062004008011da004008010220040880503a014008010020040882d112004088050ea0740280105a00408801022084008050020b4108310421541c819142105448650d30560a84d30a0640cc060040082d002004008090020440480100200400800992024008110a207400801012024108010020240081101200408805042014008090120040080507238470819162104d08650d30560a84d30a0640c9f60726c81d0a20741081d0420442a8b503a0441081d0411940e82103a082668549a2074088209721625e81d0a2074288110a2044108511da1442882102208408821042084108ed0420d41a0b91a2305448191621943484d09a13588819032eb = true := by decide +kernel
theorem c220 : R 220 4 0x102217408811022044088490220d4088110221225081102204422811112054088450220540885d0623b4368d1182a240c8b10ca1a4268910320639b0221c40884893a044088110220442481106a0440881108a0443881502211408815022174184d918230436a490322c4329b109a2440c818dbc0481101202408811012024044c5012014048110120240449901202408809012024088010120440481101204404845011394008150021f404809002024088010a2050628c1512064588190321943484d1220640ca7a02408811012044048090120242a80900a024088090120440481101202404801012044048110120440885d01204404811012114048490020540087d0120240484501200404811012024008090220040e81418206558819032105448650d21344881903317 = true := by decide +kernel
theorem c224 : R 224 4 0x430860a0a1841288ca022341288d04a232128251f20948e8f923a0944682511a0944686111a1844686111a184b83dd0c2234308e511a1847270a0442e811022044088110920441a811022044244ad0220445a81108a2b27681505a124088311da1b4688c1512064588650ca13448819031b78110e20440885d022044088490f11543c8111122248a81102204424888951304088111120442a81108a1240a8489da0c4760cd10a7d4f49191626d4349193ca2040c83e024088109d202408809022024088090220240880506a02408809022024048090120240481108a0140481101202404849012024048090121e400809012024008090220040e84d09a050648c1512064588650d213506819032bf = true := by decide +kernel
theorem c228 : R 228 4 0x101a084288010a20340e80d03a0841080504202402821042024108450322842684d082a643286509ad44283250326340c818c5c1085101a1443080501200402805042032388210120141093d01a014105110020240680d00a0841a8010120840080901a0840282d0020340a80900a0b4280d91822640c8b10ca1a4268910a0e740c8cd032065271aa0346a82500a0240082100a014068050a20a40080900a014068050a20d406801012034068050a20d4008090a20040480d0a20141880101a054048050623506a8191421044c8650d2134488d47320644e8190329e80d03a034028090020140680d04a0340480d01a014065110020240680501a0d40080900a0040480d00a0141880101a05404805022070688c1132064588650d2134488410820646681903251 = true := by decide +kernel
theorem c232 : R 232 4 0x20142882900a0342887903a0041080500a0140080900a014068010120140280101203410805062004068350120142480d042004068150121406e8191421044c8650d21342684d4e20644e8190326780d01a1441081d0c20340e47501a0743080d01a0340e8d4a120740686103a0340e85901a1440681d01a0740681d01a0740685503a144568ad03a0342a82903a0345682916a3044c8192f21943284d1224719881931a0640cafe034068d50420340e82501a0340e86101a0340e82501a0340685101a0040680d03a1440e80d03a0340e80d00a0240480500a024028111c23840c8e10826843286509a2440e32d0326340c8192e4068210421447680d03a0341081d04a0846a850a1208402801042024108490420840482108a134268193721044c8650ca13426850652064c6819031d8 = true := by decide +kernel
theorem c236 : R 236 4 0x80500a0a4028210120040280501a0140280d06a0240281100a0128680500a004048010120040080903a004048050220307684d09a064dc8411320313884d3fa0644e819032258050a20a40285100a0240085100a0140681d002024028050420040480500a0040480d0420141882101a0d40480509203410821012014248501d2064508411321943484d09a135b68192c20640c99e0142882900a0342882500a0240085100a014068050020240280501a0140080900a014068050020240682100a0c41080d06a0240284901a084028310420340a80900a124280e5032284208990ca1a42684d09a1340c89d0320659500a144148050a20740082100a014108010120140683d00a03402851002024028050420040480d0420141880101a0d40480509203410801012140708191421054c8650d21342684d6220644e81903272 = true := by decide +kernel
theorem c240 : R 240 4 0x20140283500a0140280d0120040280500a0d4028050a20140680500a0341a80900a044028050094440280501a014068050020340a80900a0440280d002024008090020040480c1f2384708191c21044c8650d21344881913a0640cb560140283500a01410809002014028050020240280500a0140680900a0440080d06a0240281100a00404801012074008090183d40c90909a134208990ca1a426a0d0322740c8191840280500a0141480500a0340280d00a0340a80500a0140280501a0940280d00a0440a80d00a0441a85d00a0140680501a014068050220340280d00a0340280d00a0c406821092064508244ba1044c8650ca1344881931a0640cb2a0140283500a0840480100a0140280500a0040480500a0140280d00a00406815012014088050020240080903a0040480502203078819212134268411321943484d6e20644e8190323b = true := by decide +kernel
theorem c244 : R 244 4 0x20140280500a0d40280501a0940280d00a0440a80d06a014088350e20140283500a0140680501a0140681500a0440280501a0140680501a0540281108a0340280d00a0340a8050220340283101a054028750488440c8a10822643286909a2440c89d0320664500a0741a80503a0840480100a0140280500a0140680d00a1f40e80d06a024028110a2074008090020240e8010120740e8250020240e8790403f42684d0324242094d0ca1a42684d0322740c81933c0280500a0141480501a0140280d06a02402811042004008050120140880500945402805002024008090020240e8010120140884d09a031268193721044c8650d2134fe81913a0640c91a0140280500a0140280d04a074068050fa0540683500a0441a85d00a0142a80500a0340280d00a034188050220140280d00a0340280d02a0140880d00a0340280d02a0141880d00a0c40683504212424824492064508411321943484d1220644e81903317 = true := by decide +kernel
theorem c248 : R 248 4 0x100a0141080501a0d40280d06a0140884500a0140280501a1840280d00a0440a80d06a014088350ba0140280d0094640680501a0540281101a0140680501a0540281101a0142c80d02a013608c11320910a8191621943484d122064b0819032f680500a0142a80500a0146a8090020140280500a0140480500a0a40280d00a014068290120140880500a0140680d00a00406815012014088010121440080900a0440610d1822642684d0323843286909a7940c8cd0320656900a014028050a20240080500a0a40280500a0140480500a014028050120140280d00a0340280101a054048050220040482100202402811018424709b933a2c420f3960a1a4ce9fd0822742084133c0285500a0140280500a0343082100a1240a805009444028050a20140680501a0a40281100a014068050520341280501a0540281101a0140680501a0540287501a0141680d05a1443a86020a38450841132c143499d1221044e841082e0 = true := by decide +kernel
theorem c252 : R 252 4 0x80103a0c4008210120840680103a0741093d0020840081d00a0c4008510414c40281d0020140081d0404942684d2439657a8992421a49289d09adb490920f740081d062004108090420040e8210420041080100a0141880100a0840080104048490b355eabd57acdd2421a49289d09ac4490920d0c0280500a0140280501a09402805022054028050520140280d00a0340280d02a0140880500a0340280d00a0340a8050220340280d00a0340a8050220340283101a0d4028490484740c8a10822643286909a2440c89d0320657f00946402804a2a014028050414240e8050f20540251100a0140282127a0140647900a0322e8050220128680501a0140643500a0440682101a0140681500a12406820a62034188210ea4f54011822a7d4f49191626d4349193ca20466881102f6 = true := by decide +kernel
theorem c256 : R 256 4 0x80506a0140280500a0140682500a0340281106a0341a8050220d42e80500a0840280d06a0140683500a0440280501a0129a80d00a0340a8050220340280d00a0340a8050220340282d01a0c4028750484d4608990322c43286909a2440c8cd0320661900a0141a805042024028050120143c80500a0140283500a0340280501a0d4048050220140253500a014008090020240080903a0140080900a0440613109a1340c9b90822643286909a7f40c89d032064fb00216400801002004008010b2004088050aa004008010014840a5250020840e80505a0040080100200402850a6201400801002084008050020141a8010a84b57ae252422c49086924a33426985242484fb002004188010020040080900a004008010014740085103a00402831002004008210020040080100a0840280100201094af55ea48458af55ea4843492513a134c29212421a = true := by decide +kernel
theorem c260 : R 260 4 0x40682501a0340680d01a0740682503a0940683504a3640e81911a0744680d08a0340686101a03410a052820740c80d0820740680d01a3540681d04a0342a8251b20742080d0320740681d01a0741280d0520946c81d0fa0340c81d01a1442c80d0321440682903a0641281901a1041484103a094068290523f78f01a3e40680d01a0340681d0a29040e82501a0d4308d903a0648e81d23a0343a80d0195740680d1aa0340e825019694305c903a0640684103a0340680d1aa7b49681d0822342080d0320744680d03a0340e86101a0a4308d903a1f40681903a0346a85901a0640e80d0aa074208610820340c8290320741280d0aa0a47efa20d41a82906a0a41a82506a0940c8350320941a85d0520a2a882906a094788250320d42082506a7242a8350c21543084106a0641289506a094148250da0a40c825aaa0a47690d052064128291fa67834a820d4148350520d4128351b20940c8dd06a064128d91ba4c41a85d051522a682906a092a28250320d4208250da0d4e485506a1829e8610820d40c86112a0d44482505209436829032094368291123b1fa8290323b44a8291fad5 = true := by decide +kernel
theorem c264 : R 264 4 0x100a0d4028050520e40283900a0d40280501a0142a80d0320940682500a0440282900a0d4028050520140280d00a0340c80532a034028050520141a8211da0141a80d02a0944a8050320d40c80d06a0920680506a0140280d00a035e48797920140c80d00a0340280d02a0140c80d00a0842c80503203402831e3c0282900a01878cd900a014068050aa0340c86101a1840281100a014148050520141a80500a0340280d0320142080d00a0140280d00a034208790820140c80d00a0141480506a03412804b020340c8250320140c835032034128050220d44480d00a0340a805032034028510b20140c80d00a0b73700a0a40280500a0141480506a0140280d00a0a4068190c20343080502201414a3900a0140680501a0640284101a0140280501a0140684100a0640680500a0a40283501a0940257d01a0641281900a6541a99501a0940283501a0140681500a064068050a21640281901a01416d920147880500a0140280500a0a40283501a0142a80d0323e4068f900a04402805052014028050520141480d00a0340c80508203402805992c740680501a1040281901a0140680501a0540281901a0140686100a154068410c2104028190520640682500a0a46a85900a064068050b36f = true := by decide +kernel
theorem c268 : R 268 4 0x20141a834b1a0141a80506a0140280500a0340283501a1041280d04a014088050520141a8050520141a80d04a0141a80d02a094368050820d42080d02a0943680506a0140285500a0140680501a6543c99500a1040680500a0140680501a1040299501a0140680501a0540284101a0141082d00a10406805063c78061ea0d40282900a0d40282900a0d40682500a0d40681904a034128050220d42e80500a1540280501a014068190f20640284101a0140282900a0a4148d900a0a40283501a0940e5b501a0641281900a1041a84101a0940287d06a7240280501a0140684100a0640680501a0140681500a064068050421640281901a01418fce0a2cc5d50520d4125950490a41a84104a0d414854ba20a41a824b216c41242506a10412425069ca4788351f16147c84106a0941a82505209414825050f81f482904a0a38c896012c280500a0d40283500a01402805042012c480d0323e4068f900a0440283500a0a4028050520140280d00a0340c805082034028050520141a80d0b21820e8050320d40c80d04a0141a80500a354f692d01a1040281901a0140680501a0540281901a0141085904206406820e2b6f = true := by decide +kernel
theorem c272 : R 272 4 0x10696741a85506a0a41a8251b23729c8251ba0d42e828b89794148350496f41283504a0d42a835481624308350c20d41282904a0a4128291d8fe4148ed0523f3f30696341a82906a0a41a82506a364128191ba0946e8350ba0a4145e10520d4125b904a0641a84104a0d42a8350c21543084106a0641283504a0a41286d052064128291d8fd41481904a0a47e9720141a828b820141a804b320140282900a0d40280501a012e280d0321840686100a0440285500a0d42856100a0a4068290c13c40281906a064068290492340283500a0a51c80500a034025cd01a0640284101a0140282900a0a40655d00a0a40684104a104028190520640682500a0a40680501a0540281901a0142882d00a06406804e441f8050696b2d480506a012ca80500a01402805042072de80d0314040650100a1e40285500a0a402579052364028350190f43044100a0641a81901a0940283500a012ec5ccbd20140282140a5040681900a1040680500a0140680501a1040281901a0140682101a0540281901a014103f104206406820e3bb1 = true := by decide +kernel
theorem c276 : R 276 4 0x20240480901202404809012024048590120240480908a0240480501202404875012024048110120240480908a0240463d002014008010020e40c8a108226432869032064268910821040c9612e404849012024048090120242480901211404811042024048090121240480909202408821092024048090120242480908a02408849112004048090120440484501204410809002084088010620841682d10a3044c8191621943484d41a0b1ec81919b0c834c0a0d4148350520d4128352220940c8dd04a3741a8290e9834148350498241281906a1041283515a0d4568ad15a1041a8190b20d45682904a3d41481904a0a42c3f5eca164148fd2341a5dd06a152ea8290520d430828bca0940c5050494141a85d0520d2b28350493d41a8190492441a85506a182ec5e90c20641a8810c21543082904a1b41481904a0a1f23fd05206412854e4a5c = true := by decide +kernel
theorem c280 : R 280 4 0x8090120240480d08a02404809012024048090121140481101a02404809012044228010120240480908a024088450ba0040480100a0040a80505a9752687d25206458865362134488190320646699e02424809012024048090120240484901204406809012024048090121240481101a124128090120240480909202422809022124448010120240480908a02408801012004108110020c40283105a214608990322c43286909a24420841032335ed0120240480901202404809012024048090220240480908a02404809012024048450120236880100a0240480101202404811002004001410322840c8190822643286909a24420841032274a300a024028790120140080500a0130a8090020140287501202410805002013628090120140080505a01404805002034428c1132064588650d21342684d30a1042081924a1a = true := by decide +kernel
theorem c284 : R 284 4 0x4048490120242a8090120240480908a034308090120240480901a12404809012024048490121140481109222400809012024048450120442485d002024008050020540283105a214608990322c43286909a244163d50323357f0120240480901a124048090aa024048090120442480d0c2024048090120242480908a024088490e200404809012024228090221242e8010120040280102a01418a5d49a0b494819162194d884d1220b1e881919a9e80906a02404809092024048090221d40682501202404849012024048090121140481106a1c400809012024048090121140481106a1c400809012024048450120441a871002024008050020540283104a3240c8a10829343286909a244123cd032276190121240480901202404809012024228090220840480901202404809092024088210920240480901202408849012114048110921742880901202404845012044008090020843a8010620841682d10a3044c8191621943484d1220640c81919af6 = true := by decide +kernel
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
theorem c288 : R 288 4 0x20240480901202404835012024048090120240480902202404809092024048090120242480901211404808da200410809012024048090220040480901202408801002000a28191420640c8411321943484d122001d681913abf8210120343c80900a004108210a18640481d002084028590120246a82127a01400820d8a0240482100a0041082d01a0840682106a004288851822640c8b10ca1a42684d09a614283a9032494b904202406879012014008210421430c80903a014108510b2024048d50424f402801041aa4048090420140082105a0241080d01a0841a8511a23044c819162194348505121344885074a0649297202424809012024048090120240484901204406809012024248090120240881101a094048090120240480908a024088490ba00404809012024228090221242e8010120040280102a0141882d10b0444c8191421943484d3220b1e481913aeb = true := by decide +kernel
theorem c292 : R 292 4 0x404849012024248090120240480901212404879042024048090120442282109120252809012024048110922246a8090121140480908a02424848dea0040480104200418820d520b4429f5133384589b50d24644882c77a20466b2a02424809012024048090120240484901204410809012024048110220842485494202404809012024088491120242280902212444801012024228090121140481109217400809002084008310420b4168851822640c8b10ca1a426891058ee40c8cd86404809012044228210911f24e8090120240480901202408809092024088210120240480901204424871012114048110921c4008090121140480908a024088490ba00404801042004188210b29744c82d252064588653621344882c76a06466bda0240480901202404855012024048090120124c8090120240880901202408809012024048090118940480908a024046dd0020740480901202408801002000a48c1132064588190321943484d122001d881919a93 = true := by decide +kernel
theorem c296 : R 296 4 0x202424809012024048090120240484901204410809012024048090220242480902208424859012024048090120442488901211404811092224008090121140480908a024088010120041082d0020c41082d05a214608990322c43286909a24416375032336450221c4088110ba044088110921e49e879022044088110aa222444c1022044448110aa04422848c5205424831278534429f5132464489b5830e84b4881199ee8090920240480901202404809012124048110420240480901204422821091212588090120240480915a1231480908a02456848dea0040480909202410809002084008310420b416885cba264e68b15da1a5e6891058f14e68cd6540484901202424809012024048490121e4048490121e410809012124048110120240481102208424854952024048ad0123540480908a0242480908a02424848df2004048010620849e8010620835682d10a7d44c9191626d4349192320b1e088119b0c = true := by decide +kernel
theorem c300 : R 300 4 0x101202404809012024068090120243a809012024048790120240880100a0240480901202404801012024048090120040480100a0040310114398464e611343f4350f91220b19ce6113a46809012024048090120d40480901a15404809012024048090120240480901202404809022004048090120240480908a02400809002384708191620640c8413421943284d1220019a81931a518110ba044088110220442481106a0440885d022124088350ba044088890221140888902a044228110ba0540885d0620b4368d11822640c8b10ca1a1b690503258409012124048090120240480909202408809092024088210120242480901212404811012124048110421240480915a0240484501204424889012114048110922240080901211404811092174048450120442485d00202424801062084168010620841682d10a3044c8191621943484d09a0b1b881919ba6 = true := by decide +kernel
theorem c304 : R 304 4 0x202424809012024048090121e42480d04a0140480915a0240480901202424809022004048090120240480908a024088010120240480908a024248010120040280106a0141882d192064508411321943484d77a0b1a481913abf8090120d4048090122b40480901203404809012124048090120240480906a0240481101a02404809012124048090120240480908a024048110020240480901202408801012024008010020e4708e1032384208990ca1a426891000d140c89d7b40480906a024048090aa0240480d0120240484901202404809012024228090120440480d0ea02404809012024048090220240080901202404809012004008010720640c819032104aa8650d2134488006820644ea7a024048350120240480901a024048090120240480901211404809022034048090121240480901202400809012024048010020041c8190320661c8411321943484d1220019e81913a3b = true := by decide +kernel
theorem c308 : R 308 4 0x8090122b4048090120240487501203404809012024048090120443a80101202404809012124248090120442485d0020b402809012024048010120040280100a0b6088990322840c8190ca1a4269910b0d640c89d4f4048ad012024048090120242487501a184048090121240480901202404875012044068090120240480908a024228090221d43880105a0240480901211404875002024008050020b40282d0b20e4708a10822658286933a2442c355082275d70121240480901212404809012024088490120d4048110921740682501202404849012024048090121140481106a004048090120240480908a024088350020240480901211404811002024008050020540283104a3240c8a10822643286909a244123510322765b01211404809012024048210c20740480915a0240480909202404809002024048090120240480900202404849012024048010120041088d0020835c84d09a0648484129a1943484d09a0b1a681913a72 = true := by decide +kernel
theorem c312 : R 312 4 0x2024248090122b4048090120243c849041424048090920240480901212404809092024088210920240487501214404809012024228090920040480104200418820d7a0b4429f53d2464589b50d2464f282c6d220466aa6024248090122b4048090120243c84501a18404809092024048090120240484901204406849012024048090121240680901202404845012124008090020140083100a0b416885182264708b136a1a48c891058d94408cd5a404809012024048490120442480d092024048ad0120240480901204424809092024088490ba034308090120240480909202422809022124388010120240480908a024088010120040280102a01418a5d1320b494819162194d884d1220b1b081919b0c809012024048090aa024064c501202456809012024568090120445680101215404809012024568ad012024088ad0e20042c80501202404809002024008050020142c8c1132064588190321943284d122401ae81931aa9 = true := by decide +kernel
theorem c316 : R 316 4 0x2024248090122b40480901202404811092024248090221242e80d0b20240480901202404849012044068490120240480901212404845012044248710020240484501202422809022004048010420440083100a0c4168851822640c8b10ca1a426891058c340c8cd9c40480915a0240480901202404811002024048090ea024048090121e4248090121e424a590020b4028090120240480908a0240080901211404809012004048010420440080506206450819032104aa8650ca135de82c612064c6b2a0243c8090220243c8090120240484901207404879012024048090120240e80d0120243a8090120243c80900202404809012024008090120243c8010120040e825060544268910324255c94d0ca1a55cab90322753d012024048090120240e80d012024568090120240487900202404809092024248090120243c80101a1840480901202400809012024008090020743084d122065ea819032ae4a68650d2ae55c81913a72 = true := by decide +kernel
theorem c320 : R 320 4 0x40484901202404809012024048110121240481104202404809012024088090920240882109202404809012024088490e202422809022124388010120242280901211404811002024008210020c41082d05a214608990322c43286909a244162f90323362f0121240480909202404809012024088090920240880d0120240480901202424809022034248090120240480902212404845012044248710020240480901211404811002024008050020540282d05a214608990322c43286909a244162fd0323360301212404809012024048090120440484901204406809012024048090121240481101a1240480901202404849012114048110921c40080901202404845012044008090020140081500a0c4168851822640c8b10ca1a426891058c040c8cd75c04849012024048090120240481101212404811042024048090121240480909202408821092024048090120242480908a024088490e20040480901204404845012044008090020c41080102a0841682d10a3044c8191621943484d09a0b18281919b0c = true := by decide +kernel
theorem c324 : R 324 4 0x8010020540080900204400801002004008010020031c809002044288050020141680100202400801042024008010020041680504201400801012014528c1182064588650d213426841082134c281924a7d801002054008010120040880100200400801002004006390120040885100a0040282d002004006350120040085100a02400801002004168050a201400801012014528e11c2064bc8650d213426841082134c281924aa9801002004008010220040a8010020140080502a004008150020040082cc6a1c4028050aa014008150020440081502a1b40080102a03400805002004088010f98e3488050f20142a80507a0040a80500a0140080d02a0041e8a503228432869032064208a909a2440c925a740080101200404809002004008010120040081101a00400801012004088010020440280100a004048010020b404809002044048090220040067901214402801012084028010020141c819142104208650d20640c8410821344881924ae0 = true := by decide +kernel
theorem c328 : R 328 4 0x8090122b4048090121d40484501202404875012004028090120243c80908a02404809012034048090f20240a809012024048010120341e80505a024048750a21440681500a064508411321943284d09a1616084d09a064c6afe02422809012024048090120240480900a02404809012114088b50120140081101202404809022124448090120140480901212404809002024048110120040080500a1f41c99d46a104a6b050d2064f899d6da104b0aa60740480903a0240e8010121240481d0220140484903a0740080903a0740081d0120040080502a024028010120240280100a08000821072064508415321943484d09a135888195a23b80106200400801002004008110020440280100a0c400801002004188150da00408821002014188450020040080102200408805002164028010020440081100a0040280100a1240082d00a0d4008291a23044c819162194348410821344881924b01 = true := by decide +kernel
theorem c332 : R 332 4 0x404809012024048090121243a8f5012044048490e98b404811042024248090121d40480901204404811012114048110020240480901204404811012114048110020240481101204404845012044008090420d410831042054108310585640c8a10822643286909a1342684d032276df01212404809012024048090921d47a809022024048110920140a8090120243a809012024088090220240480100202404809022024088090120140480902202408809012004048090920242480506a004188050020b41c8191421044c8650d20b15c84d122064b0ce20242480908a0242280908a0242280902a0243a80902212402829012124048090ea02404809022024088090120040480901202408809022024048010120240880902202404801012024248090921242e80506a004188050020b0aa8191421044c8650d20b16484d1220644ed661142291108a1143a8450f21141e84508a1143c8450f21143e8450f20543c8450fa0543a874dfa0a41682505a06450841132194322bc58a13448819319e3 = true := by decide +kernel
theorem c336 : R 336 4 0x808c9a024048090120240487515a444048110120240885101202404808c8a02408808c3a024288ed0120243a809012044048110ea224048450121d4008511da02408809022024048010121441485105a1440a8510b2214608990322c43286909a13426be10323367101202404809012024048490ea3d404811012024088210120240487501202404811012044048450120040e8490120240482d012044048290120844680901204404811012024008090420d4108310420541082d1a2064508411321943484d09a135f08192c32280901202404809012024248751ea02408809012044108090120243a809012024088090220242280900207404809012044048110120241080901204404811012024008090420d4108310420541082d072064508411321943484d09a135b68192c3018090119240480901202404845012024048090120231e809012044048091da024048210ea024048090120240480902202404809012024048090220240481101202428809012024028010020041c8e11c2064588413421943484d09a135b68192c301 = true := by decide +kernel
theorem c340 : R 340 4 0x40080100200400815029994008150021f4008050020140a8010020040087d0020540080105a0140285500a0040087d0020540080102a03400805002144028050aa0040681508a0f4688191421943484d098a545484d30a06492b2a004008150020040066900200400859002004008010020040a85100a0040285500200400801002084008010020040082d042084008051da0040080900a214608c10322c43286909a134022a909a6140c925444008010020033080100200416801002004008010020040080500200400800c72004008150020040a8010020c40280500a00400801002004008310a20840080505a0040080900a0e40c8a10826843286909a134022a509a6140c9256ac04809012024048090121243a86d01204404809022084048090121d404809012044048790121140480103a024048090ea02408809012084048090220240880908a024008090420d4108310420541082d89a064508411321943284d09a138828192c30c = true := by decide +kernel
theorem c344 : R 344 4 0x20540a81502a1f32a81507a0541e52502a0540a87cd021c41e854d320f40a631029a943081507a0530c8550c13440a8610da050b28d1032284328685422a42689103249435002053446850020540080100200400810cb22d40081100a004025210020033880102a0830c81d02a012668609a20040a801002004088010220146a69500a004008110020435085d04200402801042124108ed0093341a85d0020b410835000584428c1182064588650d0a715a84d12206492e420040080102a0040a8010020040865116a004088050020128e8010020540068d00200400811002044028d50aa01400800cda0040a8010218e45a8010219f42e804c2a1440a8050c20040a8010220040869d0e2144008050021443a85111a012648350e20041885105a000ae839032284209a10ca1a14c2b109a2440c925f4400800cea004008010120040880900200400851042004024c90020040080901208400801012004088090020440282100a0040480900204404821002014088010020141c8e11c2064588413421943480455a1344881924ab4 = true := by decide +kernel
theorem c348 : R 348 4 0x20740e85103a0840e8210220a45a81d0220840e820a52074108211da0840e8210220740882103a0840e8510a21440885516a074088510b20741085104204410811042084108210422341a85d0420c41082d06a080b483903228420a990ca1a42684d09ac440c9259c4108211da0741081d01201408809042144108010a19e40481d022084288ed03a0841088d0420840e8090120841082101208408809042044108210420840480904201408801002004288391c23840c8b10826843286909a13426b11032495d700216400801002004008010221645a8010220140080505a00400801001a340a6910020441081d00a3b4228010020040081100204402850d5a0140080102200408821002014008210920041682106a0042a8d11822640c8b10ca1a42a29109a2440c9258bc008010620040080101200408809002004008010019e4048010221441080100a0b40080100202404821002004048010220240081100a08402801012024048010020141c8e11c2064588413421943480451a1344881924ab4 = true := by decide +kernel
theorem c352 : R 352 4 0x103a004008090421140481d03a0840081d04202404821002024008490120040880500a0c400809012074008090120240e8010420e40c8a109a13420a990ca1a41027909ad440cad11dc008010019a40a66500204400859002034028050aa0040080100204400811002004028050aa014008010220040880100203400805002014008050b20040681502a3044c8192f21943284d09a3c50884d4e206492a7a00400801001984048010220040082d0020340280100a0a4008010020240480500200404801022024008110020040280500a00404809002004048e11c2064708413421943284d09a014cc84d4e2064929f60735a81d0a20741081d0420442a8b503a0441081d0414b40e82103a08346854d2207408820c421640e8211da0742881d0a204428811042144768510a20840882102208410821042084768350ba0841682106a0d41016d10a3054c8191621943484d09a1358881924b43 = true := by decide +kernel
theorem c356 : R 356 4 0x4048090ea024048090120240880901202404809012024048750120240880901202402875012024048090120240481101202404809022024048110120240080901202402801012000b88e11c2064588413421943484d09a1353881913ae080106200400859002004008010220b45a8010220140083100a0c414801002004008310020441081d00a0c40080100200408801022014286bd00a004008110020441080100a004028490020b4028350020a4688c1132064588650d20a14284d12206568c5e0040e8310020740482108a0240681d03a0840081d03a0849e801012004248090020440e80506200428820d7a0240481d002024048090120240e8010420e42684d0326e4208990ca1a41028109a7f40cad1444008010b2004008010020440281d00a0040080105a0040080105a0043e80503a1835c805052004008010020440080503a01400801002084008050020142480100a0c4008191420640c8412aa194328284fa138848195a2b4 = true := by decide +kernel
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
theorem c360 : R 360 4 0x8010020c400801002024008110120040080100200404809042004008010019e4048010221440e80100a0b40080100200400811012004088050420140080901200404805072064509a1342104d08650d21342684d30a06492afe0040080101200408809002004008010019c40480100200400809012084048010220241080900204404801022014108050020040480510a3044c819162195acb556aa1342684d30a06492946004008010120040880900200400800cda0240080100202404821012024048010220240081100a08402801002024028851822640c8b10ca1a420c0109a1342698503249435011b0404809012024048090222b45a8090220243a8ad012014008750120240465d012044048090093740480901202408809022024048110eaa0400809012044048110120240080900a0d40082d0420c4008582ea3044c8191621943484d09a1353881919b22 = true := by decide +kernel
theorem c364 : R 364 4 0x1002004188010020040080900204400801002004188010020b4008010020033c8090020442881d00201416801002004008010020440485100a004008090020440480102201428805002024008010120141c8e11c2064708413421943484d09a134c281924b2280103a0c4008090421240481d0422340681d03a0040e80103a08400809042124068010fa074108310021440480903a0340480508a0241080d0120240e81d00a0741017909a1340c9090825343286909a1342684d03249569002004008010020040084905a3d40087d00a07430805062004008010b2004008010920040880503a014008010020040881516a0040880503a014008010220042482100201400821062124148c9032284208990ca1a42684d09c4340c92575c0080106200400801012004228090020040080105a004008090018f4048010221440e80100a0c400801002003628010020240085901200408805042014008090020440485100a024048010120141c8e11c2064708411321943484d09a134c281924b0c = true := by decide +kernel
theorem c368 : R 368 4 0x100216400801002004008010ea164888010920141080505a00400800d8a00400800c8200408851042014768010020040081105a1c40081100a14476805052004008110021d42880100a0042882d0ea1541c8e11421044cb050d2674ce99d30a105c2c32004008010019d4048010221441080100a0b400801002024008110120040080101202410801002024008110120040880504201400809012004048e11c201464819162104d08650d21342684d30a064929f6004008010020c400801002044168b50020440281d00a0c400801002164008010020440081100a074028010020040081102a1c40081100a1440280100204400811042004028010420c4248291920645084149a1943484d09a134c281924aeb80100202400811012004008010020b400801012004088090020440281d00a004008010020240482100202400811012024048010120141c8e11c2064588411321943484d09a134c281924a51 = true := by decide +kernel
theorem c372 : R 372 4 0x40e6c903a1444681d042074108750aa4440e87904207474820a620746a6c503a0840e820d2a1534c81d0220849e81d0423b40e8511da074288750a2044288ed0a208408821092084108210420841a8582fa214fa9e92322c4da8692324648cbe1102f962f00200400689029a1400811042074024e1002004008010020040885916a0040880503a0142c8010020040081100204402850d9201400801022004088210020140082106a0d52ea4d1e24a40c8b10ca6c42684d09a6140c9255fc0085900200416801002004008110b22d40083100a0040282d00200400800d0205348801022354108051da004008010020b416871002044028511da014148010020440082d0a2004028010a20b43a85510a384548192f21943484d09a134c281924b0c801002004168010020040081105a2d40081100a004028310020040082d002004008110020440281d11a014008010020033e814d220040885103a0144680100204400811042004028010420c42482910a06450e651321943484d09a134c281924b01 = true := by decide +kernel
theorem c376 : R 376 4 0x101212404809092024048490121e4048090120240280901212404809092024088090121e404849012014248090122b43c6cd012044048ad01201400809092024248090920240287d0620041082d10a7d4f49191626d4da9b583a464f2881882f68090120c4048090120240480901202408809012044048090620240280901202424809012024048090120240480901202422805012000c484d09a064dc841132001328650d2134fe81913a51809012024048090220240880901202404805012024048ad0f1b34048110120440480915a02422809002004048110120440480915a02404805012024568110ba024088090ea0242480506a0041880915a0240283101200410185072064dc841132401348650ca134fe8192c3598110e2044088710ba454088110221d42450d0920444481102204456889022154448110a90e4088450ea0542c8591d860468c913d21370c8bc4ea134f2819199f9 = true := by decide +kernel
theorem c380 : R 380 4 0x40480902204404811012024048090aa024028010fa024048110120240480900a04404809022024088090120240484900a05400809012024228090020240880901200400801002050c88191420640c8412aa1943484d3220644eb2a0240880901204404811012024088090120240480501202408809022024048110120240480902200404809022024088110ba024088090220241a8090220041a8090220240480901200404809012004048010020541c819142051308411321943484d1220644ecb60240481101202404809012024048090120243a809012044048090120240280101202404809012024048090120240480d0006342684d032424208410825343286909a1340c96118404809022024048110120240480900200404809022024048110120240480900200404811012024048090ea024048090120240281101202404801012004008191420640c8410821044c8650ca138888195a288 = true := by decide +kernel
theorem c384 : R 384 4 0x40480902202404809012024068090121240480902202404809012024048050020240480901202404849012024046e50120240480901a000ce84d09a0640c819212104a68650d21342681913a5c80101a1f4008090120343c80d03a0340e86101a034048010220340087d00200400801002004068050fa004048090120240480901a0242480d0a20340680d01a070cc84d09a0640c819212104a68650d213426819032a98090121f4048090220240481101202404811012024048050020240480901202400809012024088090120240480900a04404809012024048010120242684d0006540c819032064209550ca1a42684d0322751101204404811012024048090120240484901201404811012024048110120140480901204408a81012024048110120040080901202404801012024048010120040e9412830e61c941282504a68650d2135b8c8113a9e = true := by decide +kernel
theorem c388 : R 388 4 0x40481101204404811012044048110120440e82901a1f404809012024048090121e42481d019b540480915a024048090f20240080901202404809002024048090f20040480103a1842684d0609440cbd50825343286909a1340c89d6ac04808da20240481101202408809012044048090120240280901202408809012024048090120240480902202404809012074048090120243c809012024048010120240084d09a000d08e11c20647084129a1943484dc520644eb2a0240487d012024088090120b4048090220240481101202404809012024048110120240481101202404801012024048110120240480900a004048090121e40480901202400801012014000050020e4708e1032384208990ca1a426991032b45ed022044388110221740881106a1241a87d022044388110220d40883502204408845022054088450620541882d062254648191421044c8650d2135de819139ee = true := by decide +kernel
theorem c392 : R 392 4 0x80901a1e40480101a1f40080d03a034068090120340487901202404801002004008010020340e87d0a20340680d0386a42684d09a1340c9090825343286909a1340c9250d4048110f2174048110121e404809012024048090121e402815012024088090220240880902202408809022024248090f20141a8010fa0240487501202404809002004048090120240280901202400809002074188390608f40c8a10822643286909a2440c96196c008110020440081100204400811002044028490021f40087d00200400801002014066d500a1f40a8010021640080100a004028010020040280100a0040280100a004028010688c41a8c9032284208990ca1a426991032b457f0020243c801012044048090120240480901200400801002004188010020141880100203400801002003748010020111a84d09a014648193721044c8650d2134fe8195a21a = true := by decide +kernel
theorem c396 : R 396 4 0x1012004088090020043e801002034008010020243c801012044048090120240480901200400801002004188010020143e801002003768010020141c804472134268193721044c8650d2134fe8195a2728090f21e52c809012024048090120240487909202404811012024048090120741a80d0120243a8090120243c809002034048090120240e8090120243c8010120040e8250600242684d0322842094d0ca1a42684d032b45690120443c85d01204404809012024048090121e42480903a0243c80902202408809022024088090220240881d06a0343e8090121d4048090121e40480101202404809012004048090121e4008090020741283034a13426819212104a68650d21342681913b22809012124048090120440480901202404809012024046d101202408809012024048490120240e84901202404809022024048110120240880901201400809012024048090120240480901200404809042000d68e11c213426819162104d08650d21342681913b2d = true := by decide +kernel
theorem c400 : R 400 4 0x10120b4048110121240887101204404811012124048750121240482d012024048090120240484900a1240a8090121e40480901202402801012024048090220141a809012024008090020041600d05a0e4708a10822658286933a6442111575c088110ba044088750220a4088110221740881115a1d42a82d022044228110e20543681108a1d40a87505a164708a117a3242089960a1a4ce891082273c70120440887101204404809012024088090120242280900a0240880902202408809022024088110ba024088090220243a8090220141a809022024048110120240480902200404809012024048110020c40480901200404801002050d8814402064508411321943484d1220644ed920240880902202408809022024088090220141480902202404809012044048090120443a80501204404809022024048090120040480901202404801012024048010120040e84d09a0510c819212104a68650d21350681913abf = true := by decide +kernel
theorem c404 : R 404 4 0x20240880901204404811012024048ad01201404811012044048090120240880900a044048090220443880900a024088090220240880908a0243a80102a0042c809012004048010a2050dec913d2134588190321943484d3ca06466b560240880901202408811012024048550120140082d0120440480901202404805022024048110120240481101202404808dca0140a801012024008010020040a1b91822640d1190320643286909a6440cc45444048090120240281101202408811012024048550120140481101204404809012044008090220240880902202422808dc20040a8010fa0240480101200400a5d49a0510e8191620640c8653621344881919a88808db2024088090220240880902202424821052024248090ea02404809012024048490ea084048490120243c809012024048210120240480901204400831012024048010120041099d33a0b0da8e1212104a6b050d26771484113ad5 = true := by decide +kernel
theorem c408 : R 408 4 0x811022124088350ba044088110220442481106a0440881108a04438815022114088150220c42ca5d49a1b494819162194d884d122064666de0440885d0220442481106a044088110220442481106a0440881108a0440a81108a0440a8110620c608a4d0da4a40c8a10ca1a42699103227385011b84048090222b438809022024048790120240487515a024288090ea0236e80902202404808c4a024284e5012024088090ea0444480902202408851052144168090ea024048490121d400808dca024048490020240085127a160e28c1132134268191621943484d09a064b0d920243c8090120443c85d012044048090f2024048090f21240481d0121d404811012044048090ea024048090f20240e809012044048110120440481103a0d40687d01202404879012004048090121e40080900207474830383044a684d09a064508650d21342681913b43 = true := by decide +kernel
theorem c412 : R 412 4 0x40885d0220440881102212408835022044088490220d42e81102204422811112054088450220540883105a1b5088c1132064588650d213448819199d8809022024088090220442e809022024048090120242280900a024088090120240481100a044144e90120240880902202408809022024248090220141a809022024048090121e400809012024008090020040a1c91822640a2050322c43286909a2440c961914048110120440481101204404811012044028350120440480901202402811012024048090120242280900a0240880901202404879002024048090020240080109a134608990288940c8b10ca6c426a0d0325852701204404811012044048110120440481100a0d40481101202404811012014088090120240480901204424805012044048090120243c801012024048010120040e84d09a9744c814442064588650d2135068192c29e = true := by decide +kernel
theorem c416 : R 416 4 0x10221c4088110ba044088110921e288879022044248110ba154448d922a0440881109204444855022114248150920c3621d110a7d44cce11626d434919122204668120442e811022044088110921e41a81102217408811022124088350ba0440881109204444829022114248150920c47686d10a3044c8191621943484d122064667e60442e811022044088110920441a8110220442481106a174088110221140888902a0442281102a0441882d0da4a4608990322c4329b109a2440c8ccec40481102217404811012044048090120240480902212404805012044048110120440481101204404811012044028350120440480901204404805022024048090120243c801012024048010120040e81439a134268c1132064588650d2135068192c30c = true := by decide +kernel
theorem c420 : R 420 4 0x204438811022044248710220a438811022174088110221243c4590f2044388110520442284902a124186c99cb5b11492969a2c60e9b169adc4ca8ccec4088710220442e811022044248790521e408889022044088490220a444811022044248111120a4088450920542483105a254428c1132384589b50d24644888119a048090220240880902204404811012044048ad0121d4025150121d404811012024088090220240480902202402811012024088110e20240280902202408809022024248090ea0121a800dda02404801012004288143aa7d4f49191620512c9b50d2464f288119b2d8110e20440885d022044088490ba0441a85d0220442e87122a0441a8110ba044088ad1590c3748450920542483111a7d4f4919980954649b5362464f2881199f9 = true := by decide +kernel
theorem c424 : R 424 4 0x40885d0220440881102212408835022044088490220d42e8110222d4088450222240a81108a0440a8110620b43711d182eb40c8b10ca1a426891032fe3c70121e4048110121d404811012044048790394d4048790121e4048090ea024048090121e42481d0121e404879012024048090f20240e87901202424809042024048090f20040480103a3a48c919060774fa9e92322c4da869232464408cd75c0487901204404875012044048110121e4048490121e4048790120243a809012024048090f20143c8150121e4048090120243c80900a1e404809092024028010120240080900207418011062344fa9e92322c4da869232dc440d716ac048110220240880902202408809022024248090f20128c8090f20240880901202404811012014088090120440481101204404811012124048790091740487901204404805012024048010120040e8143b27d4f481445a464589b50d2464f288119b0c = true := by decide +kernel
theorem c428 : R 428 4 0x40881102204408811091bf408835022174088110e2044088450220540881102211408815022114088150220d41886c3ca064508411321943484d1220644e7ba0442e811022044088110920441a8110220442481106a17408811022114566f902a0b42485d0220d40883105a1b442e5d13273458aed0d2f34489cd199e38110ba044088110220442481106a044088110920441a85d022044088450222240a81108a0440a8110620b436885182264e68b15da1a5e689139a333b102217408811022044088490220d408811022124088350ba044088b5022114566f102a0b42481106a1740883105a1b4428c175a064588650ca13448819881ee = true := by decide +kernel
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
theorem c432 : R 432 4 0x20c38c83105a0c41683105a4341885d0520c47e82924239416720e4a0b41882d0620a38e8290621641885912a0c42a7150aa0c41682d1da0b41482d0523f46c91505a3b548add05a3b85ce0a1744485d0e2174b685d22a3649885d0e1c33888710ba3d38486d39222444910e02254448f50e21b4444011f97580d0c20340680d03a0340e80d03a1e44680d03a0940682501a0341080d03a0340e8790621740681d04a1240681d0424f40e80d03a1e40681d01a0840682105a0340e80d03a0743c81d03a230f684d30a0648484129a1943484d09a06492bae024088110120240480901202404809092024028010220240480902202404811092174048050920240480902204540809012024088110120040480901202404801012024048010120140e8143d2135388193721044c8650d2134fe81913aeb = true := by decide +kernel
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d4
def R := chunk book fu11d4 fu11d5 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d5 i = some t → ¬Possible full target t) : SafeN fu11d4 i n := chunkSafe later ok
end Lu11d4
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d4
theorem c0 : R 0 4 0x400855002004008010020040082d01a2741e801002104168010020c4008010020040680500a0b400841002004008018120341280100a1040099505a6540080100a004028150021040280500a0540084101a0a44ea7a0040a801002004008010420940e80506200418801002164008010028b40080503a0140080100200400821002014008010020c40280100a0040282111a01418801062081a489d1840080102a0040080102a0040089d00a064008010020040a8010020040080d00a004028150320040c801002004188010020040080500a0640299508200420c0901a1040c8010320040c8010320144e9ca0840280104227402819042084008050321040280d07a00716c0908206400801002064068050020140a81900a064068010320340c821139b7 = true := by decide +kernel
theorem c4 : R 4 4 0x20340680901a0340e0050020340e8610020640680d002bc406819042014008050020644080d102014008050020340a80d032014028050420640281901a0341481900a0640680c5ba3b80500a0240281d00a0040c80500a0157880503201400805002064408051020140080502a0140c8050020640680502a0640281900a011286de014008050020140a84100a0140e8050021040280561ae64208050020140a8050020340281500a0140224caa4008310020042c801002004008010620346683d002004408310020c4008010020041880101a0c4008050620044080105a0040680500a0c4008810020040280100a0540088100a084028150022040637519a88 = true := by decide +kernel
theorem c8 : R 8 4 0x101a0346a80d01a0743080d01a0741280d01a0741280d01b3a42880501a0340685101a0740681d01a074068050020340681501a031906b23540682101a0940685101a08428a4101a35428009eda50402821042084468010420540682102a0841031caa40680d01a0140680d03a0340e80ded24b41080101a0340a80d018c61b70020540080102a004008010020540081501800400801032054008010020b40080502a0040c8010020040083100a004028190022040a8810020040280102a0140a80103201410805032031428145c272 = true := by decide +kernel
theorem c12 : R 12 4 0x20040a80100200400801002124008310429040e8010320c4008010b2004008018aa0040280100a064008410020040080100a00402841002064008010920140080502a0040c805042124028190420d41885d4440080105a0040080102a00404801aea064008010020040a80100200400821002004028150320040c8010020041880100200400805002064029950820042092d00a1040c92d25a0040c81900a004089ca0040081500200400815012004068190020040080102a00400801002004068150020640281908200420ce90020054a80503210400841002bc4208190020640c8050020443501a0342880d0380140681d0c20340e86101a0340681d1a80240e80d03a0f40681d01a1840e80d03a0340e80d03a0342880d0aa1440685903a0743086112a0743086064a1a = true := by decide +kernel
theorem c16 : R 16 4 0x10020040080101a0540080502a0040c80102a004008010020040a80d0c20040081902a004008010020c40280100a0640099502a2040080100a004028150020640280500a06406855028f04a300216400801002004008010ea004168514820040084105a00400831002004008010a20040282d0021040080100200496805052004028410026549692d0020040280100a0540084100a144028410a20a41687149c00815002004008150020040080102a034128010020640a801002054008010020040280100a064008410020040080100a004028410020640080100a004028150020640280500a0640683502a1c4cf0020540080100200400821482074008010b2004008018aa0040280100a004008010020040280100a00400801062014008050020141088d00a08194830779ee = true := by decide +kernel
theorem c20 : R 20 4 0x400815002e740081502804400b9d002e7400cd1002e740083101803400f71002205ce80102a004008010020540080d02a0040281500220400815002034008010020140080502a00440805042014188011020144080c662b480102a005648015920064e80193a005648015920041880d0c201564801032b240080102a050088010020050294100201400805032004208010020040080500201420801032004008050020140a801032014108050620040c8050320341abae0340680d01a0940681d01a0340e8615920356480d0180389094100ab2564c9d93ab2410ac90020340a82101a035645d60041880100216400801002004188010620800480100220418801062004008010020c400821062004028310022040082d002144008010020c40280100a0540088100a0849e8051020819683078a67 = true := by decide +kernel
theorem c24 : R 24 4 0x100a014148a500a2945283903a294028390720045288500a2940280558a0140280100a0040280100a0540280100a0140680500a014186b20040a8140320053a80102a0053a8014ea006ac8014ea0041880c02a005ec8011029d4008150020040080102a004068150020040a80101a004028150022040080100a004028150022040282100a0c40088100a204063355a4228454ea1142287902a1e4228150329d4228450f20500c87908a1f40a9950fa1143c84507a1141484507a0b41e878bac0680d0a20340e82501a0741280d4ea0340681d0180540e80d03a0f406a7503a0340e80d03a0340ebd901b5640e80d03a0342a81d4ea0342c81d0c21440e83d03a0940e8254ea30 = true := by decide +kernel
theorem c28 : R 28 4 0x101a0343080d01a1440681d01a0741e80d0720740680d01a0740681d01a0741c80d14a0740685101a0740681d14a0341c81d01a074288295ba0741c85105a094368514820340e81d04a0741c81d04a0e4fb01a0340680d04a0340e80d01a0743080d01a0300eb452820141c83914a2941c8210720040681504203406838afc0680d0c20340681d01a0740681d07a0341c81d01a0340681d01a0740681d0720345281d01a0740681d01a0745280d0720740681d01a0a40e8390a20b41286d0a29040681d03a0940e8250725c80d01a0940680d03a0340e87d01a0740681d01a0340681d01a074068a558a0740681d01a0740681d01a0740681d01a0740681d01a0a40e86101a0740e8250720e40e82624a0741e81d04a51 = true := by decide +kernel
theorem c32 : R 32 4 0x80d01a0940680d03a0340e80d03a0f40683903a0340680d03a2340681d01a0940e83901a2941288503a0340e80d03a0341281d14a0341c82589a0740681d0a00c40e8390a21640e86101a0741e81d04a074128394f40688501a2144298910a1440e8d101a0700e80110a2140680d01a0340080d102034060222520340688100a004068810a2014008511022040688100a2040680c4fa0480d0720e4528a50720e41081d0720340e8250020e41c80d018084a0a9500a0040c84100a014008410320140280101a064108050020840c81901a0640281901a0341a83e0840680d01a14406d79043594108514820346aa2d00a0040280104201400821042234028010420c410821042014108204f18b = true := by decide +kernel
theorem c36 : R 36 4 0x40680d04a0340681d01a0741e80d0720740681d01a0340681d11a0340e83901a2956281d01a0940e80d03a0340e8a501a0e40e80d04a0740681d0720342c81d0a01d40e86101a0741281d04a0e41c81d04a0e40e83d03a0957f01a0342880d03a0940681d04a0340680d03a0301681d01a0741e80d1a20740681d01a0740681d10a035288253120740681d01a1540e8850a21640e86101a0741e81d04a074128851dc0680d04a0340681d01a0740681d07a0341c81d01a0340681d01a0740681d0720345282510a0740681d01a0740681d14a0341c82589a0740681d01a0a40e8390a20b40e82501a0741e81d04a074128393ec0680d0a00940681d04a0340680d03a0301481d01a0741e80d10a0740681d01a0740682503a34406a5104a9440e80d03a1401a81d10a1402681c0020340e83d03a0940e8251a230 = true := by decide +kernel
theorem c40 : R 40 4 0x20344280d10a214c48850420340e03d0023446880d0380b40088510a0340682501a034168015e20344080d01a0040680101a2040280100a0040683101a2040282100a084108811020144080d018a6440805102034063095a40680d0c22140688510a6240681d04a0044288501a0741280110a2140688501a0056280d04201400805002014008050020340a80500a0141080d01a0140680d0520140680c60a3080d1a2344c48d101a2142880d0380e40088510a0746880d01a0b40685104a014008010322040e85100a0040680d0320140092d01a0340c805002bc42880d07a1440c81900a0640680c52a0640699e034068500720340e82501a2156281d04a0340680d03a0301e81d07a0344281d01a0740681d01a0744280d4a20740682503a0340e8850181440e8500f20700280d03a0940e82510a2140e8251a20741e81d04a93 = true := by decide +kernel
theorem c44 : R 44 4 0x20146880510a214c480100a0540088510a2140280501a154428050081240080100a06400801042064408010020140281900a0140a819002065ee8050320640280505a0f82110a354688d13120042881500221442885042084280351a201406049002084028150420640080104206440801002084108190420140a819002065eec590420640c821040c44610420e41c8a514a0e40085102a0041c839072084108500620e4108010020642080101a054008050421040c801002084108190420140a81900206560c590420640c821040c344b000104008d100234400a510022140082d0022140082d018094008d10020040080102a0b0228010020541686d00a004028190022040087d0020040082d00a0041680505a0040c80500a0540282d00206402850092014168010320140c80c512f6 = true := by decide +kernel
theorem c48 : R 48 4 0x1002054008850020540088500221400989002214008310180a4008d10020540a86d0020040080102a0b02280100a054008810020540080d0020140a801102004008050020c4028150022040282100a0c40088100a204062915fc00815028164008d1002054008d100234400a5101a0940088500a054688010020041680100a054008010020040083100a004028010020040280102a014008050420140a80102a0140628d28c008010001040080502a004008150020040081500a0040a80507a0057c8011a2004c480110a0002a80507a014428015f22140080100a0040a8050020146a80502a0040280d0aa308010020540081500200400805002054028790021040083900205452885002294008390020e40082d00a0f4028390021041c8010020043e80100a0040a8050820040080100a0040a8050020141080502a0040280d06aa9 = true := by decide +kernel
theorem c52 : R 52 4 0x21440680d01a0141c80d01a0741caa501a0340483903a144068290720741c80101a0b42881d04a0340e8510720741c8010a2074288510a20e3853da4b42881c0721444285101a1447681d01a1403080510a0740e80d0a2094689890a22140085103a1440685510a0744280101a1542881d0c2074028510a2213f30a2034a081d01a354308050727b49681d01a3541281d0722940e81d01a354128a50723541c8011aa0746a80d0520e40e839002034148d503a0940e8051aa3541c8124b40e81d11a0744281d03a0740681c0c20144281d01a074128d1312034428010a20740680d0522140e8850020340a81d03a0140e81d109b7 = true := by decide +kernel
theorem c56 : R 56 4 0x20340681d01a0340e8250720341c80d03a0940680d018175a294100a0e41c8a500a2941c821072004068150420140680d0718b8d501a035a2a9500a0e40680d0a20e45280d01a2941c81d0a20341485103a0941c80d0721440e82501bde4288390020341685103a094028510a20e3b11aa0340681d01a0140080d01a074068050020340681d01a0140081d0a20341485103a0940080d05a1440e82501a0742880d0521440e83d0020341685103a0940e8050a21442833d1dc2880d01a1440283901a0747480deea4b58683914a0340685114a0e40e85101a0a41c81d072294068a50a20741280e25a1441c8010a214428851071d8 = true := by decide +kernel
theorem c60 : R 60 4 0x20340680d01a0340681d03a0342282103a0940080d02a0840e82501a355168050020140082100a0041082111a014008210620841080504208410348ec40680d01a0940680d1aa0340e80d01a0741283901a0e40681d04a0340680d0181840680d03a0340e80d00a0741e83901a0e40e80d25a0741c8a514a0e4028390035d40280d01a0e47701a034068050720340680d01a0740080d08a0e40e8390020340a80d03a09406b49072a94048390420e40080d01a0140680d0719680d01a0351cb4500a0e40680d01a0340e80d0720741c8a501a2940681d04a037ba83914a2941c821072004068150420140680d071a1 = true := by decide +kernel
theorem c64 : R 64 4 0x101a0340680d01a2140680d01a1840681d01a0340e8611a20346880d03a1840680d01bdf40e81d01a0140e83d1a20346881d01a344c48d510a004068151aa0140680d1a21a80d01a1840694101a0341c80d01a8e40680d01a0e40680d01a0740681d01a0e40e83914a0344281d01a2941c851072004068150a20140680d071cd80d0181840680d1aa0340e80d03a1840683903a1840680d01a0740692d03a2340681d0720345281d01a0740681d01a0745280d0720740681d01a1540e8391aa1646aa4101a0742a81d0c2074308393940680d01a0341280d03a0340681d04a0e40683901a0741280d01a03032b452820141c83914a2941c821072004068150420140680d071ac = true := by decide +kernel
theorem c68 : R 68 4 0x40680d0c20340681d01a0740681d07a0340a81d01a0340681d01a0740681d07a0340a81d01a0740681d01a0741e80d02a0740681d01a0a40e82501a0b40e82501a0741e81d04a074128246fa5c80d01a0340680d01a1441080101a1140680d01a0340080d1020340680101a2040280101a204108050020340a8211022040288101a03406374e140606101a034068511da0340e03d01a0701680d10a0700a80d0181740681d01a0700e80d10a0700680d03a1440e80d03a2140698903a0340e8500fa074428510b23b47e8500121440e829038c540e31510a8880d01a1440681d04a0340e82501a2140e82501a0340681d0181940e80d03a0f40688503a0340e80d03a0340e8d101a6240e80d03a0342a81d10a0342c81d0c20340e83d03a0940e82510a51 = true := by decide +kernel
end Lu11d4
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d4
theorem c72 : R 72 4 0x2014028040e20f0368050a20840685500a0342a80500a0140280501a3503e80d00a0340280500a1440280d00a0340280d0aa0f48880501a2140280d0aa0140685510a0f80500a0140206900a3541080501a0a40280501a0a4028054721440280500a0140685101a0140680500a0142283900a0141c62e014108210a23b40285100a0840682900a0840682900a3542807d01b9c73680d042014228390420841088d0420e2d500a0842885100a1440283901a0e40282101a0a40280dcd2fa41080508a0e41082107112 = true := by decide +kernel
theorem c76 : R 76 4 0x80d10a034428853122141080d0381940e8011a23440680d01a0040680d00a0340680101a0140280101a014028010420841080d00a0c35901a0e41c8a514a0e4108514820041c83903a0741c8390420e40e8391aa8b402801042074028010420741080500208410805002084188210422341082104223410f5107c0680d0a20340e82501a0741280d1a20741280d01a0340e80c1020740681d07a0346881d01a0740681d01a0746880d4a20740681d01a1540e88501a1640e86101a0741e81d04a0744281d04a214cf01a0340680d04a0340e80d01a0741283901a0e40681d04a0340680c102d17228050720e4528a5072087bc8390020340a82100a0341c80d071c2 = true := by decide +kernel
theorem c80 : R 80 4 0x10020540088500205400885002214009890023440083101a3b4008d10020040080101a054160450020140a8011020040a80101a00402815002204008010620140080502a00440805042014188011020144080d27a9eb496ea004060410020040080102a0040080102a00402af910a624428010002140088510a0040009900a3457c8850020040080102a004028050020140a800671f980100250400801002054028410720045288514a0e41c8010020b4008390720040009100a0e420839692dd400801002054028410020040080102a004028050020140a801cea258012820040080102a0141c80114a21452839072004008390720040009100a0e41c839692dd4028010020040a80100a01402801ae9a1 = true := by decide +kernel
theorem c84 : R 84 4 0x100a0e40283954a0145288514a0e40080502a0041c8390720140280c0d20e402805002004068190820140280100a0540080502a0340280d00a104068410320140c8010020140a8050320041080501a0540280500a0540c801032b0402819032014023c98bc008010b20040080102a0041c8010fa0040a805002014008010020041c80114a0043e80102a01400805002004528010720043e80102a0140080500214412851072014168390020e42883d0a20a40282d07a1b40082d00a1419eb2a00400859002004008150020e40080100a00402819002104008010020e4008a50020040280100a10400819002294008390020040280100a1f4008190020e40082d05a1b40682500a0e4008190720340280505a0f4368010320140c80d052eb801002004008010020840e8050620e400801002164008010028b4008050020140c8010020040080100a00402801002004188050020141880100a084468010320c40282111a25 = true := by decide +kernel
theorem c88 : R 88 4 0x4108d11aa214429890021440a80110a214428210421403c8d100a0341e8010424b41082103200400821032204008010420641080d02a0141080502a064008197bb16410819032084103d928c10839072294528390021440a8010720e41c8210421403a83904200400819082004068150024b420819002004108190420340a8050420140a81900206560c590420640c821040f547700a0f4028d100a3440298900a0d4028d101a2140283d01a0f47406d00a2140280500a0140a80d0182340680501a0640288100a0141e81d00a0340280d07a0140c85101a0302480501a0f40281903af740280d07a0140c80d0320341e83c7a2f680500a0f4028d110a01442885312004028150022144288500a014060711a20140285100a0140604900a0140683d0320140c8010020840c8810020040281500a0640082100a0340a80500a0140a819002065ee8050320640280479ad5 = true := by decide +kernel
theorem c92 : R 92 4 0x2084428d510a214c48010a2164008d11a22140e82127a0842807d1a20141080c11a0041082104220428801002144108810020041088104201418881002205eec5d0420849e881102084103e12e402839072294528390021441681d0720e4108510520e410839072354008010420740080d0fa0042881d00200410821042014188015820841082111a084108207ba04801002000448011a20040080c0a2004028590020040080102a004688010020542c8fd00a0040280100234400a510020040280100a0040682500a2140285910a004428515ba014028590021640680d0aa7d801002004008590720041c801002004068590020040282d0020051c801072004008150020041c801072294008850020040280100a0045283901a0e400839072b740080100a25 = true := by decide +kernel
theorem c96 : R 96 4 0x20041c801002164008390720e4528a50720341c8010720e4008010028b4008010020040280161ab140081d0020040e5d6004008010020541c801072004008290020340080100a054008010020b40083968a5041c8a514a0e41c8010021f406839ac20e6b0801009b78010720e452801002054008390722941c8390020341c8010020c4008010025040c84100200400841032004008150020040080d00a004028150320040c801c420040c801032064028ee0040a80110a0040a81512a0044280110a005288011a20041680c0ba0044280102a004008010020540080d02a00402815002064060210020140a8010320540c8010020140280502a0040c8050a2014168010320140c80c682bf = true := by decide +kernel
theorem c100 : R 100 4 0x40080105a0041c8390020e41c8a514a0e4068390020e41c80100200400a2d0028b4008050020040009d45aa560680103a0040081cd0c0080502a0741c83900a0e41c8a514a0e6bc80daca0e40e8390720040080100200400a2d0028b40e8050820046aa2dc7a1042081d03a0740e81d038f93c70020041a8010720e40080102a0e40083954a2945283901a0e40083900200400815002004008010020340a80100a007ac801002a5402801002b1400801009ee80100205400801002004068150020143c8010820041c80102a004008010020b40683d00a004208390020040087d00201400ac500a10400801002014028050020140280502a0040680d06a51 = true := by decide +kernel
theorem c104 : R 104 4 0x1002000488390020e4008010020041680100208416801002014188010020041c8390020e44280114a2145283901a0e4008390720051c80145a004008050020040080100a004028010021440080069a72801002074008310020040081d00a0c4008050720e4528a50735e410d6503a0e41c8d545a0740e81d03a0740e3e8b54008150020e400839002294008a50020e41082503a0e4028310720041c801002164008010028b4008050020140080100200400805002014008010020c40280100a0040282111a01418801062014103493ec008001220041c8390020040a8010720e41c8a514a0e4068390020e40080100205400801002004108010020140a801002004008310020040080100a004028016ea014008016f230 = true := by decide +kernel
theorem c108 : R 108 4 0x80102a004008010020540080d02a004028150020040a81512a0040680102a0140a83d22200400885002624008850021640283d00a34400af91a200400805002014008051aa0140a80100a031aa99e0040a8010020040080101a0540080502a004008150020040081500a0f400af90020040080013a0341e805002be442801002014028050020140280502a0040680d0aa0f80012a0041c8010720045280114a0041c8510c20041c80505a0e400801062004008010021440080505a00400801002005ba805052004028010020040280100a0040285100a0b40082d00a1455099e0040a8010720041c80102a2944280114a0041c8010720040a80d04a0041c80502a0e4008390020040a8010020040094100a004028010020040080125a0141480100a0f400801002014008050020140280502a0040280c6a2bf = true := by decide +kernel
theorem c112 : R 112 4 0x80102a0046880102a004428011a20052880d04a0044280502a214008d100200400b490020340a80100a054008010020040083100a004028010020040280100a0040282100a0540081500a031b299e004008010024b4068150c01640080502a0f45a801002054008d100234400a510022140081501a094008d100a0544280110a004008010020c40280100a0040080100a0040280100a01402815002014063614440009900234400801000214008d40aa004028590020040a8010b23444280110a004c48d50c2354688050b2214008d100216400801cf20042c805000274028290020040082d00a0040280100a354768050b20042c8051a8d757f002054008850020042c80100200418801042004028410020040a80110a004428014a20841281d10a01418885002214008010035f4008050020142280100200418805002014008050424f4028310020c4028206b29e = true := by decide +kernel
theorem c116 : R 116 4 0x20041880110a0042c80110a00442801312080408011a2014188850020c400801002004188010420c4008050620040082d0021440080506200400801062014008050020141093d00a0c40083100a081bc9f60040a801002004008150020340a80100a0541e0190026540081500221400885002624008d10020c40602d0023440099510a0040a80101a004028150022040080100a004028150022040282100a0c40099500a654063715a4008150020040a80110a0040080102a004068150020140a8011020040a81512a0040680102a0140a83c0220044080110a0052880110a0042c80c03a014428011023440080100a00402815002204028d500a1640088100a2040636d6ac008150022140081500234400885002624008d10020c406061002344008010020049680d02a0943680100a054008810020040080102a0340080502a004408010020140080502a0044080500a014188011020144080c6d2b4 = true := by decide +kernel
theorem c120 : R 120 4 0x40e81d0a20741081d0420c41486d03a08446add03a0844681d0421447682103a0851681d0420741081d0a20742885503a0840e82103a0841083104208410821042234108310420844688c7da5c8010020040a8010020541686d0020356e80100a054008150020040a8151fa0040080168a50400805002014008010020040080500201400801002014008050020341080502a0040680d11a5181502a2540a8150fa0541e81507a0540a8150fa0541e81507a0543e81507a0541e81504a0a41e86d05a0f41237cb5400801002004008010020c41c8390020840e8050638e400801002164008010028b72280100a004028010020040080100a0040280100200418805002014008050020c40282111a30 = true := by decide +kernel
theorem c124 : R 124 4 0x80102a004008150020040080102a0040a80c152004028190020640a8010020040a80101a0540080502a0040c8010020040083100a004028190022040a8810020040280100a0540081900a0840281901a0a40a3f54f4008010020540080d02a00402815002064008150020040080102a0040a80c14a0040081902a004008010020c40280100a0640099502a2040080100a004028150020640282100a06406855028fc4cf002054008010020040080102a0040a80d1da004028190020640a801002054008010020040280100a064008410020040080100a004028410020640080100a004028150020640282100a0640683502a1c4fb002054008010020540080100205400815018284008010320540080102a0040080100201400805032004208010020040080500201420801032004008050020140a801032014108050320341a8150e272 = true := by decide +kernel
theorem c128 : R 128 4 0x101a0342880d03a0940681d04ace40680d03a0305681d01a0741e80d4920740681d01a0740681d2520366a82572a0740681d01a1540e9290a02d40e0a501a0741e81d04a074129291dc0680d04a0340681d01a0740681d07a0346481d01a0340681d01a0740681d192035228252520759c80d03a0340e80d03a914068c904c4c40e80d03a0341481d1921442c81c1420340e83d03a0940e8251928880102a0045480100200400801252004068014920140c801022924008010020049680d02a2a4a480100a064548010020040083100a004028190021040080100a004028150020640280500a4d40081900a064068294f400801002004548010020046480101a00464805032004088c90020040a8010020040094100a004028190021040080100200496805152004028191520040c8010020140080502a0040c80500a0149a8010320140c80d06ab4 = true := by decide +kernel
theorem c132 : R 132 4 0x400801002004068150020140af85002054008010020540280102a0141e801f020049480172a0049480017a0141e805492007c09290020040280100a0040280500a0540080501a15477002054008c900232400a45002914008c901a184008c900a05464801002054008010020040280100a004008010020040280100ace400801002014008050020141080502a0040a805018e04a301a0342880d03a0940681d04a03494e7d03a095fe80d01a074060b103a0340e83d01a4a40e80d03a0340e80d03a92406b9503a0340e80d0aa0749480c1720705480d03a0f40e82503a4a40e8252527280d01a0940680d03a0340e80d03a0f4068c903a0340680d03a0340e80d03a32406a45cfa075fe80d03a0340e80d03a914068c903a0340e80d0520746480d0b20747680d03a0f40e82503a3240e8251927d = true := by decide +kernel
theorem c136 : R 136 4 0x4008150035a49480102a00494801252005ca8012520041880c162005248051024a4008150020040080102a004068150020140a9bd0020540080d0020140a801102004008050020140a8011020141080506200440805102031c6b2a0040a801002004008150020340a80100a0541e019002054009290024a400b950024a4008310182b400a490020540080d0020140a80132a004008050020140a80132a01410805062004ca80532a031c49f60040a8012520040a8012520049480172a034128012520140aa490020040080101a0540080502aff4008010020041880500201400801002014008050020140280502a0040280d0523b80102a0049480102a004948014920066a80d04a0049480502a4a4008010020540080d02a00402815672004008010020c40280100a0040080100a0040280100a084028150020540280c70a51 = true := by decide +kernel
theorem c140 : R 140 4 0x10020c400801002004008010020c40683d0020140c8010320c40080105a0040080100201402805032004208010020040080d00201420801032004008050020140a8010320141080502a0040c80d0320341aa220140283500a0140e89d00a0640c80500a01402805052014b080d2c20140080d02a0640281900a01064cbd902064208410320040c8010320144e7360140280500a0a40296101a5840280101a0540c8050320140e89d00a064028050083165ec81032104208190020640081900a2732d00a0d40280500a0140280d0383040689d07a0140281906a0140285500a0140680501a0140681900a1040280501a0140680501a1040281901a0140680501a0540281901a0140681500a0640683513a72 = true := by decide +kernel
end Lu11d4
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d4
theorem c144 : R 144 4 0x80d01a0340686101a0740680d03a0946480d1920340e82501a03068c85282014648c93b20246482119200406815042034068c901a3235901a0343080d01a0740681d01a0741480d1920740680d01a0740681d01a0746480d3b20740681d01a0740681d08a0346481d01a0740682903a3242882d7221441280d03a0940e82503a3240e8251927280d01a0340686101a0740680d03a1840680c19b214a0805192324ec8091920846480101a0541080d01a0346457e0340686101a0340e80d03a0340e82901a3240e80d01a0340e80d03a0340e8c901a7640e80d03a0340e80d03a114068c903a0340e80d0520746485105a094368514820340e82503a0940e82519267 = true := by decide +kernel
theorem c148 : R 148 4 0x101a0341280d01a0740681d01a0741e80d03a0340680d03a0340e80d03a0366c81d01a0740681d01a0740681d01a0740682903a1441681d04a0340e83d03a0940ea4503a0944b002054008c900205400e85192004088011920046480105a030688013b2014408c9002054008010020040a80101a0540080502a0044080102a0543680101a0067680502b4d40080100a004028150022040285100a0c40088101a2040639975c008150020040a8011920040080102a004068150020140a8011020040a81512a0040680102a0140a83c022004088013b2004648010b2030668053b2004008050020140a8011020146a8050b20044080d102031caa7a0040a801192004648013b2004088011920843081d192014188c90020042c8010020074080100a004028010020040080100a004028010020041880500201400805042234028310020c41082072267 = true := by decide +kernel
theorem c152 : R 152 4 0x80d01a0340682103a0740681d1d20340a81d01a034068610c03941082d01a07406a9503a0f40681503a0340e80d03a0f40681d07a0340a81d01a0741092103a0a4108310420340e86103a0742a81d0fa7d801002004008010020040080d0020140c80102200400859020384008010b20040880100a014028190024d4008010b20040080d0020140c8022720042c80101a0d4008050320040c85900a084028190020640681901a115690020041a80151aa354681951a004008010020d40080d002004028150320040c8010020c502941032104208190020640080905a0640c808dbc0113500200400d690020040080101a004028190020640080102a004008010025040280100a064008410020040080100a0040284137a0040c8010020140080502a0040c80500a0149a8010320140c80106a88 = true := by decide +kernel
theorem c156 : R 156 4 0x100a0142a80500a0340e80d00a0340284100a0141480500a0340eab82220341280501a0142083500a0140681d01a0140684100a0840280d00a0340280d13a0140681500a0341a89d1dc0e80500a0744e8210320640e80503a0840c8410420144e80d13a0140080d02a06402819c5b024208190020644e8010320244e65a0543681502a1b4aeb3102a0b4180e90620f40a81512a0542c89502a1844a81507a054300e502a0f6528c50aa3b4148150c21f32d01a0341280d0433c40280d01a0740680d03a3a40080d02b2940eca501a03074a0501a014008050024840280101a0540680500196 = true := by decide +kernel
theorem c160 : R 160 4 0x20140283500a0140289d0320240281100a01428821842036108050320340c81900a06402f890420642080500a0341080d00a064068190320140c8010322749a81901227435042034028cd03202410849c23026108518420640c8210323541093d01a014101190321041080d00a084148010323349a81919a084668050320840c809199ee80506a0140285500a0140280d00a0d4068cd04a0140681900a0641a80500a0840e80d06a0140683500a0640280501a1408a80d00a0340c8051020840280d00a0340a8050320346680501a0540281901a12466a4e0140e83500a0755c81d13a0840c81903a0140e81d0424f40296101a5840280101a0540c8050321441011597b2040c8410820640081913a0040c809139e3 = true := by decide +kernel
theorem c164 : R 164 4 0x20140215d00a0140215500a0140c801008e94028050a20140280c24a0140c80d03201402821032104028050086940280c20a0641082100a0309680500a4d40c81900a0141a8960140280500853402805032004023a100a014028050a20642080500a0140214500a010c280d00a0340281901a0640c8050320140280434201406101032144288050184a40280526a0640c80500a0a4e500a010ac805012014228a900a0640080502a014028a900a1440c84100a0145497500a5d40280c1f20649a80d26a144548051525250a8056524d40c81900a0140a8120142a80500a0140280501a014068cd00a0340c8050220a43880500a0840e80d8422a40280d0320140c8a900a0140685023a0340280d0320142082100a0340280d02a0140c82119a014069350420640684919a93 = true := by decide +kernel
theorem c168 : R 168 4 0x20140217900a014028050320240281100a0142882100a030948050320340c805f120840c84100a0140682101a0140c80d032064028190020340a8190124d40c81901202435012014228a900a010ba80500a0640080505a2a4ba805008584028a9152144548051525250a819152014028210321040280500a0308681926a0349a8056524d40c81900a0141a8c2024548050085c40280503200402831152014028053e2064208a92ea0140214500a2a45480d1522a50a8191520645480500a014068290324d40693500aca49a819032014028311840280500a01402844290544028a901a0140613100a0340c805028591d480500a014548043120346a16901a0140681900a104028a900a5d0b69750a2014068050183f07610900a064281410a22a40612515252402a150a20a40285126a1440c80d0320341e1a87f338 = true := by decide +kernel
theorem c172 : R 172 4 0x2004008590020040082d0020440080100a0040281900210400801002044008110020040280100a10400819002044008450020040280100a1f4008190020b40082d0586f40682500a0a40680500a0b43a86d0020640681901a0a5950020c400801002004008010028641880d07a00402819002064188010020b4008010020040280500a064008410020040080101a004028410020640080100a004028150020640680500a0540081901a0640683549c02844320634028a900a0140280501a0140613900a0340c80502066438805152014ba8202820745480c25a2a4a480542a0340c8a900a014068d433a0340280d0320142082100a0340280d0283d44a805032084248050424d41081901a064068490930c80500a014228051520140280d00a0309a80501a06402810302174028a90086540280501a354f880d00a0340c805082014548052ea0309e8511520345480542a0340c8a900a0645485100a0340280d0283c4368050321443a8050a24d42881901a064068350eb2d = true := by decide +kernel
theorem c176 : R 176 4 0x410821032074028013da4b4108a9152064548211522a4009690425a40c8011021040280120a084101d10320140080926a414028210420242470a00418801022004088010220040880108a004168014320c4068250020c40281902a0040082d0020040080100a00402819002104008010020040280100a104008190020040280100a0540081901a0140281528a0040c80d0320341ab5604408889022044088110f2044148110220440881108a0440a8110220442284502a1143a875052a14168250495f8090122b4048090121d404811014504048090120140480901202408809022024048090120040480902202422809012024048010120243c8090ea016c0829b02026e480900c4f4008510a251 = true := by decide +kernel
theorem c180 : R 180 4 0x80500a1540280500a0140680501a0140280500a0140680501a014068050520140280d00a0340280d00a0340680d07aa1402831d120740282501a0a40e78e0543681502a054188143c20541e8150620543089502a0f40a87d02a2541e81507a0541a1e907a0c41e830aa400831002004008010020041880102a08400805002004f692d0420c0ec1dd00201400801002054188950021f4008150622540280100a0040282100a0f40080506a080f280139a0c4e68050025c80506a0140280500a0141080501a0d40281501a014028053da4b4108351525240280d06a2a40680500a014b48352d20340280d07a1f0ea80502a0340280d0420341e90501a414028203a20141880d00a7d = true := by decide +kernel
theorem c184 : R 184 4 0x400831002004228010020040080102a0343080100a06414801032004008310020040080100a004028190021040080100205400805002014208010320c40c8010020140080502a0040c80500a0140a8010320340c80106ab480908a024048090120250c845012234048091021e406861012024048090120242280901211404819012024048090020540488101a02404809002054a280100a0c400881012044068052340480908a02404809012ae404809002028a280100a0c404809012024048090020540480100a0a4048090120240080901a024048090020554280d00a004048110020241f0121140480901202404809012024408090220340480901202404e1125a024228a91520240488115202482809012024008150f87540481901a02404809002054828050625a4b48011020240880d00a72 = true := by decide +kernel
theorem c188 : R 188 4 0x80229a00401149002004008010028640680100a064008190020040080101a0c4008050820040c80100200400bc10620140080503211440801102004008050020140a8010320140280526a5140681900212511003e3400801002004008010024141080100a06400811002004008013da0841880100a06400819002004008012d20c4b48050020140c8451020042080120a0040280100a0540081900a0840293520a0840c8010929e80500a0140281d0520140682900a0341480500a014028050520340280d0f20140685500a0140280d00a0340280d00a0340680d07aa14028157220740282d01a1540283e004228303f20040085900200400801002054061f50020140c829002064008010020540080d06200400801002004188050020140c845102004408010020140080502a0040c80500a0140a8010320340c80109293 = true := by decide +kernel
theorem c192 : R 192 4 0x4008310020042c8010020040080128a0c4068550020140c829002064008010020040683100201418801032004008010020c40280100a06422881002204009450020140080502a0040c805043944028152720340c801092b4801002164008010020040280100a004208010020b4008010020055c83100a0a4028050520042080100200400805002014208010028a400805002014008050430f40281550a03400835234011510020040080100200400a190420040281900204400801002ed400821062004028190024d400801002004188050020140c8451020049a801003d740280100a0640081900a514108050325141081900212527003e3400801002004008010024140680100a064008410020040080101a0c4008050320040c8010020040083100a0040281908a204008410020040280100a0540081900a01402f9120a0340c80109272 = true := by decide +kernel
theorem c196 : R 196 4 0x20042a801002004008010020050c81501a18400805032154008010620040080100201400805032004208010020043e80100a004168050820040c8010020140082d00a0540081900a0840281528a0340c8010ea9380d01a8640680d0388040080d03a1840081903a03400af101a0641080500201400819012204408050020140080d0620340c80500a0141080d28a0640681901a0042481901a064068010925180500a1540280500a0140680d01a0140280500a0140e80501a0141480d00a0140280d00a0340282901a0140e80d01a0141682841a0341ea8503a0741280d0520141683e01402a1900a07402801032034028055e20140c8050020140081901220440805002014188050320140080528a0640081900a06400801091b7 = true := by decide +kernel
theorem c200 : R 200 4 0x40680d1aa0840681d0c20340681d04a0340681d0c203406ce90a20140480d01a0742881d01a0740681d01a01400b9101aa140680d00a0336f01a084108511da0340e80d04207412821042144128d50a08264294100a084008210620861a821042014105520341085100a1440681d01a074108210a2094f692d042005c880d452084108050410780106200400205002004008010028640a80c3fa004028190520040080105a0040283100206400801002004188050020140c845102004408010020140083100a0540081900a0840281528a0340c8010927d = true := by decide +kernel
theorem c204 : R 204 4 0x8010020d40080128a0040681900a004008010020040080d00206402819082004208010020c4a0941eaa064208410320040c80128a064046de004008010020040080d0020140c8450020041680100200400ab900a014028010820040080100201400805002004008050020140080500a018ad15501a003dd002004008010020342a801002014188010028e40080100201420801002ae40080500a104008010020040280108201720801002a14046b2034068510420710080d03a1840681c3ea0340680d03a3510481d01a0742a80d03a2340685101a0740681d01a0740681d01a1540e8510b2e442886150a0743081d04a0742a81d04a3b = true := by decide +kernel
theorem c208 : R 208 4 0x400815002004008010020843081d00a0c41486d0020042c8010020074680100a004028010020040080100a00402801003a2400805002014008050422340283167a0840087512c008310020040080100200400ab90620341280500a06414801002164008010020040280100a064008410020040080100a004028410020640080100a004028150020640280500a0c59e80d0320041a9ca00400835002004008590039540080d032014008010020c400801002004068010020140a819002064008010020c40080100200402801032014ca841002104968050820142081900206400bb5032024e50020041a8010020042aa190020340c8050020040083100200400801002034168010320140c84100210674801002a540281900a064208015e21040c801032004a28190121a = true := by decide +kernel
theorem c212 : R 212 4 0x8010020040080c40a004028590020042c8010020042c805002154028550032a400801002007cc85900a154028050aa00654801002014008050020140280502aa14068010aa25801002164008010020040680100a10400801002004008050020142280195200400801003e6418805052014028290032a40080100a0040280100a0140281550a034008750d4008590020040080100200400e5505a0343080100a1042a8010020c4008010020040680100a0b4008410020040080125a0141480100a10414f950026540080100a004028150021040280500a0b5da80d0820043aa7a004188010020041880100200400a190620341280100a06414801032004008310020040080100a0040281908a064008410020040080100a004028410f2104008190020040280100a0540081900a0140281550a0340c80106abf = true := by decide +kernel
end Lu11d4
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d4
theorem c216 : R 216 4 0x200418801002004008010020c40090504200402819002044008310020041880120a0841880100a064009350021640080120a004b48312d2014008050321144080126a004828016ba0c5ae8050020c40281906a7340081900a41410a0904206400849864008310020042c80100200400801f420c410209002014408290020c400801002004188010420c4008050620044080105a0042880100a0b4228b50020040280100a0540088100a08402831f3a084408010928880106200400859002004008010028640a80d0c200402881052004188010020040080101a0c400805062004408010020040083101a0040288108a2040080100a004028150022040280500a0c7ce80d10200424a4e004008010020341880100a0c43c1f900206400859002004008010028641880d0c2004028190520040c8010020040083100a0040281908a204009950020040280100a0540081900a0140281550a0340c80109293 = true := by decide +kernel
theorem c220 : R 220 4 0x402805002064009ed25a014549490322a40296900a5a7248050320344084120a014008050620140683d032014008044724d48281901a06402819002004247ba01400819002014f8b413e27c54ac0d0327c4209ed25a0045494900a0040282d0322a40c90500a0040282d00a0341e81900a004028ed26a4140c80d0320140c8010021d4350020c400801002004008010020840080503200408801002004009ed0445745480100a0640081900200400801a9a0c6a68050020140c8451020042080120a0040280100a0540081900a0872880526a4e410819002125530020c40080100200400801062004828210020140c801022004188010020c4009050420c4008050320049a8010b2004009050025a41896900a0040281908a2040093500241400b5d062d74028010620140c835002064029050428240281920a0840c80109322 = true := by decide +kernel
theorem c224 : R 224 4 0x1002004008010020040082d0025242880100a06400849002004008010b20b1108012920042c82c45a0140080503211440801082004168010025240082d0588c40280105a014168283ba0040c8050a0874029350524d4029490a0894288190021d603042081088a904200410801032014548210a27b45480142a8540c8a92d2084b4805002014008190122042090500a004028010420c4068210c20640282100a08504a0926a4140c821032034008490320840c80d002125530a22a4288010a20040c805152085a09f13e201400805002064f8841152144289ed152014549490028550a8051522a40085105a064548191524140280100a0042882d01a1441281900a144028514128249a9050321440c80d0021d40c851032034008358bc288a90a20040c8211aa144168a91aa1410a8050020040c809102104288a90a21410c805002144288503b20640280125a1449a85126a014549490028550a8a90a21411a81900a064288010ea064288190a288 = true := by decide +kernel
theorem c228 : R 228 4 0x104214678805032014108293da4b4108a9152084008191525a41096900a0040c80910210482805002034101e10320840280126a4140c8210320340c8050320340084907c6acf100a0640285106a085a094100a0040c9f10827b4968a900a0040c8a90324140280101a144128190a20140093520a0642881901a0640281901a0041a7ba00418830452004a48010020040080100208400805032004088012920041880105a004f694900a06454801002004009690625a40280100a06422881002104009050020140083100a0541a895002064028214120149a90504206400849704008010020b400949002004008010a200402819002044008a90020c400801002005a0d85b0a01400805033614008410025240082d0020b4009ed152014a480105a0140c8a9002064a480120a0040280105a0140a8290da0040c8050a28240293520a1440c8010eb38 = true := by decide +kernel
theorem c232 : R 232 4 0x22cc5840080100206404801022005a09410320142080100200418801002005a08016820141081900a064048010927b4968a90322a40c9050020140a81926a4140c8090841080101a1f4008210320041085046a0050492d0422a4a4819152004008d50424f40c80910210400801412014101e90324d41093501aca49aa0903201406834fcc1080101a1f4008210320041085046a004f692d0428550a81942a004008d50424f40c80910210400801412014101e503200410819042064069354120640280d06a048010620040083100200400801062004b4821002014408010f2004008010020841882c442004028810ea20400859002144008050b2110f68012d20041883047a0140080502a0d44a801102014b482127a08440801092a9 = true := by decide +kernel
theorem c236 : R 236 4 0x2004188010020c40080100200400821002014408010f2004008010027b4968210608511680100a20414881002004008012d20c4b48d500201440845102004b480100a0040281506a2540088100a08402cad2d208440801092bf80106200400801002004008010420040281900204400801002004f692d0420c4549490020140c8a9002004008012d20c4b48050020140c8451020042080120a0040280100a0541a8950020640282100a4d48282103200424afe004008010027b6308210608411480100a06414801002004008010024141080100a06400811002004008012d20c4b48050020140c8451020042080120a0040280100a0541a86d0020640282100b6248282103200424aa6007431690020040c809002044f692d0022a4a4819152004b48012d20040c805032104008010025a40096900a0740c8050320240087920a004028150324d4828190120f = true := by decide +kernel
theorem c240 : R 240 4 0x80106a00400801062004008010028641680d04a0040281904a004008310020040080100a0040281908a064008410020040080100a004028410f2104008190020040280100a0547486d0020640280500a0540a80d0320041aafe00418801002004008010020040680100a0640084100200418801002004009ed25a0345480100a06454801002004008050020140c845102004208010020140080502a0d4ae80103201402805f22414068190021253d0020c400801002004008010020840080539a00408801002004009ed25a08418218462004029cd2ea004008010021641823d00a004029cd08be9400d8d0020c4008210020141883512a01410805d22d74109cd002125530020c400801062004008010020c400969042004028810021e4008310024b4008010020c40096925a084188a9292004028811520042c8011aa004028590887c4009690020c40280100a0541a895002204029690424f402cad2d208440801092f6 = true := by decide +kernel
theorem c244 : R 244 4 0x8510a0904288210a2084288210a290410851042354108d5042144108510423546a8510a2144288510a2144288510a23b5f68510a23b5b0b610a2144128ed0da144288251da364610020c400801002004008012720041080100a0640081100200400939002088b680100a0640093500200400801062014008050321144080126a0040093904200402819002064028212720140c9390420640084549c008310020042a8010020040080102a0343080100a064148010020040080d0620040283102a004008010020c40280100a064228810022040080100a0040281506a5740081900a0140281502a0340c801092888010020040080d062004028310f07e400855002004008010028641880d0c200402819052004008010020c40280100a064228810022040080100a0040281506a5740081900a0140281502a0340c8010927d = true := by decide +kernel
theorem c248 : R 248 4 0x100200416801002004008210821040080100200400801002084008010020c4a094132a504a084132a00420a922ea1040280102196801000924008010020041080100a004208010020b40080100200416821482074028010820b4008010020040280100a104008010020840080500201410a917da014108350b21746104235404821042141208510020340282105208400821042014108510020340282106a0840080d00a0856eb61042b756e80d01a084146b2354108010b2004068050a2084108514820042881d01a0741034500a00406805042004068050438e411171d2a034068210698b = true := by decide +kernel
theorem c252 : R 252 4 0x10020c400800492004008010020c400831040904008050320040c831002004008010420c4008050620040c801002004008310a200402819002204188810020041080100a0540081900a085d0b6100a064108290621c55300091400801002004008211da00400801062004008010020840080500200400801002014008050020040082100201400805042a48bc8050420d41685cf1c00859002004008010020042480105a0847680100a0640081905a004008310020040080104200402819002104008010020040280100a104008190020041080100a0540081900a08548b6100a0641083505a175270020041680100200400821032064008010020040082d002084008010020c62a941032104208190020040ca9103a0640280102196 = true := by decide +kernel
theorem c256 : R 256 4 0x40283500a0140280500a0340283501a0641280d00a0440280506a0140280d00a0340c80501a0140280501a014068050320340280d00a0340280d00a0840280d00a0c41f002054008390020e4008a5002294008390420940083900a0b41c8010020c4008010020041080100a004008010020040280100a004008010420040280100a0856117d00a0b40082d00a0841a972004008350020e41c8010720e4528a50720e40080d0720641c801002004008150020340080100a0540c8010320040083140a5040c841082064008195820040c81900a0f8010b200400801002004008490020b4108ed0020140a8010220b42e8010020c4008010020041080100a054008110020040080100a00402815002044008010420040281500204410a916c251 = true := by decide +kernel
theorem c260 : R 260 4 0x400859002004008010020040082d01a184028050320040c8010020c4008010020040680100a064008410020040092d002014028050820040c8010020340080502a0040c805042a440282d0020640281901a0d527002054008010720040080101a0940280505a0e40080106200400801002034008050020040080100201402805002004008050020140080500a0141680101a0341a8120340682501a0340e80d03a0340e82501a0740680d01a0740681d01a0741c80d58a0740681d01a0740681d01a0740681d01a0a40e80d0b21447680d03a0940e82503a0e40e8251840024d002004008010020040082d01a184028050320040c80100094400801002004068450020140c8010820040080125a0040280561a014208010320040080500a0140a8010320140280505a0040c8050320341a82d0bab4 = true := by decide +kernel
theorem c264 : R 264 4 0x40680d0c20340681d01a0740681d07a035dc81d01a0340681d01a0740681d01a0740681d01a0740681d01a0740681d01a0a40e80d05a0741280d03a0f40e82503a0f40e82512c048090f20240480901200404f4d0020242280101a0d4048090120240087d0120040480101a094048090020240080903a024008590120040484503a14400808fcc0680d0c20340681d01a0740681d01a0340681d01a0740681d01a0740682503a0340e80d03a0340e80d04a1452080d03a0341481d0a0cf41237ce6c008350020041c8010020040080105a0341280500a0641c8010020c4008010020040680100a064008410020040080100a014028410020640080101a0040281500206402805582014168010320340c80d06a88 = true := by decide +kernel
theorem c268 : R 268 4 0x100a0113480500a0740681901a0640280500a0113080501a014028044e2814a08190821040c80103207400819032012eb00a0d40280500a0840e80d00a0341a80500a0142882900a0341480501a0a40280d0420340282d01a0143a80d0424f40682109008442c913d21807284d3ca064668191021a80500a1440080500a0140280900a0141a805002024108010120140880c03a7d4f49191626d4349193ca204668811017580500a014028050120140282900a1440080100202428801012014089f53d24666080c19a6d4d89193ca2046688110175 = true := by decide +kernel
theorem c272 : R 272 4 0x100a1440480100a011408050420d40080901a084028010120142480100a0040480502208402815002024028110180940ca350ca1a4268910a25240c819032063f300a0d40280500a0140280d03aa840682500a0340c82500a0141480500a0340280d00a0340c8050820140280d00a0340280d0820140c80d00a0340280d02a0140c80d00a0c41082d00a0640681901a0d4fb00a0141a80500a0740681901a0140280500a0d40280d00a014068290320140c8050089f502941032104208190020640e801032064026b20113280500a014028050420755080d0c2014068190c20140c8050089b4028050420140680501a0640284100a0140680501a0140684100a0640680501a0140681500a064068204ea084168210320340c80d06a93 = true := by decide +kernel
theorem c276 : R 276 4 0x2014028210120040280500a014028090020240287903a00404805022030169f53d2464589b50d2464f288119a204405d60140280500a0840480100a014048010120143c81d002024028119cb5b4060ad69a2c60e9b169adc4ca8cd32a652d500a014108090020140283500a0114080500a024028010120143c81d002024028110180a4fa9e92322c4da869232794408811022034300a0341080d0020340682101201402805012014088c1512064bc8650ca1344881c3fa0640c8190313e = true := by decide +kernel
theorem c280 : R 280 4 0x40283500a0142a80500a0140680451a0340c82501a0940281100a0141028900a0341a8050320140280d008a440681900a2040680501a0140681500a0640680506a084188050320341031128c0283500a0140280500a0340282901a0641280d04a0140880500a0d40280501a0140681900a1040680500a0140682500a034208050320340283501a0140681500a0640680506a084168050320341030d3ec0e8210120840080502a0740081d03a004100355eb374908b12421a42684d09ac44909208ec108090420740280103a074008200624872caf59ba4843484d09a13588921240fc = true := by decide +kernel
theorem c284 : R 284 4 0x402805042024048050420a40282106a0040480901a034108010120840080904208400809012084028150a24a40ca350ca6c4268910a08440c819032063c700a014108090120140283500a0142480501202402805012004048050020240281103a014028050220301e9f53d2464589b50d2464f2881032204407620140680d0120840680101a024008210120140880500a034068c12aa064bc8650ca1344881c4020640c8190315f8050a202402805092014108350020240682100202402801012004028010120241080502a0140280c0720651a8650d2134488511520640c819031cd = true := by decide +kernel
end Lu11d4
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d4
theorem c288 : R 288 4 0x80506a0140280500a0140680506a0340c82501a0940281100a0141a80500a0340280d0320142080d00a0140280d04a0140684100a0640680506a0340280d02a0140c80d00a0d41082d00a064068207aa7d8090920240480901202404849012044068090121d40480105a0240880d012024048490020540484901a02424801062024088010420d4168d1232244dac1905acb44088110220461012084048510421240282106a0040480904208404821002024108210020240482100a0542888539a8d57686979a2442821939a734e69ccdbc1080d03a0840480500a12428809012034068050420d40080904200404821042004068310120142480d042011d685110b2c51a8650d21344885042a0640c81903204 = true := by decide +kernel
theorem c292 : R 292 4 0x809012024048090120440480902208404809012024048110921c4048090221242e801012024228090121140484900202424801040a840082057a0b49481946a194d884d1220b1148190325180901202404809012024048110120240880901202404809010ab40480901333400801012024048090020002081946a0640c8650d2134488012920640c78e02406879012014008210120242882053a014008205820240482109208402801040b14108210020440682101a0340a8511a2065588650d21409084d122141128190320f80506a0140285500a0140280d00a0a40681904a034128050220140282052a0140683500a0640280501a0114c80d0320144080d00a0340280d02a0140c80d00a0d41083100a064068207b251 = true := by decide +kernel
theorem c296 : R 296 4 0x1012024048090120240480900a0240487901202404875090ac4048090ea1254080100202424809012024248010020b4008210520b52881946a1943284de7a0b4a48190321a8090920240480901204404879012024028090121d404805012024228090920240484900202424801062004088010420a4168d109a8d43286909a4641694903220409012124048090120240480908a0243c82101202404809022124388510120242280901211404849092a0400809092004102a50020c4102c105a21658a350ca1a4268910588b40c8191dc04809012024048090120240280901202404809022124388090120442485d002024048450120240484900202424801002044008210520b44281946a1943484d1220b4a481903230 = true := by decide +kernel
theorem c300 : R 300 4 0x4048090120240481101202404805012024048090120440480854a00400809022024048085520040082d00a0840a8d1032ac432c6509a6410ec69032063c70120715080900a0740481d0420240480903a0240e81d002004108d11823040c8b10cb194269910428240c818afc0480900a0840481d012084048210420240480904201410809042084008010a46040cab108268432c6509a64428a090320631701202404809012024048090220840480901202404875090ad4048090ea125408010120242480904202424801040aa40082058a0b4689cd46abb434bcd1220b1189cd39a1a = true := by decide +kernel
theorem c304 : R 304 4 0x40080057a004048010220240080100208400809012074048090020440080903a004028d11823040c8b10ca1a40212d09a2440c818d0c00801012004088090020040080901201400801012004088090020440280100a004048090020440080903a00402839032ac4209a10ca1a40212909a2440c818fcc04809012024048090120240480901204400809002304aa8199820640c8650ca135de80040a0640c4fa0442e811022044248785021e4088710220a408845090ad40a8485620c14e04510a464489b5830885968811015f = true := by decide +kernel
theorem c308 : R 308 4 0x809012024088090120240480901204404809012024048090220240480900a00400051182a240c8b10ca1a42684d09a9c40c818cb410801040af40481d040a84048050220240e8090120740480903a004008c118208524819162194d884d09a135888190318080901202408809012024048090120440480901204404809012024088090120240281d002000268c1512064588650d21342684d4e20640c6de004008010020015c80100a00402815002004008010020440280505201400801000b240680100a00414821092014068150081246881956219434125292134488190320f = true := by decide +kernel
theorem c312 : R 312 4 0x20243c8090121e404809012024048050120243c875502024048090121e4242b10120243a84459a024028010120240081d0629467318569a2c60e9b569adc4ca81902404811012024048090120242280900a024088090120440480901212404805012044048090120243c801012024048010120440081d0281640a9490328d43286909a2440c81912c04809012044048090120240480901333404809010ab4048090120440480900a00404809012024048090420002a8c1512134268191621943484d09a0640c7ba0240080057a02404809002044048010120240e80901200400a5d4ba01494819162194d8c1582a134c28190315f = true := by decide +kernel
theorem c316 : R 316 4 0x100a0d4028050aa0140280501a0118280d04a0140880d032094028050420140683500a0341a8050320140280d008c240680501a0640288101a0140680501a0540281901a014168210620140c80d0320d40c80d06a9e80506a0140280500a01406805052034128050220340c82500a0141a80500a0340280d00a0340c8050820140280d00a0340280d0820140c80d00a0340280d02a0140c80d00a0c41082d00a0640681906a064068354f402845068bc4028045da0140280501a0117a80d04a0140880d0320940281900a014228205ca0140683500ae640280501a0117c80d00a0340c8051020340280d00a0340a805032034023010420c41081901a0641a81901a0d57f008ba40280508a0140280501a0141480d0c20140880d0321840281900a0141a80500a0340280d00a0340c8050820140284501a0940280d00ae640684100a0641481901a0140680501a0540281901a0117e85105a1440c80d0320a40c80d06af6 = true := by decide +kernel
theorem c320 : R 320 4 0x20140280506a1440480100a014028050120340280d06a024008010120840080900a0440605d9227a426e190183a4269e50323340c818d6406821042084108510a2084048210ea08410809042114fa9e92325e4da869232dc42820910263440a10a4c0680d0a20340e82501a0741280d03a0940680d01a0740631503a0340e80d03a1840681d01a0740681d01a074068504820340e80d0aa07406854e6c0680d01a0341280d01a0743080d03a0340681d04a0340680c62ad14a080d0420841080d11928 = true := by decide +kernel
theorem c324 : R 324 4 0x8010020040480500200402801002004008050020140080103a004008010081a490ab15eabd4908690084d4268912424830100a01402805012024028210120040280900a044028050120040481d002024028113eb5b4060b12322c4da869232794409611026534300a0140280500a0240280506a0140280900a044108010020140480502200404851002024028113ea7a48c8b1018344da869232dc4408cd1022039b00a014068090020140280d06a0140480500a024008090020040480c0c27d44cce11626d434919122204668811016a = true := by decide +kernel
theorem c328 : R 328 4 0x81d0420241080100a0540e80103a0740e8010020803caf59ba484589210d21342684d622484904ce0840482103a0140081d002004100752439657acdd2421a42684d09ac44909207e4008010020040087d0020141e8010020040080100a0141a8050020040081501a00402801042014028150020140a8010781b490ab12421a0988a909a24490920fcc0080102a0040080900a00400821002004028150020740081d002004008040e2bd57a921162484348042721344892124180 = true := by decide +kernel
theorem c332 : R 332 4 0x80500a0140281901a0640280d02a0240280500a064208010120140280101a0b40c8050320040683501201408ca125a1040c8010120040c8010120040c801039f9828640c9414835048c741283504a0d42a835480c64308350c20d41282904a0a4128291da0a4768291fa094128d8b5402805042024028050120143c80500a0140280900a01404801012074028010120140880c1027d4f49191626d4349193ca20466881101ac81d0a20840482101a0040e80506a0740e8210420040e8200fc63713189162fc434be519a465f0bf17e149 = true := by decide +kernel
theorem c336 : R 336 4 0x40285500a0142a80500a014068050520340c86100a064068290c22540281100a01410805018b440281901a0a40281100a0140680465a0340c8051020340a8050220340280d02a0140c80d02a014088210620140c82102a01416b2a0140283500a0140280500a0640681900a0340a80900a0142880500a0341481900a0640280d06a0240281100a8e4028190820040480500a0340284101a1040c80503200406815012014088010320040480103200400aa60140283500a0140e81901a0640280d02a0240280500a0141a80500a0341481900a0640280d06a0240281100a01196a05282064208010121040c8010120040c8010120040c80103a3b80500a1540280501a014068050820340a8050220140282900a0140681c652034128050820340a8250da0143e80500a0340280d0820140681500a0440680501a0140681500a0441085900a0840a8050627d = true := by decide +kernel
theorem c340 : R 340 4 0x80d01a0840680501a0d40c81d03a0249680d03a0940c80d01a0940680d00a031b48190820340280d06a0040c8010320142080d0820640281901a01402830f740283500a0142a80500a014068050520340c82500a0640682500a044028050420140683500a0640683500a0140280d008cd40681900a2040680501a0140681500a064068050420c40281901a014169ca0140283500a0140e81901a0640680900a0140280506a0140280d0520640281952a0354a80500a01198a0528206420a95082064008190120040c81cec40283500a0140280500a0340280d0320140c80d00a044028050420140683500a0640683500a0140280d00a1540681900a204068050220340280d02a0140c80daaa0141083100a0640680505a5c = true := by decide +kernel
theorem c344 : R 344 4 0x41080500a0840c8510a20741080500a0642080501a0f4029ed25a1040c80500a0040c80101a0b40c805032034028010420b40c820d0c1080500a0840c8510a20741080500a0642082100a0341e8059424b42081961a014028010320840080d05a0640281901a08402831002084168198b2083c7040ce41080d00a084148190a2144049ed25a084282e50320840629500a0849e80d00a081b4819102034068050420d400819002064108010420c40c8050320341080505a1ae750a20340285106a0646a8d50120840294101a01428829032104f692d01a014288350821442081901a034068050a20d400819002064288010a20b40c8050320342880506225 = true := by decide +kernel
theorem c348 : R 348 4 0x40280500a0740c80d01a0240280500a8e5028190820140280500a004068150320140c80d00b28420819002064008190398080500a0a40280503a0640680d012014028050189840c80503203402805008d05029410321042081900206400801032073010420142882900a01410835032144288090a201402a0503210402805082064028050020641080d0520640281901a0141082105a064106b2084028510520140282106a064288510121440280540a06420a9500a0142081904201402801032084068290320140c80d042014188210420b40cd5d041e3 = true := by decide +kernel
theorem c352 : R 352 4 0x100a0142a80500a0340280d0f20142080d00a0140282900a0140681c69203412805082034128050fa0140280d00a0342080501a0140680501a014068050421640280d00a0c44b00a01402c6100a0318c80d0120140280500a0140080d05a014068056931840081c83c0280500a0242080500a0140e80d0820340080500a0040685900a034029ed8c21040081c8ec0280500a0141acd94320140c80d01a0240280500a0642080500a0140280101a0b40c80503203404805022d242081900206400819039ac = true := by decide +kernel
theorem c356 : R 356 4 0x80500a1540280501a074a080d04a0140680500a0142a80500a0340e34901a0940280d04a0143e80500b5d40280d00a0340280d00a0340280d00a081228050420141883e01402e7500a014062e900a0140683500a0151c80500a0342080500a011a680d0820340080500a0340284101b9040280d00a004006860140280500a0d4028050189940280d00a01402355282d14a080d0820140e80d082034008410020727d00a0140280500a0140e8204aa0140680d00a1f46aa2d01210410821040d641081d45a085168210820741080d038f942081d0020740e81d0c1c2 = true := by decide +kernel
end Lu11d4
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d4
theorem c360 : R 360 4 0x80500a0140282900a014062690320140c80d00a0140e81901a0640680100a011b6a05282064208410320040c8010320730100a0d40280500a0140280d038d240681904a0140c80d04a0143e80500a1540280501a0140681900a1040680500a0140680501a1040281901a0140680501a0540281901a0141082d00a064068050627280500a0d40280500a15402b790320340680900a0140283500a0142880500a0355081900a0640680500a0140236900a01406805032034ca84100a1040680525a10406841032034008190020640099e0140283500a0140e84101a0340480500a0140282100a014068290820142080d00a01402835282504cabb9ec21042099500210400841039b7 = true := by decide +kernel
theorem c364 : R 364 4 0x103a071a4805282074a081d040c74068090a20140e80506a0140e821542014108050a2081bca2d2820740081d03a074126020140283500a0140e81901a0340480500a0140283500a014068290320140c80d00a0140237540a5040c841082064008190020640e6860140e83500a0741a81d03a0840e82103a0741088d03a064108210120743c80500a0140280500a07410aa10320140c80d01a0143e85145a06420841032074008190020640e81903a074129460741a81d0a20741081d0409752025903a0841281c7d2081a635d04207410a2d03a0840e82103a1440e85103a1440e82103a0841088d042084108210420b41088d042081ee88c7da3b = true := by decide +kernel
theorem c368 : R 368 4 0x80500a014028210820340680900a014148052820142080500a8e40280500a1040280501a0142080d0826540281901a01400841002104106de0142a80500a0140280501a0855080d0821840686100a124028046d20140285100a035508050820340280500a0340292d01a10412f9500a6540682500a0340280d02a0142080d00a144168050820340282d444028046a20140280500a0140632101a024028050a20140280d0520140280d06a01402a390420140282100a0340280d00a0040065a0141a80500a0141a80500a0340282901a06412805032034128050220140283500a0140680501a0640284101a0140280501a014068410f21040281901a0140680501a0540281901a0141082d00a0640680506293 = true := by decide +kernel
theorem c372 : R 372 4 0x80500a0840280d06a1e1788050320341a80500a1540280500a0340236501a06412805032034128050220140280d008dc40681900a2040680501a0140681500a064068050420c40281901a0142c99e014028050aa014028046aa0142881901a0340480500a0140281900a0140282900a0140626d0320140c80d00a01402bc101a064068811020144080d00a0040c8010321443500a0119c805018bb40280d0aa0140285500a0340235501a18402af901a0142a80500a0346a35d01a18402af901a1840285901a0140680501a0146a24900a0340285907c028050aa0140280d00a0342080501a0140280501a0140687900abe40680500a014068206b2034128055f2034128050620340280d00a0340285105a0140680505a04 = true := by decide +kernel
theorem c376 : R 376 4 0x40283500a0140283500a014068047020340c82501a0940281100a0141a80500a0340280d0320142080d00a0140280d00a034208790820140c80d00a0340280d02a0140c80d00a08416805032034028313ec0237100a011b680500a0141081c6f203440315018c5402879008da40280500a0849e805018be402881018a64028046820140627100a2040680501a0840681500a204068050420c41088101a081f09ca011b080500a1540280500a0341486064a034128050220140282100a0317a80501a0a40280500a0342837901a0140680501a0140680501a0141083100a0840282d0240283500a0142a80500a014068050520340c82501a0940281100a0141080501a0d40281901a0d40280500a0340237501a0640288101a0140680501a0540281901a0141083100a0640680505a5c = true := by decide +kernel
theorem c380 : R 380 4 0x80500a0140282900a0140626901a0140281d0320340680100a011caa05282064208410320040c801032072a900a0d40280500a0140280d038e440681904a034128050fa0140285500a0140680501a0640284101a0140280501a0140684100a0640680501a0140681500a064068050420b40281901a014189720141a80500a1540280500a0340282901a0641280d04a0140880500a0840280d06a6f40683500a0140280d008e340681900a2040680501a0140681500a064068050420c40281901a014169460140282100a0341a8785e20341a80500a1540280500a0340238501a0641280d04a0140880500a0340238901a0640299501a0140680501a0540281901a0141083100a064068050b23b = true := by decide +kernel
theorem c384 : R 384 4 0x20242480901215404809012024048450120643a80d04a02404809012024048490120640684901202404809012124048190222040488101a024048090121140481901a02400831eca004028352e40480906a02404ab901206404821012024048090ea0240480908a03404809012125029410321042081901206400b3d009808090121540480901202404811012104068090120243a80901202404ab90ea0241280908203412805012024048090121040480101202404809012034048010b2a14008050622580500a0d40280503a0640680d00a014028050520140280d05203402805008e6502941032104208190020640081903975 = true := by decide +kernel
theorem c388 : R 388 4 0x2024048090120240480505a02404809022024048090120240080110a3044c8191621960c84d1220011c8191995f80d00a004108090a20841a805002081d68210420140082102a0840082100a1240680d01a054008511a2064508650d2140a084d1221411a819249cd80500a0040280901a0140080475a0140280100a0540080500a11402805002034688191421943480c27a134488410820649262e02424809012024048090120240481901204406809012024048090120645480d0922a4a4809012024048090920240c8111020242080d0120240480908a1247a8090320340480126a4140080506a67 = true := by decide +kernel
theorem c392 : R 392 4 0x8090121d404809012024048090020240480901202404809002024048090120240080901a01406805062064508411321943284d1220b106819319cd8090f202404879012024048090121140e8090120240480903a1e4242b50120243a8090420240e809002074188d1d322667c8919eb0641823db22583b101202404809012024048090120115680901204404809012024048090121e40e80010a3044c84d122064588650d2004b48192c19681d00a0740e821012074028110120740481d03a0040082110a3054c8191621963284d3220850481924949 = true := by decide +kernel
theorem c396 : R 396 4 0x40480908a0240480901202404811012024048090120440480501202404811012024028010020e40c8a108226432869000704268910325836f01200408801002004008010120040080d0120040081500200400815012014008050220040280d00a0040080514a064508650d2010a284108213448819249ee801012024048010020140080100202400801062024048010420140482100a0040080514b2c4508663220640c8410821364a819249a180100200400809002004108010020040280d00a004008051a2064508650d20145480439a1344881924949 = true := by decide +kernel
theorem c400 : R 400 4 0x101202404809012024228090120240480901204404809012024048050020052ea4d0024a40c8b10ca6c42684d09af840c8ccc5c04809012114048090120240480901202404809012014008010023240c8a10829343286909a13426b6d032582bf012024048450120240480505202404809012044048090120240481101202402801002214608990322c432869000724268910323334301202404845012024048090120240480902202402809012024248090120140080107238450841132c143480038a674488412c196 = true := by decide +kernel
theorem c404 : R 404 4 0x202404809012044048090120240480502202404809012044048090120440480900a004000891822640c8b10ca1a4001ad09a2440c8ccd640080101a004008045720040480900a024048010220040480500201408801002004608c10325e432865008554021b909a9c40c924d0c00801002004088010020140239d00a004008010fa0040087d01a0040280101a014022b9002014068050fa00406815002064bc8650c8520a883436a1353881924a048010020240480500200404801022024008110020040280100a004048090020440080900a0040281100200400819c0a104d08650ca010a680436213538819249f9 = true := by decide +kernel
theorem c408 : R 408 4 0x40080100200400801012014048010020240081100a004028010020040288503228432869083004028a909a2440c924bac008010020043e80103a0040080507a0040480901a02404801022024008110020040480d00201408801002304608192f219432805422010ba84d4e2064927ba004008010020040081100a0141e805002004008010020540680100a0040087d0020140080502a0040e80500a0f40080d02a0040c9790ca1941eb8c2b22a426a71032494350020040480900a0040080100202400811012004088050020140080901200408809002044008010120340080502200400819142104d08650ca014cc8042e21353881924a1a = true := by decide +kernel
theorem c412 : R 412 4 0x40080102a004048010220240080100202404821002004108010020141480101202400811012074008050220040080510a06450e65cca1943480430a1344881924a048010020240081101200400801012024028010020240081101200408805002014008090120040880903a0040281100200402839032284209a10ca1a40217d09a2440c9250d400801012004088090020040080901208400801012004088090020440280100a00404809002044048210020140880100201464819142104d08650d2010bc84d1220649286a00400801002004008010120840480104200404801022014008050020040080510a064588656b2d55aa805152134488192498b = true := by decide +kernel
theorem c416 : R 416 4 0x801002054008090020440480100200410801002014148010120240e8090120040880903a00402811002004028851823040c8b10ca1a40219509a2440c924f74008010420040080457a0040480102202400809012074048090020440481d002014088010029746080525206458865362010c884d1220649270a004008010020043e8010220140280502a0040080100200408805008ec4028010020040a80d002014008210420115e80101a0540083d49206702865360570c684d122064928960040081500200404801022004008010020840280100a0a4008010020442880501200400831012084008050220040080510a384708192f2194348043121344881924a0f = true := by decide +kernel
theorem c420 : R 420 4 0x2004008010120040880900200400801012004108010020040081501200408805002014008010020241080100a0440080100b134e68a1b1c65576aed008685e689139aaa43500a0d40280500a031ce80501a0143e80d06a0140282900a1440280d0520141080476a0340280d00a0841a80501a0a40280d02a0d40208d1a24651a9b50d05a4549197c2204928c20140e3b100a0740480508a0240681d002141d68050420140e82106a0140e80d052014288090121440480903a1e40e8090220740e80502207400801042214fa9f52322c4da8690406748cbe1102f94e5002004008010021f4008050020140a801002004008010220140282900a0040080102a0340080500208402805052004068150020f468819142194341611521344881924a1a = true := by decide +kernel
theorem c424 : R 424 4 0x103a0740480508a0240681d002074028290120740e809042024048210120240e80902207400801042214fa8992322c4da8690404748cbe1102f939b0020040480108a02400801000eb40480100201424809012074008090120240080100a344fa8999c22c4da8690084648c891102f9343002004008150020043e80100a004028150020040a80100200418805008ed40280101a0540080502a00410821008b240080d02a0041e989552287d6aec2da5d7d48915527344b0020040a8010020240081101200400801042004008045920040080900207400801012074008050220040080510b978cc9cd162bb57680434af34489cd399ee = true := by decide +kernel
theorem c428 : R 428 4 0x103a1440482108a0240681d03a0840081d0120740e821012024108090120240e801042214fa9e92322c4da8690404548c9e51035c3430020240084503a0141885103a0740481d0020742684d032f542094d0ca1a41011109a1340cad099c108010420540481d042074048050220240e8090120740480903a014088010020052eefd0424a40c8b10ca6c42684d09ac440c924d0c048090120240480902202404809012024048090120440480900a00400a5d49a0005a819162194d884d09a1353881919980 = true := by decide +kernel
end Lu11d4
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d4
theorem c432 : R 432 4 0x40487901202404809012024048050120243c809012024228090f2024028790120243a8090120243c8050020243c80900a1f40480103a0c4429f53d2160709b536a464f288119a3080103a011d880903a0740e80900a1140480d03a0840480904202404801003396b6821252d3458c1d362d35a6b4d7c2658ce62e0040080900211404801002001d680903a004028490120240e8010120240080900a214fa8999c22c4da8692324648c985102f932d0120240480901204404809012024048090120440480900a004048c149a0005c8191621943484d09a135388192c16a = true := by decide +kernel
theorem c436 : R 436 4 0x809012024088090120240480901208666809012024088090120240480500202404809000264608990003740c8b10ca1a426891032583590120240480902202404809012024048090120440480901202402801012004000951c2284000d90822658286933a2442089cc5c008090f20340480101a0142880d01a0340e0c109a1340c8a10825343286909a1340cad08ec048090220240480901202404809022024048090220240480901201400809012024008001220006a8191421044c8650d213448819139ac = true := by decide +kernel
theorem c440 : R 440 4 0x2004048010220240080d0020040080900200400809012024048090020040080510a7d4f4804192464589b50d2465b8881ae18b8010120040080100202400809022024048090020040082d002004288010027d4f480418a464588053b26d4d89193ca206b862e024048090220240480904202404809012024048050120240480903a0004e8c1132134268191c21943484d09a066225d60240480901202404811012024048090120240480902202404805002024048090120240e8c11320005e84d09a0645886536213426819199b7 = true := by decide +kernel
theorem c444 : R 444 4 0x10120243a80901202404809012004048090120240480901200404809012024048010120340280d00a0c40c8a10822643286509a244161bd0326339b0121e4048090f2024048090120242281d0120243c809012024048790120743c8090121d4048210120243c80903a0240081d0623474d1a99f22c67a8699f4696c896107c048790120243c8090120240480900a02404809012024088050f20d540809012024048090f2014048090f202402809002004188d1d32268d08b19ea1a67c891b225841f0121e4048090f202404809012024028090121e4048090120243c80900a1e4048090ea111dc80900a0040480900a1e40480103a0c4c4ce53d2d3458c1d36ad35b89958821a = true := by decide +kernel
theorem c448 : R 448 4 0x10120440887101204404811012024088090220240480901204402815012024088090220243a809022014088290e2024088090228e4048090120240880101202408809022024228090220040a8090220240480101200400ad2024088110ba0240880902202404809012024048090f20140a809012044048110120440885d0120440282901204404809022041e280901202738e6d002024048090120240080901202400809002074e50220444481102211408815022044088710220442287877a0543687d0220442281102a0442281102a0442c830afc0481101202408809022024048090120240481100a05404809022024088090120440480901202400809012044048110020b40481101202404e6984a004048090120040480103a30 = true := by decide +kernel
theorem c452 : R 452 4 0x20040e8310020741080901a074129210420040e81d0424f40082100207410275002144103e100b9c73680503a01408a910398b801002164008010020040281d00a114008010020b4008010020b40087d00a074303dc7da01414801002004008150020140e80500200400821002014008050620d42e801042a474a8012340e8010020840481d2420840081d04208400821002a4410a9100201734c2503a01408a910392881078204408889022044088490221c41489502204408849020b516c8110220442281078a054088450220540883105975 = true := by decide +kernel
theorem c456 : R 456 3 0x4008010020040080100a0043e80506a004008010b2004008050020142280100200418801002014063e500a054008010020140080500201400805002074007ba0042c801002164008010020042c8010220140082d00a4842a801002001e68147a20041081d008c0400801002004008050a0f84028010020041080100a0040282d0521c400821742b740094600400831002004008010020240092100a00400801000f240085103a004022fd0020051c8210020040080100a0840280100201408a915b9b7 = true := by decide +kernel
end Lu11d4
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d5
def R := chunk book fu11d5 fu11d6 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d6 i = some t → ¬Possible full target t) : SafeN fu11d5 i n := chunkSafe later ok
end Lu11d5
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d5
theorem c0 : R 0 4 0x40680d01a035ce80d01a035ceb9d9a2085ce80101a0541080d01bdc1b704208410821042144288210420849e8010420540682102a084100c06dc0680d7320341080501a0340082101a0340680d0520340684462c0680d0420140680d01a0840080d01a0540680c138a4 = true := by decide +kernel
theorem c4 : R 4 4 0x80d01a0340688501a0340682501a034429890a22140080d02a1440680d108f1809012024048090120240480132a9d404815012024048050020240480901201404809012014008050114980d01a03406a7501a0353a80d4eb56410a750020340a82100a03406bd8734008150020040080102a004068150020140a8010020040080106203402801102e740080100a00402815002014108050022040280d051ac = true := by decide +kernel
theorem c8 : R 8 4 0x40680d01a0340680d10a0344298901a624108850020340a82100a0340688478c0680d04a0340600101a0340688501a03442a5101a944108850020340a82100a034068848ec0680c0020342882500a2140e85101a214c480d4a3094068850020340a80d0a20341e8850020340a85100a03406884bac0688510a9444282103a2140681d04a3440680d01a0340c8050020340c8210020840c81901a0640680d06954 = true := by decide +kernel
theorem c12 : R 12 4 0x80d01a0940680d05a03442ac501a0340688501a214c480d10a004068150420840680d10a2140688500a032a901a0341680d0a2094028d103a1446898901a21400c2501a0344280158a1440683d0a20344280d10a0329300a0341e82184a08410821042014228850420844229208406c250420841080508a0e41082107083 = true := by decide +kernel
theorem c16 : R 16 4 0x80100205468801002054008011a2004008151a26240080d1a2004688d100a00400820894028d11a2944028851a20140280d07a3440080d0322040280500a06400805032f740281903201402814a4c0081500221400885002624008850020c406001002214008150020340080502a004408010020c4028010620140a8011020141080506200440805102030507ba0040080102a004008150020157c8d13122140080000a214008018a201468af910a00400801002004028010095f = true := by decide +kernel
theorem c20 : R 20 4 0x80d01a0340688501a0740681d04a2140680d00a344c48511a2004068150a20140680d1a11d801002214008010022140080d00221402815002004008010020c40280100a0040080100a0040a8050020141080502a0040280d051a18010031446880100001400801002344428d1312034688011a234400d7d00200402801002144008010a149801002054428010020044280100205442a51002034688011a234400801008f1 = true := by decide +kernel
theorem c24 : R 24 4 0x80500a0140280d01a0940680501a0140280507a0740280d00a0340285101a0341e80501a0f40280d10a0140683d00a0341e8d0cb40280501a0140280500a0340280d00a034028050420140280500a1141c80500a0e20f01a0340680d10a0340680d10a034429890422140080d02a0840280d01a211e325a0340e82501a2140680d01a21406885312014428010420140680d108e6 = true := by decide +kernel
theorem c28 : R 28 4 0x40282101a0941082104214428821042014228850420841093d042341b700a0341e82184a084108210420141080508a21410821108ba82101b09410805042014228390420841c20e0140285100a0140683d00a0140683d00a0840282100a0140280508a2140280510907 = true := by decide +kernel
theorem c32 : R 32 4 0x101a3446898903a3446880501a0d40681d04a2140680d01a2040680d1020340680d1046b62e80d01a0d44088101a0341a6024b40080d02a004028110023440080102a215288014a22140080d1a2004428d100201225692dd40080c00a004008d110a34400801cf20040080500200418821002004103f20340680d01a2140680d01a21406885312087be8850020340a82100a0344280d10907 = true := by decide +kernel
theorem c36 : R 36 4 0x40080100200400801002034008850035f400805002084008010a0d0b75002146288010020044288510a6244280101a344008851a20040080100a005bc41e004a080100a0441c80114a21452839072004068390020e41cb7500a005bc3c6004008390720e4008a510a2941c8390020341c8010720e40094100add4028016f107 = true := by decide +kernel
theorem c40 : R 40 4 0x40680d01a0359c80d01a4a40692972a035ca821252004068150420140680d250fc80901a0340682100a0341080101a0340a80d01a0a1490120340682100a034068210020340681501a030642920340280d01a0840080d01a0540680c18883 = true := by decide +kernel
theorem c44 : R 44 4 0x200494801002007c28010024a49492972a035248012524a4011b5002004028010420040085094400a490020059c80149200400815493354069290024a4951b1002011b70024a400801002ce4009290020040a9299aa034948012524a402801002081e301a0340680d2539f406bfd01a0349480d252e54109290020340a82100a0352480d25112 = true := by decide +kernel
theorem c48 : R 48 4 0x20340680d01a3240680d01a0940680df6202464851192004068150a20340680d1910780500a074668051022040280500a0140288100a334008190020640081900a331f900a0140280500a204028050525840280101a0544085119a014408050022040088100a3323b00a2740680100a1474081d03a0040e81d1388e = true := by decide +kernel
theorem c52 : R 52 4 0x1003a14ec9d9032024ec92d0022a4a481915200400ced0334d4208010324d40c819009128013e232464841012324009410827c496805082014409950021049a841082011f93e232464819012324009410327c42092d152064548190020649a819032011e301a0340680d192034068090f33b4069d99db3b406fb1012324288c90020340a82101a0346480d1913e = true := by decide +kernel
theorem c56 : R 56 4 0x101a030088a901a0340280c0620345480d042034028211520345494942a014ba97501a0841080d01a0301e80cafc0680d01a3a428cf100a0340680d01a0040e80d03a3a400ca5002fc40280101a054068050012880d1d20341081d03a0340e8e901a0740685104a0340e82501a0741280d03a0340e8217e2074108310420340e82503a0740a81ccb4048110120240480901202404805012024048110124e40480a37202402a390120240880901211404805012044048090020044080d019ac = true := by decide +kernel
theorem c60 : R 60 4 0x100a014029210320040281500a0140082103210402b1d00ac741080501a0140281963a4849a81903201402814afc028040420140292100a0140280504203402805552c7490b29008d080d0180545480d00a0040681501a0845480d1525250a80d1522a4ba81d00a0040680503a0140680d0194980d1520340280101a054068a901a7c40280103a2a454a1500a2a4008a91525d4068050420140680d01949 = true := by decide +kernel
theorem c64 : R 64 4 0x8050020140a8012420140280405200402b1d0020040e80500a48594804734028050080740280d00a0349080501a0101680500a0540685006a0340280d00a0841080c03201402aa963a084908050420840680c071ac8050080940280100a0540092100a084028050180640280d00a0040081d0020740280d02a014e680539a4840257e0140280100a0540092100a014028010020840080502a0040281501a0140680501a0140082100a0340a80539a014e69210098b = true := by decide +kernel
theorem c68 : R 68 4 0x20740e96919a2040481d0f20140ec21152204408a9042334008190022046696995a207008091993380500a3344080900a1e604c2101b0844088100a2040e8cd1022040088119b2b4408091991d81d0a3e840e8cd0422044081d00a0740e81d10208466801032004408cd002204048cc8940289d01a274008050a3a374489d03a0059e809138a4 = true := by decide +kernel
end Lu11d5
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d5
theorem c72 : R 72 4 0x100a0102494900a06404805022524028212920645481d0321040280101a0540c80926a0640480899c0294900a064048050222a402d85032104a480501a2a4a48050322a40c8a900a004068150320249a819012022bf00a0102294900a0640080415252402821032104a4805008154028050180640c8212920149a81900a0140a552034a4821032024108490a20802094900a08026819082084a4805040144108010420b40c8090424d410935032024a48a900a06454809011b7 = true := by decide +kernel
theorem c76 : R 76 4 0x809152034069f11520140605d0822a4ba80d2ea074048191528540c8a9b2a021f9012014228a901a024028111525d4108a900a2a4a4a15a822a40e80d0120640480883c048a901a02402811152014f88a92ea034548a942a2a45480d0120640480878c0480508a2a4069210020140a8a900a084911bd1525d402975242034908190422a4028a9292854029210324840280502980 = true := by decide +kernel
theorem c80 : R 80 4 0x80900a0340c84100a0240480501a014068090320040c80900a00406815032014008050220149a8190320140257e0240280d0321040280900a114028050180740c81d01a014060450120140080502a0149a8190320140287caa4048a900a0640080502a2a4029f10321045497500a5d40080d02a064068a91528540c8a90124d40c819012022bf0122a4108210a2084248a900a0802e8410422a4ba8212ea08404821032024548a942a06454d950113e = true := by decide +kernel
theorem c84 : R 84 4 0x80900a1140280503200402815012014108190820140480508a01406025032084108050181240480526a0640c80500a053011520140e8190822a4ba8052ea01406021032024028451520140c80100a0540e8a900a2a454a1500a4d40c81900a0140a6020140481d00a014060450120640080d032f240280101a0540c8050020140880526a0640c8050093380901202404809010164048090020142080901211404809012024060110120240480908a0240281562a0242280903a07406809089a1 = true := by decide +kernel
theorem c88 : R 88 4 0x8050120142297500aaa40080502a014ba805042aa68080500a014060290425d40280c0aa5d402cfd552aa402805029758210120302c8a903a0844080504033428851152144288191525d4109750420801a881042084248a90422a4a4a1500a016568810422044080d0420d3b100a0140280508a0158a80504201400c892ea014ba8050180c40082162a0158ad99f6a0141080d00a01402814afc0480508a2a4028190020140a8a900a0840c8411525d40297500a030148190422a4028a9292854029350320640280502980 = true := by decide +kernel
theorem c92 : R 92 4 0x8091520140c80900a044548053e2064208a92ea034548a942a06454819152004068150320249a8190320240457e0240280503202402811012014108190820140480d00a034048190020640480101a0540c80926a0640c8090115f8a92ea01404845152074548051522a50a8191520340c8410020340a81900a064008050220149a8190320140257e2a4029f1032104549750122a4068a91528540c8a90322a40080d02a064028190020140880526a0640c8050095f = true := by decide +kernel
theorem c96 : R 96 4 0x2024048090120240480908a02400805022c54048090120203080901200402841012024048090180540480908a0241082101a024226860240284515201402819002014188a92ea084548051525250a819152144068190820142080101a0540c80926a0640c8090118b80900a1145480503202402811152014108190822a4ba8211520145494942a0645480101a0540c80926a0640c8090117580500ac5402805912018e0801003224ba80d62ac57da80562a0258a80101a054048090020740080901149 = true := by decide +kernel
theorem c100 : R 100 4 0x8090381845481d2d20744080903a1e4028500ba2a45497503a084248a903a2a4a4a151022a4288510022040081d02a2040496995a064b4881012023b100a0142280500a01644975042c5402b15b3471402b1503a0040080101a05404809002074008090113e80900a11454805032024028111525d4108a900a2a4a4a150322a40e819082004068150320249a8190320240457e0140482100a01406049012064008050320240281103a0642080101a0540c809b120640c80901133 = true := by decide +kernel
theorem c104 : R 104 4 0x4008a90020040c8090024b4008a9292064549690025a40c8410020140a81926a0640c8088ec0480508a2a4028050020140a949012084008050022a4ba8052ea0340280c07a0040494900a524a4805002034105aa024028452ea014029cd012014088052ea084ba805018154ba9cd2ea0140e9cdb1a0140280501a05404e9139a73404808c040497500a014e680900a044ba80500c724e6d8d00a5d40697501a5d4e697539a5d40280500a0340a809d22734e680901180 = true := by decide +kernel
theorem c108 : R 108 4 0x8010020b4008010020040280100a004008010020040280100a0040080100a0040280101a0140281550a03406834b5404809012024048080ca0253a80d7b202404809012024048450020240480901204404a7501a9d404804a4c04809012024088090101a40480901a0240480907a024048090120047480901202404065012035ec8790121140481d00a0340683cd0c04809012024048090120240481101202408809012024048010120240480908a0040480901202408809b02036c080900980 = true := by decide +kernel
theorem c112 : R 112 4 0x100a4840c8010020840c84163a7340280c0520140cab52424d40c819008e68010320240081125a004549490322a400801002064028410020140a81926a0640c80889400841012004248013e27c7dc8413e24b40684100a0640c80100a054209350821040444a06404801022004f89f1f72064f884125a2a40c8a9032004028150324d40c81901107 = true := by decide +kernel
theorem c116 : R 116 4 0x1002004008010021f400821002014008010020541886d0020040a8312ba014008050020141081500a0f4008050401b4009cd06201400848dbc0e8210020341083101a084748050020040280125a0340e805002e641080c0e27341080500208267002054008010020040080d002014008010020040a80100a0040080100a055e080500203402805002034005520740e8050020740e80103a0140080900a01404805008af = true := by decide +kernel
theorem c120 : R 120 4 0x809022024048090120240480900a0240480901204408075012014048090120440480900a0f40480901200440bc100a0230100a00402815002484028040e20040280100207402801242ca4023420140080502a004908050081c40092d00ae640080103a00402805002484023c60340ecf100a0340680d0020340280124201400805000af = true := by decide +kernel
theorem c124 : R 124 4 0x40680d0420140480d01a08400b9101aa140680d00a0315f012024048090120250c80901200400819012024048090620240480108a004408090120240480501202404805002034046020240680d042014048050020340680d00a0311d0120440480901202404809012014048090120240880925a02408fbdf7a024028810124b4048090120240283d01202404801002205e0805001c2 = true := by decide +kernel
theorem c128 : R 128 4 0x8010020b4008010020040280100a004008010020040280100a0040080100a0040280101a0140281550a03406834b5406821042084108510a2144048790420041082d0447441082100a081b70020040080100201654e8d00201402ca90020054280857c0680e39a0341080501203400b910420354280d01a0140680d018d0 = true := by decide +kernel
theorem c132 : R 132 4 0x4008018d2064048018d20040007d032024408410031a5ae8016ba0840080502a0649a80526b1a50481904154821002024288210620140080101340410821002084108a900a00496b5d9fbf0402809002114ba8089f4108210020640e969152cb4288010020645496900a0041080d0423a4408050024b410e9d2d20640281901a004228190420640665a41410801002017008212d201400801012104828050020840682104a01400c614124d482805012004228210115f = true := by decide +kernel
theorem c136 : R 136 4 0x10020c400801002004008210020140c8010f2004008010025a4a4b2d0a200402819152004b480100a0041880502a0d4ae8011020141007d00ba74b482103200422812004008010020040090504200402801022004008010025a41896900a00402845002f24009050020140083100a0541a86d00201410a0900b62482821002113dd0020343e94904206400949002144100790320244084129200410831412084028200da06400a092931a40c94901a8249aa0903201406814dbc008310020040080106200596821002014408010f2004168010a20040282d0881d400b2d0020c41808100a0041880502a0d436801102015968200f20844080109204 = true := by decide +kernel
theorem c140 : R 140 4 0x40087d0020043e8010020040e80100a004228010020040081d0fa0c04080100c764ba80105a0041080100bf18ea81d002017e296903a0036f002004049ed25a004549498ba2a4009690025a400bc100a814828057824162e3f2034108190020042882106a06404881082085048050401c40ca0925a084549490322a4069354120640280d0295f801002004008010020840080500204400801002004168301020140080508a00680801062004108010620141894900a085ae8059fbf0410801089cd = true := by decide +kernel
end Lu11d5
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d5
theorem c144 : R 144 4 0x8010121040080101a10496b0d082004028010209980100200400801a0a006828010a341400ba17da014008105d40094128200400821002a45f680500204107042084108210a208410bed042d85b080d04205406821050ba = true := by decide +kernel
theorem c148 : R 148 4 0x40e81d0a20741081d0436740e8518aa0740e81c1220040e81d03a1e1b7042de04482103a0840e82103a0840e85103a1440e82103a14428821042084108210420841008d7da08410aa104208550602144208210420804282103a0840e821b3a0741084103a1040ebed0020740281d02107801002004068190324b400801032004048191020040c80103206402801020f1 = true := by decide +kernel
theorem c152 : R 152 4 0x80500a0142282101a0640681900a0140c80500a0140c88100a204008190020040c8190091d80503a037e481901a06402804132814a08190821040c80103207400819032011f900a02422ea1d420342080503a037e480d08210400801008ba80503a0340c80d03201402095282064208410320040081903a0040c819008f1 = true := by decide +kernel
theorem c156 : R 156 4 0x4028050420344080d00a014028051020140283500a01440801102084008811020120f00a036bc81d042a8428a2d03a0740e8250020740e2920040081d24201400801002a40c500a014020990420344080d1020140280500a2040280412a014008810420044088100912 = true := by decide +kernel
theorem c160 : R 160 4 0x20140282900a0140609d01a0240280503a0140081c524028050420640680d012014020a100a0841a81910203410801032014008197d2014008190420140a4fa014028050320340c80501a0540480500a0640281910200404801032004048050220040c801039338050420240080500a0240e8050020240287903a00404805022030009191226d60c82165a2044088110149 = true := by decide +kernel
theorem c164 : R 164 4 0x103a024028450120340e821012024108090120743c81d03a0040082110a464489b5832080208200f22040c5520140281d1020340680900a0141a80500a1240288100a01440801102014008810390780500a0140c80d01a0140284900a0841a81910203410801032014008197d2014008190420140a4ce0140281d1020340680900a0141a8050082840288100a014408011020140088103907 = true := by decide +kernel
theorem c168 : R 168 4 0x10120240480901202408809012024048090120240080000a1344881946a194348012920640c4a202404809012074008d139a28576c6579a64400b5d39aaa175012024048090120240e80100221658ab10cb194269910001f40c8186dc048090120240480903a005248195621963284d32200504819030d0 = true := by decide +kernel
theorem c172 : R 172 4 0x8010120040481d0120040080900201524819562194d880409213448819030f180900a02400801002024008010325e4328650081140206509a9c40c81873404879012024048090121140e8090121240482101207404879002074188859f22467ac19060206c8fa4a4c0487901202404809012014048090921105280900a004048090f20040e831d4a464489b583a0c4a488110154 = true := by decide +kernel
theorem c176 : R 176 4 0x80908a0240480901202402809012024048450f0294048090120140080101a1f4689f53d20b0049196e22044057e004008090020040081d002024008054a2aa450fad5da0102afa9122aa5543c6004048010120740480100200400809002014689cd142bb4348040a2f34489cd551078010120040880900202404805002024048010f20040481d00201442cb15621943480409a1344881903149 = true := by decide +kernel
theorem c180 : R 180 4 0x80500a0140280d08a0240c80d0324b40280900a06402801012064408010120040c8010020040c81900a064028050217580902204438809012044048090120240481100a05404809012044048490120240480901204400809012024008090220040e62e0240284500a0140280d08a0240280d02a02404821012e64028010120040480101200404805022004008010395f80900a1140280500a034228090320340c80904201404b9900a0040481910200404801032015548010020040c81900a06402805021a1 = true := by decide +kernel
theorem c184 : R 184 4 0x101202402fcd00a0140280da082d40680101b4140080100a0118b1dd00a0240280901a10402fd101a00406841012027e684100a00400805008f28090120240480901200402821092014108351020340482108a024969ed012e640c805032064108189f40481101202408809012024048090220140a80901202404be90120140880901202404809022004048090120040480103980 = true := by decide +kernel
theorem c188 : R 188 4 0x4008090020240092100a0040480101200400805022a415f0120141480503a0340488101a2040280506a02402821092015cc80500a2040088103a0044088100a204025520240284500a034048050182b40480900c7840e80100201402316024048090120240480101204400805032024048090120a400809002014ca8090120040480d01200404811042084068350118b = true := by decide +kernel
theorem c192 : R 192 4 0x103a0840481d2420840e8057d2074028115220713300a0140e80d0122040680500a0140288100a01440801102074008811020144080483c0280501a0240280d0520140281d002004028044cc0480102200400809002484028090020005c80903a00402811740d0 = true := by decide +kernel
theorem c196 : R 196 4 0x85100a0740283500a07410aa100a08402851040307b6ea103a0740e81d04a071f900a0140280500a0340280d00bda49681d0088e80d01a0340680d01a03406821042084068344740e8510420240e9210420040281503afa40e81d03a01408ba1038d0 = true := by decide +kernel
theorem c200 : R 200 4 0x20140281d1020344080501a0540480500a014408050120140288100a02400881002024008810020727d00a07410aa10020840a80d0a3154008090020240e8010120040e80103a074123f20140282100a0305680501a0a40280500a034280c101a0140680501a0140680501a014108050420141680d01a0a2d500a0142880500a0341480500a0341a80500b3a41080500a0840280d00a0340280100912 = true := by decide +kernel
theorem c204 : R 204 4 0x85100a0340280d00a03402821042a84068210420340a80501a084028307340480500a01410b7900a0040018a0140281d1020344080d012014028051020140280510200440801102071cd00a0140282903a2040688101a0240280500a2040280500a207248011020240088103912 = true := by decide +kernel
theorem c208 : R 208 4 0xb79043f440eb790404180503a0855080d01a1451681d0020740e81d0489980503a07410aa101a034291ee3d2008f281dfabf514900a014028290420640680d012014028050320140280c12a064068011020040081904112 = true := by decide +kernel
theorem c212 : R 212 4 0x5bc82016a144028510a21404480d0a21473c851042144108010421441093c78c0285103a1040281d0402140680dafa0240e80103a0740e8e862c0280500a014028050520140684500a14406af901a0040085062c0280500a0140682901a024029418c203406801000a4 = true := by decide +kernel
end Lu11d5
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d5
theorem c216 : R 216 4 0x20140280500a2040280500a0a40280c132204028511020344080d002004408011021422500a0140e88101a0340492d00a0341a88100a0341a80500a20400881002204003f2014028050182f4068096920140281d0020711d25a0140684500a0341480500a014060ad01a0240e801000ba = true := by decide +kernel
theorem c220 : R 220 4 0x80500a0a40280501a0140680501a0140280501a0140680501a0140680501a01406805042a840280d00a0c2a903a1440e8201820340481d03a0740e8210420740081d03a074743420140281d1020340680900a0140288100a0140288100220400881038db80500a014048291020140281d32a0344080d0120140288100220400995038f1 = true := by decide +kernel
theorem c224 : R 224 4 0x80500a0744080d01a0240280500a6f40280500a204008810022040e36e014028050120a40280503a6540680d0120140299500265400995038db80500a014060c901a024028056720140e8010389980500a0306280d0120159c8010386d = true := by decide +kernel
theorem c228 : R 228 4 0x100a0140280500a0140280501a0040084d2f2194d880c0b20703484dfb2065f23f20140281d1020340680500a0140c80500a0169a8011020044081c6840280500a014ca80500a014148050182640285110203406801002204008810a0fc80503a0855080d01a1474081d0020740e81d04899 = true := by decide +kernel
theorem c232 : R 232 4 0x2004008010120140080103a0040281100201442cb1142194348040ba134488197c90780102a004008150020040a81901a00402815002004008010020c40280419a014008010020540680100a004108050082a40080db42003590020640c8010020040c81900200400821002004020a90020240081d0120240081101207400805022006d0552004008010020040c81900200400809002014008010020040a8090020440280100a004048090020440481d002014088023e18b = true := by decide +kernel
theorem c236 : R 236 4 0x2024088090120240480903aa84068090121d4048090131540480101202404809012004048090121e400809002074125d6024228090120240480900a024048090121140480508a0240480900a0040080d0fa344fa9e90580348c9e5102332d500a0140280100a0140283d00a0140280503a0040080d4a3f751b1f99ea084bafde3ebaa7544a2014028090020140280500a0740e80100203494b4d46b074348200c2d37ec9957c907 = true := by decide +kernel
theorem c240 : R 240 4 0x10020040a8010020040480124201400801042004008041720040e80103a00402811741128010020040080900248402801002014008010020040280100a0040081d00201408a908940481101202408809012024048090f20140a809012044048090120240880900a044048090220240280901202400809002073170120240480900a0442287101202408809012024048090220140a8090120240480902200404809012004048010016a = true := by decide +kernel
theorem c244 : R 244 4 0x10020840681d0402342881d01a0141080d03a0740e81d0f2a440e81c6dc0e8510420240e9210420040281503afa40e81d03a01408ba1038d081d0420240e92104207402be903a01408a910389980102a004008010021f4008050020540292107a004008010020140283500a0040080102a034008050020840280416200406ba1001a1 = true := by decide +kernel
theorem c248 : R 248 4 0x20340682101a0740681d0620340e091d2a0340e82127a0740681d01a0740682101a0841680d0420340e81d03a0740e8250398b80d01a0743c801b3a07428a2d01a030f100203400d9d03a8b40681d0a28b8fe80d0188e81d0a20840480d03a3a5f88210020740283503a0741082103a01408ba1038f1 = true := by decide +kernel
theorem c252 : R 252 3 0x801002004008010fa0040280100a484008010020040080500a0d4028790020040081501a0040283d0020341080503252406921089a18090220240481101202404809012044028150120240480901201409201012024048090120440080901202400809002003010120240480900a0442287101202408809012024048090220140a8090120240480902200404809012004048010016a = true := by decide +kernel
end Lu11d5
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d6
def R := chunk book fu11d6 fu11d7 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), fu11d7 i = some t → ¬Possible full target t) : SafeN fu11d6 i n := chunkSafe later ok
end Lu11d6
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d6
theorem c0 : R 0 4 0x809022024048090120240280901204404809022024028090120240080101a021f9012044048090120240480501202408810002024028090120240080101a031e3002214428d110a004008010020140080100a00402292034068d101a084068854a20375282110a004068150420140680d108db = true := by decide +kernel
theorem c4 : R 4 4 0x80101a4b40280d02aaa58eda50020140ada50089980100a0549080500207400aa900a484028050889980d002c575681d0020340ed9501a030f103a0040680562a01756ead01a0790280d0188e = true := by decide +kernel
theorem c8 : R 8 4 0x80500a4840081d00a007f09210086d8052420140081d00aaa58e9210086d8050024840280103b1840280d02a737f09210089980103a016d280500aaa58eda50086d = true := by decide +kernel
theorem c12 : R 12 4 0x100a4840281d002fa402949003f949080041c0292100c8340e80101201400fe52420040023a0740680d7e2075f882103a07754b1d7e20140e81c5240280500a0140281d00a00904da100878 = true := by decide +kernel
theorem c16 : R 16 4 0x2014028190120140894900a064408050020340a881013a7440809010db8090136640e84100a00406815013624048084740684100a0140080d02a02400d990124d4048084cc0eb2d03a2040481d0f2084108010320740e80103a0544080965a20596809010fc = true := by decide +kernel
theorem c20 : R 20 4 0x2014028051520144080d012206ca8083c4048090120240e8090120158a80a42a0340423a0140480900a0440281da02014029490133f4049745240480900a0440ed0100a024028012920267e80a420a4 = true := by decide +kernel
theorem c24 : R 24 4 0x40080502a4840081d002aa40092100a0142223a02404b9d012004048094ea0240521d01a0311d0120240480901200404bd901a024021e2024b4809012c540480903a0290c96901083 = true := by decide +kernel
theorem c28 : R 28 4 0x10020040496940b1a4b481d00c884b4c5c41c0e80100a0559681d01a08400b2d04281504b2d0020743e81d03b17596c5d008fc8090120240480901201404809012044048090220141e809012024008817820140041e0149080103a0155492100857 = true := by decide +kernel
theorem c32 : R 32 4 0x82101a0140681d038418216f208410821042085f68210406d821082075f681d038418010fa0040080103a0040280108a0041880104200402fea4520740087d00bfa91281d0011d = true := by decide +kernel
theorem c36 : R 36 4 0x80500a0740281d0084180500a0140280a45a20400809102010f100a0740681901a014028050022040e8190308e80d01a0740e82100041 = true := by decide +kernel
theorem c40 : R 40 4 0x100a07402801008368010020040c8010020740480102200404da04740480901202402809012024228050020040687dd4a0c00087e4622044039a0140e88101a0340480500a2040e80103201400881038af = true := by decide +kernel
theorem c44 : R 44 4 0x40280503a004020da004008012420140e801002e80c5012025bc81c15c008090020440092100a0240e80900204400809740a4 = true := by decide +kernel
theorem c48 : R 48 4 0x80500a0d4028050320040280500a0140281e46a001490020140281d03a0108300a074020820740e81d03a0841081d03a0740e8e903883 = true := by decide +kernel
end Lu11d6
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d7
def R := chunk book fu11d7 (fun _ => none) 0
theorem cs {i n v : Nat} (ok : R i n v = true) (later : ∀ (i : Nat) (t : State), (fun _ => none) i = some t → ¬Possible full target t) : SafeN fu11d7 i n := chunkSafe later ok
end Lu11d7
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d7
theorem c0 : R 0 1 0x10120240480900a024048090020040880d0188e = true := by decide +kernel
end Lu11d7
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d7
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d7 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0 noNext)
end Lu11d7
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d6
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d6 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (cs c0 Lu11d7.safe) (appendSafe (cs c4 Lu11d7.safe) (cs c8 Lu11d7.safe))) (appendSafe (cs c12 Lu11d7.safe) (appendSafe (cs c16 Lu11d7.safe) (cs c20 Lu11d7.safe)))) (appendSafe (appendSafe (cs c24 Lu11d7.safe) (appendSafe (cs c28 Lu11d7.safe) (cs c32 Lu11d7.safe))) (appendSafe (appendSafe (cs c36 Lu11d7.safe) (cs c40 Lu11d7.safe)) (appendSafe (cs c44 Lu11d7.safe) (cs c48 Lu11d7.safe)))))
end Lu11d6
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d5 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu11d6.safe) (cs c4 Lu11d6.safe)) (appendSafe (cs c8 Lu11d6.safe) (cs c12 Lu11d6.safe))) (appendSafe (appendSafe (cs c16 Lu11d6.safe) (cs c20 Lu11d6.safe)) (appendSafe (cs c24 Lu11d6.safe) (cs c28 Lu11d6.safe)))) (appendSafe (appendSafe (appendSafe (cs c32 Lu11d6.safe) (cs c36 Lu11d6.safe)) (appendSafe (cs c40 Lu11d6.safe) (cs c44 Lu11d6.safe))) (appendSafe (appendSafe (cs c48 Lu11d6.safe) (cs c52 Lu11d6.safe)) (appendSafe (cs c56 Lu11d6.safe) (cs c60 Lu11d6.safe))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c64 Lu11d6.safe) (cs c68 Lu11d6.safe)) (appendSafe (cs c72 Lu11d6.safe) (cs c76 Lu11d6.safe))) (appendSafe (appendSafe (cs c80 Lu11d6.safe) (cs c84 Lu11d6.safe)) (appendSafe (cs c88 Lu11d6.safe) (cs c92 Lu11d6.safe)))) (appendSafe (appendSafe (appendSafe (cs c96 Lu11d6.safe) (cs c100 Lu11d6.safe)) (appendSafe (cs c104 Lu11d6.safe) (cs c108 Lu11d6.safe))) (appendSafe (appendSafe (cs c112 Lu11d6.safe) (cs c116 Lu11d6.safe)) (appendSafe (cs c120 Lu11d6.safe) (cs c124 Lu11d6.safe)))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c128 Lu11d6.safe) (cs c132 Lu11d6.safe)) (appendSafe (cs c136 Lu11d6.safe) (cs c140 Lu11d6.safe))) (appendSafe (appendSafe (cs c144 Lu11d6.safe) (cs c148 Lu11d6.safe)) (appendSafe (cs c152 Lu11d6.safe) (cs c156 Lu11d6.safe)))) (appendSafe (appendSafe (appendSafe (cs c160 Lu11d6.safe) (cs c164 Lu11d6.safe)) (appendSafe (cs c168 Lu11d6.safe) (cs c172 Lu11d6.safe))) (appendSafe (appendSafe (cs c176 Lu11d6.safe) (cs c180 Lu11d6.safe)) (appendSafe (cs c184 Lu11d6.safe) (cs c188 Lu11d6.safe))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c192 Lu11d6.safe) (cs c196 Lu11d6.safe)) (appendSafe (cs c200 Lu11d6.safe) (cs c204 Lu11d6.safe))) (appendSafe (appendSafe (cs c208 Lu11d6.safe) (cs c212 Lu11d6.safe)) (appendSafe (cs c216 Lu11d6.safe) (cs c220 Lu11d6.safe)))) (appendSafe (appendSafe (appendSafe (cs c224 Lu11d6.safe) (cs c228 Lu11d6.safe)) (appendSafe (cs c232 Lu11d6.safe) (cs c236 Lu11d6.safe))) (appendSafe (appendSafe (cs c240 Lu11d6.safe) (cs c244 Lu11d6.safe)) (appendSafe (cs c248 Lu11d6.safe) (cs c252 Lu11d6.safe)))))))
end Lu11d5
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d4 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu11d5.safe) (appendSafe (cs c4 Lu11d5.safe) (cs c8 Lu11d5.safe))) (appendSafe (appendSafe (cs c12 Lu11d5.safe) (cs c16 Lu11d5.safe)) (appendSafe (cs c20 Lu11d5.safe) (cs c24 Lu11d5.safe)))) (appendSafe (appendSafe (cs c28 Lu11d5.safe) (appendSafe (cs c32 Lu11d5.safe) (cs c36 Lu11d5.safe))) (appendSafe (appendSafe (cs c40 Lu11d5.safe) (cs c44 Lu11d5.safe)) (appendSafe (cs c48 Lu11d5.safe) (cs c52 Lu11d5.safe))))) (appendSafe (appendSafe (appendSafe (cs c56 Lu11d5.safe) (appendSafe (cs c60 Lu11d5.safe) (cs c64 Lu11d5.safe))) (appendSafe (appendSafe (cs c68 Lu11d5.safe) (cs c72 Lu11d5.safe)) (appendSafe (cs c76 Lu11d5.safe) (cs c80 Lu11d5.safe)))) (appendSafe (appendSafe (cs c84 Lu11d5.safe) (appendSafe (cs c88 Lu11d5.safe) (cs c92 Lu11d5.safe))) (appendSafe (appendSafe (cs c96 Lu11d5.safe) (cs c100 Lu11d5.safe)) (appendSafe (cs c104 Lu11d5.safe) (cs c108 Lu11d5.safe)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c112 Lu11d5.safe) (appendSafe (cs c116 Lu11d5.safe) (cs c120 Lu11d5.safe))) (appendSafe (appendSafe (cs c124 Lu11d5.safe) (cs c128 Lu11d5.safe)) (appendSafe (cs c132 Lu11d5.safe) (cs c136 Lu11d5.safe)))) (appendSafe (appendSafe (cs c140 Lu11d5.safe) (appendSafe (cs c144 Lu11d5.safe) (cs c148 Lu11d5.safe))) (appendSafe (appendSafe (cs c152 Lu11d5.safe) (cs c156 Lu11d5.safe)) (appendSafe (cs c160 Lu11d5.safe) (cs c164 Lu11d5.safe))))) (appendSafe (appendSafe (appendSafe (cs c168 Lu11d5.safe) (appendSafe (cs c172 Lu11d5.safe) (cs c176 Lu11d5.safe))) (appendSafe (appendSafe (cs c180 Lu11d5.safe) (cs c184 Lu11d5.safe)) (appendSafe (cs c188 Lu11d5.safe) (cs c192 Lu11d5.safe)))) (appendSafe (appendSafe (appendSafe (cs c196 Lu11d5.safe) (cs c200 Lu11d5.safe)) (appendSafe (cs c204 Lu11d5.safe) (cs c208 Lu11d5.safe))) (appendSafe (appendSafe (cs c212 Lu11d5.safe) (cs c216 Lu11d5.safe)) (appendSafe (cs c220 Lu11d5.safe) (cs c224 Lu11d5.safe))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c228 Lu11d5.safe) (appendSafe (cs c232 Lu11d5.safe) (cs c236 Lu11d5.safe))) (appendSafe (appendSafe (cs c240 Lu11d5.safe) (cs c244 Lu11d5.safe)) (appendSafe (cs c248 Lu11d5.safe) (cs c252 Lu11d5.safe)))) (appendSafe (appendSafe (cs c256 Lu11d5.safe) (appendSafe (cs c260 Lu11d5.safe) (cs c264 Lu11d5.safe))) (appendSafe (appendSafe (cs c268 Lu11d5.safe) (cs c272 Lu11d5.safe)) (appendSafe (cs c276 Lu11d5.safe) (cs c280 Lu11d5.safe))))) (appendSafe (appendSafe (appendSafe (cs c284 Lu11d5.safe) (appendSafe (cs c288 Lu11d5.safe) (cs c292 Lu11d5.safe))) (appendSafe (appendSafe (cs c296 Lu11d5.safe) (cs c300 Lu11d5.safe)) (appendSafe (cs c304 Lu11d5.safe) (cs c308 Lu11d5.safe)))) (appendSafe (appendSafe (appendSafe (cs c312 Lu11d5.safe) (cs c316 Lu11d5.safe)) (appendSafe (cs c320 Lu11d5.safe) (cs c324 Lu11d5.safe))) (appendSafe (appendSafe (cs c328 Lu11d5.safe) (cs c332 Lu11d5.safe)) (appendSafe (cs c336 Lu11d5.safe) (cs c340 Lu11d5.safe)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c344 Lu11d5.safe) (appendSafe (cs c348 Lu11d5.safe) (cs c352 Lu11d5.safe))) (appendSafe (appendSafe (cs c356 Lu11d5.safe) (cs c360 Lu11d5.safe)) (appendSafe (cs c364 Lu11d5.safe) (cs c368 Lu11d5.safe)))) (appendSafe (appendSafe (cs c372 Lu11d5.safe) (appendSafe (cs c376 Lu11d5.safe) (cs c380 Lu11d5.safe))) (appendSafe (appendSafe (cs c384 Lu11d5.safe) (cs c388 Lu11d5.safe)) (appendSafe (cs c392 Lu11d5.safe) (cs c396 Lu11d5.safe))))) (appendSafe (appendSafe (appendSafe (cs c400 Lu11d5.safe) (appendSafe (cs c404 Lu11d5.safe) (cs c408 Lu11d5.safe))) (appendSafe (appendSafe (cs c412 Lu11d5.safe) (cs c416 Lu11d5.safe)) (appendSafe (cs c420 Lu11d5.safe) (cs c424 Lu11d5.safe)))) (appendSafe (appendSafe (appendSafe (cs c428 Lu11d5.safe) (cs c432 Lu11d5.safe)) (appendSafe (cs c436 Lu11d5.safe) (cs c440 Lu11d5.safe))) (appendSafe (appendSafe (cs c444 Lu11d5.safe) (cs c448 Lu11d5.safe)) (appendSafe (cs c452 Lu11d5.safe) (cs c456 Lu11d5.safe))))))))
end Lu11d4
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d3
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d3 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu11d4.safe) (appendSafe (cs c4 Lu11d4.safe) (cs c8 Lu11d4.safe))) (appendSafe (cs c12 Lu11d4.safe) (appendSafe (cs c16 Lu11d4.safe) (cs c20 Lu11d4.safe)))) (appendSafe (appendSafe (cs c24 Lu11d4.safe) (appendSafe (cs c28 Lu11d4.safe) (cs c32 Lu11d4.safe))) (appendSafe (appendSafe (cs c36 Lu11d4.safe) (cs c40 Lu11d4.safe)) (appendSafe (cs c44 Lu11d4.safe) (cs c48 Lu11d4.safe))))) (appendSafe (appendSafe (appendSafe (cs c52 Lu11d4.safe) (appendSafe (cs c56 Lu11d4.safe) (cs c60 Lu11d4.safe))) (appendSafe (appendSafe (cs c64 Lu11d4.safe) (cs c68 Lu11d4.safe)) (appendSafe (cs c72 Lu11d4.safe) (cs c76 Lu11d4.safe)))) (appendSafe (appendSafe (cs c80 Lu11d4.safe) (appendSafe (cs c84 Lu11d4.safe) (cs c88 Lu11d4.safe))) (appendSafe (appendSafe (cs c92 Lu11d4.safe) (cs c96 Lu11d4.safe)) (appendSafe (cs c100 Lu11d4.safe) (cs c104 Lu11d4.safe)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c108 Lu11d4.safe) (appendSafe (cs c112 Lu11d4.safe) (cs c116 Lu11d4.safe))) (appendSafe (cs c120 Lu11d4.safe) (appendSafe (cs c124 Lu11d4.safe) (cs c128 Lu11d4.safe)))) (appendSafe (appendSafe (cs c132 Lu11d4.safe) (appendSafe (cs c136 Lu11d4.safe) (cs c140 Lu11d4.safe))) (appendSafe (appendSafe (cs c144 Lu11d4.safe) (cs c148 Lu11d4.safe)) (appendSafe (cs c152 Lu11d4.safe) (cs c156 Lu11d4.safe))))) (appendSafe (appendSafe (appendSafe (cs c160 Lu11d4.safe) (appendSafe (cs c164 Lu11d4.safe) (cs c168 Lu11d4.safe))) (appendSafe (appendSafe (cs c172 Lu11d4.safe) (cs c176 Lu11d4.safe)) (appendSafe (cs c180 Lu11d4.safe) (cs c184 Lu11d4.safe)))) (appendSafe (appendSafe (cs c188 Lu11d4.safe) (appendSafe (cs c192 Lu11d4.safe) (cs c196 Lu11d4.safe))) (appendSafe (appendSafe (cs c200 Lu11d4.safe) (cs c204 Lu11d4.safe)) (appendSafe (cs c208 Lu11d4.safe) (cs c212 Lu11d4.safe))))))) (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c216 Lu11d4.safe) (appendSafe (cs c220 Lu11d4.safe) (cs c224 Lu11d4.safe))) (appendSafe (cs c228 Lu11d4.safe) (appendSafe (cs c232 Lu11d4.safe) (cs c236 Lu11d4.safe)))) (appendSafe (appendSafe (cs c240 Lu11d4.safe) (appendSafe (cs c244 Lu11d4.safe) (cs c248 Lu11d4.safe))) (appendSafe (appendSafe (cs c252 Lu11d4.safe) (cs c256 Lu11d4.safe)) (appendSafe (cs c260 Lu11d4.safe) (cs c264 Lu11d4.safe))))) (appendSafe (appendSafe (appendSafe (cs c268 Lu11d4.safe) (appendSafe (cs c272 Lu11d4.safe) (cs c276 Lu11d4.safe))) (appendSafe (appendSafe (cs c280 Lu11d4.safe) (cs c284 Lu11d4.safe)) (appendSafe (cs c288 Lu11d4.safe) (cs c292 Lu11d4.safe)))) (appendSafe (appendSafe (cs c296 Lu11d4.safe) (appendSafe (cs c300 Lu11d4.safe) (cs c304 Lu11d4.safe))) (appendSafe (appendSafe (cs c308 Lu11d4.safe) (cs c312 Lu11d4.safe)) (appendSafe (cs c316 Lu11d4.safe) (cs c320 Lu11d4.safe)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c324 Lu11d4.safe) (appendSafe (cs c328 Lu11d4.safe) (cs c332 Lu11d4.safe))) (appendSafe (appendSafe (cs c336 Lu11d4.safe) (cs c340 Lu11d4.safe)) (appendSafe (cs c344 Lu11d4.safe) (cs c348 Lu11d4.safe)))) (appendSafe (appendSafe (cs c352 Lu11d4.safe) (appendSafe (cs c356 Lu11d4.safe) (cs c360 Lu11d4.safe))) (appendSafe (appendSafe (cs c364 Lu11d4.safe) (cs c368 Lu11d4.safe)) (appendSafe (cs c372 Lu11d4.safe) (cs c376 Lu11d4.safe))))) (appendSafe (appendSafe (appendSafe (cs c380 Lu11d4.safe) (appendSafe (cs c384 Lu11d4.safe) (cs c388 Lu11d4.safe))) (appendSafe (appendSafe (cs c392 Lu11d4.safe) (cs c396 Lu11d4.safe)) (appendSafe (cs c400 Lu11d4.safe) (cs c404 Lu11d4.safe)))) (appendSafe (appendSafe (cs c408 Lu11d4.safe) (appendSafe (cs c412 Lu11d4.safe) (cs c416 Lu11d4.safe))) (appendSafe (appendSafe (cs c420 Lu11d4.safe) (cs c424 Lu11d4.safe)) (appendSafe (cs c428 Lu11d4.safe) (cs c432 Lu11d4.safe))))))))
end Lu11d3
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d2
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d2 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (appendSafe (appendSafe (appendSafe (cs c0 Lu11d3.safe) (appendSafe (cs c4 Lu11d3.safe) (cs c8 Lu11d3.safe))) (appendSafe (cs c12 Lu11d3.safe) (appendSafe (cs c16 Lu11d3.safe) (cs c20 Lu11d3.safe)))) (appendSafe (appendSafe (cs c24 Lu11d3.safe) (appendSafe (cs c28 Lu11d3.safe) (cs c32 Lu11d3.safe))) (appendSafe (cs c36 Lu11d3.safe) (appendSafe (cs c40 Lu11d3.safe) (cs c44 Lu11d3.safe))))) (appendSafe (appendSafe (appendSafe (cs c48 Lu11d3.safe) (appendSafe (cs c52 Lu11d3.safe) (cs c56 Lu11d3.safe))) (appendSafe (cs c60 Lu11d3.safe) (appendSafe (cs c64 Lu11d3.safe) (cs c68 Lu11d3.safe)))) (appendSafe (appendSafe (cs c72 Lu11d3.safe) (appendSafe (cs c76 Lu11d3.safe) (cs c80 Lu11d3.safe))) (appendSafe (appendSafe (cs c84 Lu11d3.safe) (cs c88 Lu11d3.safe)) (appendSafe (cs c92 Lu11d3.safe) (cs c96 Lu11d3.safe)))))) (appendSafe (appendSafe (appendSafe (appendSafe (cs c100 Lu11d3.safe) (appendSafe (cs c104 Lu11d3.safe) (cs c108 Lu11d3.safe))) (appendSafe (cs c112 Lu11d3.safe) (appendSafe (cs c116 Lu11d3.safe) (cs c120 Lu11d3.safe)))) (appendSafe (appendSafe (cs c124 Lu11d3.safe) (appendSafe (cs c128 Lu11d3.safe) (cs c132 Lu11d3.safe))) (appendSafe (appendSafe (cs c136 Lu11d3.safe) (cs c140 Lu11d3.safe)) (appendSafe (cs c144 Lu11d3.safe) (cs c148 Lu11d3.safe))))) (appendSafe (appendSafe (appendSafe (cs c152 Lu11d3.safe) (appendSafe (cs c156 Lu11d3.safe) (cs c160 Lu11d3.safe))) (appendSafe (cs c164 Lu11d3.safe) (appendSafe (cs c168 Lu11d3.safe) (cs c172 Lu11d3.safe)))) (appendSafe (appendSafe (cs c176 Lu11d3.safe) (appendSafe (cs c180 Lu11d3.safe) (cs c184 Lu11d3.safe))) (appendSafe (appendSafe (cs c188 Lu11d3.safe) (cs c192 Lu11d3.safe)) (appendSafe (cs c196 Lu11d3.safe) (cs c200 Lu11d3.safe)))))))
end Lu11d2
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d1 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (appendSafe (appendSafe (cs c0 Lu11d2.safe) (appendSafe (cs c4 Lu11d2.safe) (cs c8 Lu11d2.safe))) (appendSafe (appendSafe (cs c12 Lu11d2.safe) (cs c16 Lu11d2.safe)) (appendSafe (cs c20 Lu11d2.safe) (cs c24 Lu11d2.safe))))
end Lu11d1
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
namespace Lu11d0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem safe : ∀ i t, fu11d0 i = some t → ¬Possible full target t := by
  apply pageAfter
  exact (cs c0 Lu11d1.safe)
end Lu11d0
end CompactFront

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
open SixInputPrefix SixInputCompact
namespace CompactFront
theorem final10 : ¬Possible full target (MorningSuffix.rootState 10 3) := Lu10d0.safe 0 _ (by decide +kernel)
theorem final11 : ¬Possible full target (MorningSuffix.rootState 11 2) := Lu11d0.safe 0 _ (by decide +kernel)
end CompactFront
theorem lower : ∀ s, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370149300818009407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) s → 14 ≤ s := MorningSuffix.exactLower CompactFront.final10 CompactFront.final11

end PEqualNP.Outside.V_meta_127873__k14
namespace PEqualNP.Outside.V_meta_127873__k14
namespace Upper

def fn (x : Fin 6 → Bool) : Bool :=
  (12370149300818009407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def wit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [5]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [13, 11]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [16, 15]⟩, ⟨.not, [17]⟩, ⟨.or, [14, 18]⟩], 19⟩

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem upper14 : PEqualNP.MetaComplexity.HasCircuitSize 6 fn 14 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide⟩

end Upper
end PEqualNP.Outside.V_meta_127873__k14
theorem PEqualNP.Outside.V_meta_127873__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370149300818009407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12370149300818009407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127873__k14.Upper.upper14, PEqualNP.Outside.V_meta_127873__k14.lower⟩

