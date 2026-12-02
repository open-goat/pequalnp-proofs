import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126315__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (3708713928067321600 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (1609629488 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (15604 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (61 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 5 → Bool) : Bool := (1442840368 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 4 → Bool) : Bool := (4084 : ℕ).testBit (tableIndex x)
def f_6 (x : Fin 3 → Bool) : Bool := (61 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [10, 14]⟩], 15⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 6 f_0 10 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v <;> simp [hasConst, ih hr]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (a : List Gate × List WVal) :
    (gs.foldl (stepGate n) a).2.length = a.2.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (a : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < a.2.length) (hm : a.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) a).2.getD u (.inl false) = .inl b := by
  induction gs generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (c : Bool)
    (hm : m.getD u (.inl false) = .inl c)
    (hc : (g.op = .and → c = false) ∧ (g.op = .or → c = true)) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · have hcf : c = false := hc.1 hop
    subst hcf
    simp only [usedInputs, hop] at hu
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst false (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · have hct : c = true := hc.2 hop
    subst hct
    simp only [usedInputs, hop] at hu
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst true (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]⟩

theorem list_split_first_used (u : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, u ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, u ∉ usedInputs g0) ∧ u ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hgu : u ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hgu⟩
    · have hrest : ∃ g0 ∈ rest, u ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, hu0⟩
        rcases List.mem_cons.1 hg0 with rfl | hr
        · exact absurd hu0 hgu
        · exact ⟨g0, hr, hu0⟩
      obtain ⟨pre, g1, post, hsplit, hpre, hg1⟩ := ih hrest
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hr
      · exact hgu
      · exact hpre g0 hr

theorem wires_eq_of_unused2 (u1 u2 : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, u1 ∉ usedInputs g ∧ u2 ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ u1 → k ≠ u2 → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ u1 → k ≠ u2 → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, u1 ∉ usedInputs g0 ∧ u2 ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hk1 hk2
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk1 hk2
      · rfl
      · rfl

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 := foldl_stepGate_inv n (List.ofFn x1) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x1)) [] (initMap n i.val false) (initMap_simInv n i false x1)
      have hsim1 := foldl_stepGate_inv n (List.ofFn x2) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x2)) [] (initMap n i.val false) (initMap_simInv n i false x2)
      have hmi : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false) i.val false (by simp [initMap]; omega) hmi
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1)]; unfold Circuit.eval Circuit.wires
        rw [hsim0.2.2.2 C.output, heq_out, hfin]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2)]; unfold Circuit.eval Circuit.wires
        rw [hsim1.2.2.2 C.output, heq_out, hfin]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  obtain ⟨pre, g1, post, hsplit, hpre_un, hg1_u⟩ := list_split_first_used i.val C.gates hused
  let c : Bool := match g1.op with | .or => true | _ => false
  have hc_cond : (g1.op = .and → c = false) ∧ (g1.op = .or → c = true) := by
    cases hop : g1.op <;> simp [c, hop]
  have hnc_c : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c with
    | false => exact hnc0
    | true => exact hnc1
  have hsub_c : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c with
    | false => exact hsub0
    | true => exact hsub1
  set acc0 := pre.foldl (stepGate n) ([], initMap n i.val c) with hacc0_def
  set acc1 := stepGate n acc0 g1 with hacc1_def
  set res := post.foldl (stepGate n) acc1 with hres_def
  have hres_eq : C.gates.foldl (stepGate n) ([], initMap n i.val c) = res := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_eq] using h
  have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
  have hacc0_len : acc0.2.length = n + 1 + pre.length := by
    rw [hacc0_def, foldl_stepGate_map_len]; simp [initMap]
  have hacc0_i : acc0.2.getD i.val (.inl false) = .inl c :=
    foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
  have hg1_v : ValidGateOp g1 := hgs g1 (by rw [hsplit]; simp)
  have hpost_v : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  obtain ⟨b1, hacc1_g, hacc1_m⟩ := stepGate_const_out n acc0.1 acc0.2 g1 hg1_v i.val hg1_u c hacc0_i hc_cond
  have hacc1_len : acc1.2.length = n + 1 + pre.length + 1 := by
    rw [hacc1_def, hacc1_m, List.length_append, List.length_singleton, hacc0_len]
  have hacc1_i : acc1.2.getD i.val (.inl false) = .inl c := by
    rw [hacc1_def, hacc1_m, getD_of_lt_append _ _ _ i.val (by omega), hacc0_i]
  set w1 : ℕ := n + 1 + pre.length
  have hacc1_w1 : acc1.2.getD w1 (.inl false) = .inl b1 := by
    rw [hacc1_def, hacc1_m, list_getD_append_right]
    simp [hacc0_len, w1]
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc_c with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hout_ne_i : C.output ≠ i.val := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 i.val c (by omega) hacc1_i
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hout_ne_w1 : C.output ≠ w1 := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 w1 b1 (by omega) hacc1_w1
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hpost_used : ∃ g2 ∈ post, i.val ∈ usedInputs g2 ∨ w1 ∈ usedInputs g2 := by
      by_contra hno
      push Not at hno
      rcases hdep with ⟨x0, hne⟩
      let w0_init := List.ofFn (insertBit i false x0)
      let w1_init := List.ofFn (insertBit i true x0)
      have hpre_eq := wires_eq_of_unused i.val pre hpre_un w0_init w1_init
        (by simp [w0_init, w1_init]) (by simp [w0_init]; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp [w0_init]; omega), List.getD_eq_getElem _ _ (by simp [w1_init]; omega)]
            simp only [w0_init, w1_init, List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp [w0_init]; omega), List.getD_eq_default _ _ (by simp [w1_init]; omega)])
      let wf0 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w0_init
      let wf1 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1_init
      have hlen_wf0 : wf0.length = w1 := by
        have := wires_length pre w0_init; simpa [Circuit.wires, wf0, w0_init, w1] using this
      have hlen_wf1 : wf1.length = w1 := by
        have := wires_length pre w1_init; simpa [Circuit.wires, wf1, w1_init, w1] using this
      let wg0 := wf0 ++ [g1.op.eval (g1.inputs.map fun u => wf0.getD u false)]
      let wg1 := wf1 ++ [g1.op.eval (g1.inputs.map fun u => wf1.getD u false)]
      have hwg_eq : ∀ k, k ≠ i.val → k ≠ w1 → wg0.getD k false = wg1.getD k false := by
        intro k hki hkw1
        simp only [wg0, wg1, list_getD_append_right, hlen_wf0, hlen_wf1, hkw1, ite_false]
        split_ifs
        · exact hpre_eq k hki
        · rfl
      have hpost_eq := wires_eq_of_unused2 i.val w1 post hno wg0 wg1 (by simp [wg0, wg1, hlen_wf0, hlen_wf1]) hwg_eq
      have hsame_ev : C.eval w0_init = C.eval w1_init := by
        unfold Circuit.eval Circuit.wires
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
        exact hpost_eq C.output hout_ne_i hout_ne_w1
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hacc0_g_le : acc0.1.length ≤ pre.length := by
      have := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [hacc0_def] using this
    have hacc1_g_le : acc1.1.length ≤ pre.length := by
      rw [hacc1_def, hacc1_g]; exact hacc0_g_le
    have hres_drop : res.1.length + 1 ≤ acc1.1.length + post.length := by
      rcases hpost_used with ⟨g2, hg2, hiu | hw1u⟩
      · exact foldl_stepGate_drops n post hpost_v i.val c acc1.1 acc1.2 (by omega) hacc1_i ⟨g2, hg2, hiu⟩
      · exact foldl_stepGate_drops n post hpost_v w1 b1 acc1.1 acc1.2 (by omega) hacc1_w1 ⟨g2, hg2, hw1u⟩
    have hlen_C : C.gates.length = pre.length + 1 + post.length := by
      rw [hsplit]; simp; omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub_c res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega


noncomputable section

abbrev Cont2 := Trie → Nat → Bool → Nat → Nat → Bool

def findBit (R : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun lo => lo)
    (fun i ih lo =>
      ih (Bool.rec lo (Nat.add lo (Nat.shiftLeft 1 i))
        (Nat.ble (Nat.shiftLeft 1 (Nat.add lo (Nat.shiftLeft 1 i))) R)))
    12 0

def stepRead2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Bool.rec
    (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x (nat_lit 0)))
    (k db (Nat.succ x) false C F)
    (Nat.beq id (nat_lit 0))

def stepR2 (k : Cont2) (db : Trie) (id C F R : Nat) : Bool :=
  Bool.rec
    (Bool.rec false (k db id true C (setBit F (neg (findBit R))))
      (Nat.beq R (Nat.shiftLeft (nat_lit 1) (findBit R))))
    (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C (nat_lit 0)))
    (Nat.beq R (nat_lit 0))

def stepHint2 (k : Cont2) (db : Trie) (id C F x : Nat) : Bool :=
  Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F))) (db.get x)

def tokenStep2 (k : Cont2) (x : Nat) : Cont2 := fun db id mode C F =>
  Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode

def stop2 : Cont2 := fun _ _ _ _ _ => false

def runWord2 (W M fuel w : Nat) (k : Cont2) : Cont2 :=
  Nat.rec (motive := fun _ => Nat → Cont2) (fun _ => k)
    (fun _ ih w =>
      Bool.rec (tokenStep2 (ih (Nat.shiftRight w W)) (Nat.land w M)) k (Nat.beq w (nat_lit 1)))
    fuel w

def runW2 (e : Cont2) (W : Nat) (words : List Nat) : Cont2 :=
  List.rec (motive := fun _ => Cont2) e
    (fun w _ k => runWord2 W (Nat.sub (Nat.shiftLeft (nat_lit 1) W) (nat_lit 1)) fuelW w k) words

def checkW2 (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat) : Bool :=
  runW2 stop2 W words (loadF F fk .nil) 0 false 0 0

end

section Soundness

variable (a : Nat → Bool)

def HintInv2 (C F : Nat) : Prop :=
  (∀ x, bit C x = true → litVal a x = false) → BitsFalse a F

def Good2 (Q : Prop) (k : Cont2) : Prop :=
  ∀ db id mode C F, db.All (MaskSat a) → (mode = true → HintInv2 a C F) →
    k db id mode C F = true → Q

theorem stop2_good (Q : Prop) : Good2 a Q stop2 := by
  intro _ _ _ _ _ _ _ h
  exact absurd h (by simp [stop2])

theorem tokenStep2_good {Q : Prop} {k : Cont2} (hk : Good2 a Q k) (x : Nat) :
    Good2 a Q (tokenStep2 k x) := by
  intro db id mode C F hdb hinv h
  change Bool.rec (stepRead2 k db id C F x) (stepHint2 k db id C F x) mode = true at h
  cases mode with
  | false =>
    change Bool.rec
      (Bool.rec (k db id false (setBit C x) F) (k db id true C C) (Nat.beq x 0))
      (k db (Nat.succ x) false C F) (Nat.beq id 0) = true at h
    cases hi : Nat.beq id 0
    · rw [hi] at h
      cases hx : Nat.beq x 0
      · rw [hx] at h
        exact hk db id false _ F hdb (by simp) h
      · rw [hx] at h
        exact hk db id true C C hdb (fun _ hC => hC) h
    · rw [hi] at h
      exact hk db _ false C F hdb (by simp) h
  | true =>
    have hinv := hinv rfl
    change Option.rec false (fun D => stepR2 k db id C F (Nat.xor D (Nat.land D F)))
      (db.get x) = true at h
    cases hg : db.get x with
    | none => rw [hg] at h; exact absurd h (by simp)
    | some D =>
      rw [hg] at h
      have hD : MaskSat a D := Trie.All.get hdb hg
      change Bool.rec
        (Bool.rec false (k db id true C (setBit F (neg (findBit (Nat.xor D (Nat.land D F))))))
          (Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))))
        (Bool.rec (k (db.set 64 (Nat.sub id 1) (some C)) 0 false 0 0) true (Nat.beq C 0))
        (Nat.beq (Nat.xor D (Nat.land D F)) 0) = true at h
      cases hU : Nat.beq (Nat.xor D (Nat.land D F)) 0
      · rw [hU] at h
        cases hu : Nat.beq (Nat.xor D (Nat.land D F))
            (Nat.shiftLeft 1 (findBit (Nat.xor D (Nat.land D F))))
        · rw [hu] at h; exact absurd h (by simp)
        · rw [hu] at h
          refine hk db id true C _ hdb (fun _ hC => ?_) h
          have hF := hinv hC
          obtain ⟨w, hw, hwv⟩ := witness_U a hF hD
          rw [Nat.eq_of_beq_eq_true hu, bit_pow, decide_eq_true_eq] at hw
          intro l hl
          rw [bit_setBit, Bool.or_eq_true, decide_eq_true_eq] at hl
          rcases hl with hl | hl
          · exact hF l hl
          · rw [← hl, hw, litVal_neg, hwv]; rfl
      · rw [hU] at h
        have hCsat : MaskSat a C := by
          apply Classical.byContradiction
          intro hn
          have hC : ∀ y, bit C y = true → litVal a y = false := by
            intro y hy
            cases hv : litVal a y
            · rfl
            · exact absurd ⟨y, hy, hv⟩ hn
          obtain ⟨w, hw, _⟩ := witness_U a (hinv hC) hD
          rw [Nat.eq_of_beq_eq_true hU, bit_zero] at hw
          exact absurd hw (by simp)
        cases hC0 : Nat.beq C 0
        · rw [hC0] at h
          exact hk _ _ false 0 0
            (Trie.All.set 64 _ hdb (fun c hc => by cases hc; exact hCsat)) (by simp) h
        · obtain ⟨w, hw, _⟩ := hCsat
          rw [Nat.eq_of_beq_eq_true hC0, bit_zero] at hw
          exact absurd hw (by simp)

theorem runWord2_good {Q : Prop} (W M : Nat) {k : Cont2} (hk : Good2 a Q k) :
    ∀ fuel w, Good2 a Q (runWord2 W M fuel w k)
  | 0, _ => hk
  | fuel + 1, w => by
    change Good2 a Q (Bool.rec (tokenStep2 (runWord2 W M fuel (Nat.shiftRight w W) k)
      (Nat.land w M)) k (Nat.beq w 1))
    cases Nat.beq w 1
    · exact tokenStep2_good a (runWord2_good W M hk fuel _) _
    · exact hk

theorem runW2_good {Q : Prop} {e : Cont2} (he : Good2 a Q e) (W : Nat) :
    ∀ words : List Nat, Good2 a Q (runW2 e W words)
  | [] => he
  | w :: ws => by
    have h := runWord2_good a W (Nat.sub (Nat.shiftLeft 1 W) 1) (runW2_good he W ws) fuelW w
    exact h

end Soundness

theorem checkW2_sound (F : List (List Nat)) (fk : List Nat) (W : Nat) (words : List Nat)
    (h : checkW2 F fk W words = true) : ¬ FormulaSat F := by
  rintro ⟨a, ha⟩
  exact runW2_good a (stop2_good a False) W words _ _ false 0 0
    (loadF_all a F fk (t := .nil) trivial ha) (by simp) h

def F_3 : List (List Nat) := LinkN.enc2 3 5 (LinkN.rowFun 3 f_3) (List.range (2 ^ 3))

def c_Kw_3 : List Nat := [
0x1ace5786c0076ddac9f26c940000256000001c8521e655aca1a76619c9000074515403b684aa53d37ac400762b0c8c00abeaec8b212a487442ad5397cc831f330e5c7a18c761700000001a0c731bc68000031975d0f0031895317c5a53c557b00314c4e16002151408667d4d4897a94a140903f2f9d60f84b5e400c480084e12c440023a1148520530005e25175610ab0000020fc400000000941d4aae4faa800001d3c3f0e002a94390d83a0d4d80010d77749764d400aa30d00000a9f0c0000067800c2c00c28000000000309c2000002a60000093b07c180083305000000020b3dea543000936a400000c1000001d10803d390f65d60ac0f020000010800234192f4a8742a3002a2000005d0005cc4fa85720030100300000002140023038a8097a7e4c000001a0005c4005c037a78e3002ffbf800bf400000bc028410c0e229e091e07152c001c2fc0780c32c23384f51805f19c00beefa8224b81e06a769c8140073cbb0bc8b088f40a0275bc00a6c001396e299cebe60400000000006769a0024a5b69980c00924003296c381cd52af832400bdc004d29800297001cc808000019c258362543a0d42c47c0047a961345e130df5ad0b25000a5400806949200072e93729331bd0a378ba296f691c00425c9721c7476f500000002f43200071af366ef23ce4666a004c800bc400bc292bbd08715ff914dd1742e1705b169fe66531164dc160661569191000711c34c19865d4941cb919400a42433c9c219000bb80090800904005aaeda3dc129000bb00000148701966551c2e0c71ba8e0cdfd901fc22800002eb7ec008fdbf8f800a368c1dc0051c0000000baa8b114000012f0028a5191b152e98f5454ba3c4181309893128570180e060320ac0301c34,
0x1dc8000000000371dc36fdb8009c00000234b5b6d00000000d7db00058d2b7b4000026f00000b5400000008ce6e8c8000036b000000018c8c50000000b5000000004aa6d8c0000026c00000001626cc0027c00000ff359b2000003f8000022f00000001192d76a7b00000369586d38ba6b7ac82da26a2d02a4609e1d49dd9c007a960248d54f52962c00003666c5b0002d257cb3b44007a55e2c9af4a0d457400002d0629ae002696b5e80b4004f0470a4ee2c47c1eced000811e8c55708905e68d9667d936399989d880034cd21122d244533f4fc34517001acd855b569e73ed3b45800d81e6d7ecf002ced789cb375d8b265566cc5626445400b2dabb2ac900263b20fa070316a89026d273e49a3b0692c01f201e5d70c405ac700262001e455cf80000030c62118002bd3a6222b6a52661cebd6da83422a984008a400d6a60d640000358000ead5e28d5b554e6278980069c00d5225d4e5f002c6b15860e4c2699563a65e2b9a53a02103ec439de3d4a2461751002c300350b0ac1000002b65d1fc00d3e23d380000125b0222002bf61221000005540000000d340000000000acd31a40034b3074a000004e000d2400af800000000008860c8fd200078800d1ebd001240565c000000034678400d165bd1000d0c00af000d0abbae80045182266b978341d0000cff3e00000ae1df001a30033d0033c0000000000ced810025a0000000000000000000096513001800033a002b70000000000ce5540017f003380000000337000003022033f3677800cd400cd0000000054d12548bfad8e6cce1f87a1d77400ad57e870000000000000000001843c261dc338002accd000001d17dad15100332cc730cbc0068b2ecb72c00000caf2aca4001cd11ca12300258,
0x10000000000000000000000000000000000000000000000000000000002e800000000000000000000000000000000000000000000000000000000000000000002e700000000000000000000003a80000000000e9c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002878ecf000000000000000000000000000000000000000000000000000a190500000000000000000000003a6000000000000000000000000041000000000000000285a13a5b9ba400000003a300000e880000000000000000000000000000000000000000000000000000000000000000000000000000000000a0dbe000000000000000000000000000000000006f400000000000000000002e500000b9000000ef3692d7e9bc211f9648633640000056511bb7e1ba6e4000010328d4350a3ae85f72da827d8a200191a05691000000000e839f4086d7d400000000000000000000c67d280b8f9ee779c7ce7fe6c00e6b99e639700396e540000394e4c00e4b9100390000000000000000000009f9b89f67c9ee398e2378da35b8a7a9e6789df8fe3b8de338be280000000000000007e469684b1b71b0491206b59d667c9f16d9900000000000002766d56563f895067563ae1b80000000000274b7ede6d1f0592dd9cedc04adb20eda5001ab653f1da7206c7d7bcd80946a407889c40505387e1b8500000e1383e0b8100000e000800804635ee2840900411b6000040a00353e0037f02f7edf400df0000000000000b5f7b000000000000000de80000000000000037900000000000000000378000000000000000ddc0000000000000037600000dd77400373,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ac00000000000000000000000000000000000000000000000000000000000000000000b7eafaaa2400000000000000000a23a96500000000000000000000000000000000000000000003c4db64c000000000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x113e58c199a3180110005ea1b66d94800861e034001b447e080b403f6200180735861e2b506800c1cac55b2ae3b076d8680d000590a01fb0400fd880066a6d49868ad418003072b155cac8ecb110402256f80d0006393a2e0001839571d762009588a12422c40001de5331b18c80500259c240570d07d450b210042bdaf3191f0484006325aab69691fc3fedb80280125611cb28650d02859080215eb250a8f82f2003192d55acb48feb220d0150c78050026d8351f136a003192d23f6c84091d7644ab956b210008114cabd920b68151425b49c0d796c2e68c5b987b0682ec4f37018aeb16c8002ee52d1d82a2828ed381ad3965c117b710f60ac5d89e6e0315d62d90005dca4b670543b9380b11902107fb720e85b8e80d66ea315d62d90005dca3b410084f8809b75744155cadc0aab691dadb1dc315d62d9000930bba2865401009a712029f15d0004985d1142255b8159392385c29d9c638a712ae80007443eb6c150ee4e06c195173462dcc581d8176279b80c5758b6400177446b68150ee4e06252a97045edc458218176279b80c5758b64001774428ed1db6e3e69fd7139d738e6dd639e574001272d9704ae80022b572e055d0002a69c9c02ba0001cd380496da9c80888227e1dc4f3703726e018b6b466d9d6b11843a8edb72dc5b6b696c8130089c15cb416de0032baba092db53939972ae4dc8bac0e0279b81b86820c5b5a33574b588c21c6de0032ba455723fc338496da9c9cc394724e41c7bac6e40c5b5a33572b588c1dc6de0032ba43682b651db6e5b8b6d6d341574ae4098044e00032bcd86cedf1b3800652b596b367000c9dbab796ce001923746f0d9c003226e6dddb3800640dc9bb367000c79b8b756ce0018eb706e2d9c0031a6dee19d60004a2db9c2bac0005e5b6b847580004bb6b6faeb0005206cedcc4700a026db5b92d66d6e0dbd3676feded330a06e8304078044e0e1db836f6dc0033dbac,
0x14f69e91c2ba000144a8b800543b1380790382741d90157044d6c91d0018c969ade2e8c0d7b3ce67c6dd5d06c0ac9c82e8de2d442849800c1c8089528a55c5c9253cf67a01961a230000a9c345e058abd9b1df1ea359ba943092db59b1f767c6e59e8671fedc8001741325da6b33f412cfcdd0d66ea0004ccd62e2cd8150ee4e01e40e06f1fadbc4e83b6547cdd61d01acdd4002d35bc264bbb030543b9380790381bc7eb6f13a0ed953803a0359ba8496da4b14f1d35521dc3809e6e019c7fb726023a4518610c84309a83f0007747fad35bcb556b1745140b5810316d64a871b754d825824b6d18aeb16cafd5febf199b720005d1452b4576a344c301062dac6a8a66e02d07a36f000a29468982e2bf418b6b254c09ba9b25fadc4000982debfc18b6b254c05baa305fedcc000982dabf018b6b5aac0d6b1b25f8dc4000982d6ccc24b6d3e6eb0961ba43c7dd999b966c6e0ee151062dac7f0ce6e0584bf371000b4d6aad62e8a2816a4d7000586f02a1449c00028a448bdc3814d6fe0c46cb6b1aa025b81b206cdc4000515aab58bab7d00a0042396550a41095804001839011fd206df00280108e595d2903256631292150261a4001dd4047f480b7b01a00077904206e8c0986900a004db06a3e26d4c62144a2000eea023f6de8091d507a128bc000408a29014836f2018b4139170000152ba3b009880b7801a8fcfd80020c4107f3876bc094041b431cd780060e572ae9579d81fc771bb8061d228c7406d3082240002a560ad5578ff6ec01822939170610fd80d6b0d4c00000c1cae55d2af3b0770820fe6bc094043884e8003071d83b80b081b581e2494069680004195c9d82083f816b533803a4068002c85001faab41e018228ae23e88cba800c1cad55d2af3b2d480280116aa04fa8020066a44c8590018c96a92a9087f9001fc758d24152701881bc7eb6f0f62ec4f37018aeb16c8000e8f41e7977610d2584092,
0x114ce3c34a3d092db5b82d90007750112a2e85d9458295625a8b616e1272a51306e2e4970151024e00a41706c0264fcef8ae11a44cf61746eab64001dd4044a81489344c1b8b917152e8f40b80c28a468c123d4b8e28005ea516a314b38f02e030a291a3048f52e38a14c5d095375092db4178d56e0002f51742eca2d5896a2d85b84ab89092db4650e01fadbc3b87013cdc0338ff6e4000ba176516abc4caca062dadc4b022ec6a16500f588018070e60007750112a712e29c92d35b0b556b1742a05da2f82c55ce3024b6d1ea359ba8e01fadbc3b87013cdc0338ff6e4000ba176516ae84cb02054409382cf3b2a5c360e52300e80e022168dbca99272204040217e2c2dc4891296e4b640060e4044a969ad85ac5d0a82ae56424d650170185148d18247a971c506914c354ba12a6ea125b6b020e27650d110074070808a05943387f3705febf1998003bae2569ad85aab58ba1502eca2d570275642604ab8912427d39ade5ba05c063897101f8005ea516a314b0087140cd111be3c051000006516a58040dd7120ccf08533c04b400006516a30040db7101593910214486486a5d05e354a11d82829551c82a4e01185f8fe6e09a0a9a6b1c4dc56c8003bae24a802756425654caa43c898b9b020ac9c88103a6fe2a40e1421540eca0a564728688802a4e01183890119c2fc7f370062dac5a386708ccd7e2ff606dbc0b11170a2816538266c04009869112c08212d90007747fad35b0b796aad62e85422f387092db4110f40005d0bb28a55c5a8b616e7e6e18c0b3e2a4e0dc22d90018c969ade2e8a29573ce994e159f18167e549c0b845b2003192d35bc5d1452ae79c265818c5606eb16c8005a6b78bbb84092db4110f445c0c5b59186debfd7e33367e000ba28a55d32a6b1767061593905d1bc5a885093000541452ae79ee0824b6d286394dd21e3ee874dca1c37077000174514ab84c976996e0482ab94fa6ecdba7c,
0x11325d157b954a4539580000ea5391015044929d8f2172102d402ba063c918e39f542c32c8e000406145da2b9728e500e800c1c4aa53ad344cac0b516e2e05c9013f2726125b68c5758b657e3930004aa53a265605a8b71702e480b073f22e8e503d8350d89fdd60bb0543b9380790de125b687013cdc00060e25529d132b02d45b8b8172404fc8ba0997260e06318d01a000b214001e304002b01fc765c90021341640a85400013969ad40a048dc88c2170d48c680d000590a038c70ee41bb01009e4988715707c30c01030134170090070d61202386a00800146a8b52b83969ad95a8ae4281295c03085c35231a03400164280e31c3b906ec0402790e4566641f01e02401ccf08f0040c00a8572cc594f8804000a3545a95c1cb4d6cad457214093a7401a000c72745c0003070fe3aee41af1b404acd80838a0108e40000052b8395caaf1fc770ec1d6718094e8975268000ef1dc8bee29af2753080191c80041e5dc9a0421825548680051aa2d4ae0e572ac1578fe3bae1c02a4621016c2d01b2384580012c572b756a2950a2dec5f8280549c09e17c3bc8c8d88a6092db4628fd75806136b740be178330b46dedc16c80051af44498744525c96e32700c5552e8000540b1c4c61560c9006a8f1e2494b403f0004194a9d83acae416a390ac9c8511422828e4001504408890f22429c1d52900d000854821032ce0100060e4047fc7f12347a0140084850c8e877967008003072023fe4150a80500211cb2a3a1de4acc625242a0340037c0261a5bda3d000775011fd4b815939102144c90e92241c46c8ec9421540eca0a564728681527008c2fcd882f4b81c593938146dc0939102025f8b0b712244a5b90316d6e247400602061044b335f8bfd651767181b4df8647080fc9a3870d01944d9ff1a42e5be81b0b445083b803e0014008472cab949598c4a4854098695b2000eea023fa3fd1e82a2041b0099dd4e01185f9b1,
0x1092db50486e00a004021c90b2359ba8770e0279b80671fedc988000c1cab8931242e8eb04cbb62ecaecee1dc1dce60000512e82643aa562040e92913629cac05481c0549c0230712023385f8fe6e0059c138000400c0f21d00e054fb80100803c0711145c0c5b58b470c315d63335f8bfdb7ad9000a29572d32e8b544c21a2040e9292561540ed0d1101367fc5481c0549c0230712023385f8fe6e00c5b58b470ce1199afc5fec0db7816222e146937d0361688a107704e000100303c874039ed5242e40a8655b2001452ae5a64954f0311fa075b7b6b1aa0240d85b6e08c02711518e0080181e43a01c088150aea79b9800514ab9699275e84081d2521980ed590725986659717c22c71c5481c0549c0230712023380d85b17e3f9b80316d62d1c3384666bf17fb036de05888b851a4375c138000400c0f21d00e7b57a0c702a15d6c800514ab9699272e8a78128086f4e89d08a101a000779042067d80060e3ac1450112343cde41f000408a295748343a3e42c805002724370dd1723499f0040ea1445802a4e01e40e06820aae51ba3646a8d15d2db0005d18187429eaede72f6754a5d7c851438014980db0ae1942a000258a29573ab3ee9413000610678d8c80840eda52d2bb5469bd6b3772dad995bb3b39e9b9ba3526ec0403a8953ce87d9a2082d6b412c2b653c1747615243cc08dd0496da3d4170d66ea1dc3809e6e019c7fb720ac9c8dd9b9370098f518167eb64000512e8264bb1460ea771c781a1bc3b0a90e51943f5b78943ce87cee8e1286125b6a091acdd43b87013cdc0338ff6e4084f518167eb64001741325d83a94d372cfc6c8316d63f85f82c068dc0c59803145b1b9a3b3027a813ad90001443a94b370125b69431ca381c0b951b2d047eb6f3ee874dca1c370770a90ec1260c5b5962226204b7375252448590c85b2dc8000510ea51dcc0496da3287eb6f374879651f743a6e50e1b83b8000bb4cb,
0x169ed1c4199430aa50c70132000003aab12ea261e710570a008fa8150ca000272d33f813092b69004a040a857000139699fe09849db30564e40e41a02b0582fc7f3702dc204899626eab64000752a05394609569e44c408ba6187c9d61626ea0c5b58b4016475b7ad90001d4ba89879c545a392a03edd4188556d60016f8924985d57d8d505e125b6afb1e817c2f0666e00c47eb6b2304456cb6f000bd9452b12e8fcd9732e6f40002860e3ba4a882a0268c0480387d700464b392b36cb6000151256cf88c81200e8552e32e6420119a0af0018396a850560414eeaaf5a4cec0107f0463e04280009cb54282b055eb4901b340d604803a154b80140080450c8e877800c1c140829dd3f44a90132e062155b592a03edd45a00b6de001262d25be5d58624d68e4684909f3667bc005ea51a020028dd6146cc4909f33ac295f017018a303b18314a0cc9eac03f00e4000757b0f46f514d60c58c4909f49ac19a30170185148d2bc0017a80428d006b001509c09a9c014095000c057c06e562ae4a7abb066d3d6000000c021b8c49530a8c4909f54ec31601fa066b08f08532c6002f5008518a606da7504a0213a9b42c8003071d60584154a1a5218d60a00060206905b800562a330702c2068240280100803c6085c0721593938006a1ed1db676823e4288b0176279b80dd1723481d89d3a0359ba8c55b2ca8f9bac0005dc28922254ac0379dc01a001219c33844bc7b806322040f1b190108142b2727009294a000c1c145d6146290529eebd17704acdd00d00090ce19c225e3dc031913c6c64042944ce5f516a5a576a8d37ad63740a92b2700f2070a92d9202545c08050dc82424b6d1ea7706b3750ee1c04f3700ce3fdb90d2606e09c021a5e8a782c8f900400c0f21d00e054fb80100803c07000514ab9699745aa5d95800d0009d4788c634a4302e06319e2f13737400c4b00722a4200940430d5408c5b9b111c2a7517b71,
0x100aa48520020863f0002afc6523d69928098498922de76ee854a3901ced794680055f8387f387740a509a2231ced780008930800157e0e04ee7daf00032c61c46889308e75a939e1503f03710e2ae3907d00222c421b000009ca2d69ad95baabf072035a8b794629752a4a5bb9250c6cd8228896eed49c5008000abf072ba56aae4ee39e472000a580608a2b8468005178394ba95574ae4ec0263bae758d11d0162d02584c0f44448c36f5b2000baa8b13024d57875738e3c1205c1341b829000516b516f12909ad802e38f0481b8292fb3e4eb04d0091aadc018b6b0005d44c129516134493450ac9c8b618a30062db99cb2b854cb0b711902c8891296e4b64000752a0530a70936343ac2c1d50d6003194835a64a500b136c0719b480009c7f169add91849582a2b332d980004e3fcb4d6cc8824eb79af03f0400008210655c75816add15a430cf2dd43a018418ea5760587628302401c1e84a31e0940430d338628c018b6e6c449995c2a6585b8b1001a001c29042060f82601e0040542a0750ac9c88eb9b138779193740680ac160bf36232059112252dc818b6b1aa025c8803022e64f93ac6e0b64000755625d44c3ce5a64a891abe0664dc973133547101b1b26e24f46028a3c05115f069298c68f29c509c8c1b997745218c2689c3bc8c9ba24f44c28c648b22244a5b92d900c20c082830ea0490a1212f20003a97525448c269fa12653d45a023ba3fe42add10e14d8781749ae70d180c000a2ef528d526a51480dc57c2484fade5ba002f51b61be9340b9462a8e7d82a4d066af8ceb4541600145a9300c3814a0dc36ee718301a0001d5ec3d129ae6d3681822c471ba2fb1a22900017549848c28b99722284bc00500264db303d6d200c058b46de128118203f812c4784f0d89f9d60784320bc5b07206e9b12b8df144044049b117e0b01c8564e45b0c5180316dcce595c2a6585b88c816444894b725b2dc018b6b,
0x10ac9c8780da3240ec4b86c4fceb07183c76804c5f8fe224b4c1b89b1e4ec9852a557a0cda42c00c40b40d8091aadc1b91f6700044899626eab64002bb52eb79010512537a94717512aed5aa035058ecc080c916420d8382905c0015de0e5f0c0948ad85fa53dda00627028cd4064000aec152b40583fdd9b4a75e0014a390000aef072915680b1588fe6a8d612724f6a8034001c027001913800c1ca455a0fe2080981634a22049c1527020aae51ba3646a8d15d2db000b617e94f0e01d183a7312427d83b4a02e030220c00017a8040051b86d1483b21a2290c78050026d8351f136a280218005bc7edd8005488170861a518c094041d434e634e39591721482c89a012354010683ee005d19ab762c84088364d654cae1334bc51c068f10c633c2689c3bcb500c37400c039d78350582fc7f370000a5188075106b65b88005765d5692970ea1b96f09555c53d6e31202401c5410f624988bd8fc760005638005778c8fd2975bcb5c25bb100a724370dd172710002bb258a5dd7bb67600345b8c6348190d4000576ac48310404eebcc6825010108731d434e034002946203c4318cf000abb0702c570a2c14ba30aa2f8a90ec74a0741302705c08418b6b2c444c40ba35b2dd45a36f000aecbabf252ef69d70c8162960bf88b1fedc82a82a4e01d02b27239c0f06b0316d658889bad74a0756cb75168dbc1702104e098002bb2eafc94bbda0e8e8c4c03c1acdd4c0855062dad171117460756c8b46de0015d9757e4a5de7074604eb42b27252a24c002d2290528a714c79ee9482ab90a02004b8cd1543305982a4e00596d800576b494b874604bdde73a320aae42808812e334550cc22e0a9380295b60015dad252ec097bbdb0e8e8882ab90c025c8b82a4e00a4899ec03edd56ca79738becf93ac4f09dd3b2ba000a2d57abb29af6cba8985bee85c88431a2014009c974200157e3257723d69928098498922d45bca4875998,
0x12244a5b92384f44448c2db6160885a36f06250ceea1f5b2dac6a82f6e0f080028b51aac5142f82e69f02b27246c9e55d1491a6428498160549c0232b1000a34a82f85eebed7e87444a9ec400930ac9c91a27771ae2d5d02a4e02209b0002a0be17b8744429e82b27246a9e1c72ba21424c4002a4e0220a70002a0be17b8744468e082ab936e9f13da7a470ae8002282a2f082b2724faae84a8941da52469912252dc94c2022bc600c5b735b20a9380460e200049a8d562be16a874452f040680020c4e5bc045001838130291fc410ec2ba780034190e71e251cd306324a0014590655eacd5c82d77ee3c9f8a61aadc0ba12a6ea0014597112aef8898290427b0ba3755b2000b88930e25354bbbd30a1b59b089000abc152b18bc3fdde00d0000c920a283826199b0ea74000145aafc1cae22f2b71fceec0680006439d401d12d083c1f934084018751a72eee7c0028b55f8395c2953baee83d11d6164448c36f5b200145aaf126b4c3abb922e0b95d800572ac580af8576c0a5994f770014009190d60002863224449093201392014e4b601ba2e429000258a2d6a122576b7826bb70ac9c82604b04e0981491e0500a938016000abd7bb025f0a2ca807479cd358d04b0981e8889186deb640009355ea2ca8075616cd84483f26a431113522ecd19cf00f08a0010128c514140952af56aae55d2a666c041d0353000003072af5727622f1041fc8895334d066888df09213e6cc919443de02800006514a586eabc06648ca207e4446f95e11a6160014529651ad380b80c0148f09692376e1f80028a52ca346e30b2c62484faa6616d380b80c47c88819ac00140000329651a370043b7024530908004087e8fe2025192156e06c69077c0014ec1c80a6b2262542495d90120aae4dbadc4f69e91c2ba202000ba6324988a1db01e0cada40004e904494fe2d37644a871b7506250db5800576928491736900a8590df4e02cc8b821,
0x112b35c9512a6ea0004abff3d87b1ba8009ae24dffa6e4dcdd0003fd132b516a374000255fe4d44648c9ba0009a824d36a6d6e8001fe0934628c5b98007f62659c36a6e60004acd27f462cc5b7300134849a30460dcc003fa1263fc7fb72000fe44cad35a6dc8000959a0fe0949296e4002680934d89b1b90007f024d17a2f6e2001fb8994d69adb88007ec256671612c2dc4004ce1266c8d9371000fd84989e13cdc0003f41323f87f370000256668d51aadc0000957ea6c4d8b7000024dfaccd1fa3f5b78007e62651722e6de0004acca7e44608c36f001328498b4168dbc003f2126ae5a22d900136182a5a4b4b64003049b244c89ad900135981981302b64003029aeadd5bad9001351809de3bcb64003009aa9c99d2d90013497f980300b64002fe9a69612c2d90013417e912224b64002fc9a29c19c2d90013397d9532a6b64002fa99e2fc5fad90013317ca1f43eb64002f899a548a92d90013297b911222b64002f699641482ab90008891021e45089912049092db4001742d85b8bb16a2e45c02b0564e4000a314a2a0520a614e0620c5b58001302484a02a0549c0000740dc1c1e180d0000c873a806f00fc0304515ce7c0028b55f83a359d63b07695d3a1092db462bac5b238cba1ec062dacb109876ce8410b8d0462a00207c6eabfd7e333000a2d5794d52e8a095098406b4d5db8e00a004370fc6cc0f5b48430941500ab8c12000145e3252e4aa41ad391eb79c68050022d5c3b6607ada4250a1760008218005178c94b92a906b4d6f04c094e308a8c700a004243b207a8f4010431205340900770e0112e3b00018394592a52e3f8eeadb5a6b782520271601400b136cc0f45eb69142ec00104312043c006325164a94bad35bc128fe20170ee31c3b92720dd80813e0f03b44a00044ea2d7c06f55e5355aab952a0a546a980ac9c91baba1283b4a48d3530808af180316dcc1527008c1e082ab94f654cb0b71,
0x1564ae449adf11e13c048fd43e1183c38c03e9b8c082978649c913520929dd3b26f4f0c2d3826c4c45e81b0561c4698a380d000590a009e054b7c119f3666bf17f88a042e481f8060202b88fb9f6dab65b638e16cf08628040f800145aaf29a8a101ad352edade18a250e1253ba764de64c028016cc0f5b48030941500ab8c16cf08c621303e7b04784f0126c5c481a052084c092a000a2ca6a2840720d699762d45b0b729729cac44aadf0c21916fb900018395d1d75b2f0c512870929dd3b26f32601400b6607ada40184a0a8055c62fb4fc23c049b1052084c092a054b641199f09edadddb537140e05b80d0006d1bc03f00c0405712004a021b538e16cf086280473e1f00028b55e535142035a6a5cec1d66da23c048fd43e1183c38c16cf080881f4dc604148217864f0a80494ee9d937a787729c936acd09c3fc0028b55e535144835a6a5d5c48a563214ba8935b21253ba764deb653c30b054ef9e1000516abca6a28130a5d5d1716d8b6424a774ec9bd3c30b784158b88ff054e240d1f3666bf17f800516abca6a28130a5d5d2b65625d1b5ba1296234ba9d108400145aafc1ca5d5d1dd6d4e75512316a4e7dcf13e24449d3826c2a04f13926d786ef4153be000a2d5794d130a5d5d07444e5c56ca7f76cb280ea2e000a2d57e32450b4c4c8c518aeb16c8001305dcf99f3758001269774fe9fdd60004965dd712e2758001249773e47c9d60001305d526a7e4fceb00024b2ead11cd3ac000924baae172eeb0000982e692d5d396758001249734fa9f55d0004525443a1b736eae8002272a28dd1baba0001d11394f46c8d95d00044a53d1aa355740011194f4688d15d00044253d6b2e15740010f94f4f29e55d00029a1d112a784f0ae80022329a9dd3baba000884a6a764ecae80021f29a9bd37ad60010004ca33466b58000959b2b556aad600025600b3a6d8b58000938033646b0d66ea001ff0992c4589ba800,
0x10003c4630380c64940060e05b7a9582b9636094bb1d12ea4d0001de51517d4c0053fa4c011ba846e0109f0570a80780020329a8a169c8244e49026a925c07209d03745e3907d0180042d5562926ccda4018901500240f8561c69b8c08b312eb7de1a9816c8c43305e0be9c9369f345cae42503d0462987ea1f6361253ba764de9e185bc271e069b5b060081f00020329a8a049a8b55ec956680427c5409e2541600010192a7fab4cb516c2dcc04bb2273f87f946af97e81bd4c00677e00192a6817e6c80829824449d3826c2a04f0e69284e49b5e1b0b46e0a04a39f001838a689351689d57a8d5f0c6ddb00b5722f85a000c648a049ad260c2718301a18a000a6a28602ac57c3d14461e076bc30501253ba765b69e00014d450ac57c3d10e8315e18ed0f01253ba764de9e18582843e3f5668b67845eca68863e6ccd7e2ff19e18d1882a18a010b20f3128e3c0d36b1d01b40303f5b288c22b9f0f800145aaf29a8a101ad3574b7c2e12600401400b666d223c27b91006025310180ac0bc53000c644a9019fc3fcb4cbb16a2d85b946ab9562ff5fa2cd72845800203572b7428a6200a0045b0b5636925b2b6629ac14bd8860308c4721251e2e653f00200623c2780959a67c270565f8bfcf9b332e23fc530fd43e0a1e1ad16568a1208494ee9d937a78616f092c230054314021641e6251c781a6d60e05b80d000de0030457800c9d026273e1f00028b55e535142035a6ae87f2230f03b5e182843e35424a774ec9bd3c0813024a80014d450f69e8ab112a5903c0ed7860a04a38f03487c6a8494ee9d937a781023cdb59812540a8628045bed49c91a628e618e080d000590a007c00c1145711f4465d40028b55e535142035a6ae87f1d94c4e508b018462008018040f823c278094c45e81b0560bc17cf9a2e0ccae47109e14c3f50f828128e3c0d36b78649c910494ee9d937a787729c136000516abca6a28406b4d5a2b1,
0x1514b51699742ec5a8b616e3f4ff849a3a00a0040202d036a994323a001839452af5a84a8912b956aae882a8c404dd18d82f14e0030702dbd4ff5fa1736e60085a9d502a36c028016cc0f5b48030940031928a5a64a89104c906bd8068b718c000830fe208e25618090a24ec7ea1f0005d5148717a024d7c9842cc4546384e1febd80183745e250c201846212c3d10516864c088a20d804c0d3440123f50f82c7362713926d634f08001755a64a8b922629c8a04987547ee653f22e03a0154f0020600790e80702a7dc009fb022a60043720001f0001755a64a96ea8abd480c942d424c6118d8060201f16198409e23db48e460a128028016d80c0bc0230018c96992a5bb7a901c5e250b51c312655e7ec069fc47e7ec44800514419c3b7201a0008d8b70705a1c9336740a600437602013c47b6621cb797a00009cb4d6ca8ac1ca3101ad43fc49d7b31e26cbd81b09e2b82fcd90a9772f0db925a1ac3d95a0b30c06053702a45c074f601f038000baad3570abca720356a1356fae1452be85b83801a00019168724cd9d038a010ee83e1cd2509c936b761d4dc4f5b8f0343780b1051680848b8603029b80f831408a717d17d536b4800175570abca720356a1356f8936088a65a86f6e487c7e80978223c278002ea80c268934521d146ab16e29c0939102520dc000952ea8a437ad86e00480387d322464b392b0018c8fd02d256dbc028015bc0f487305006044250231c81b007a27688000baad3244ae0b92265ba53957ab4250b649536d722284002d409c7e9699236d80088b1081341700a8db000b50272d35baa554528d252dad9f855001358bb24c132d941512c46429c0002d571350491736565409e3c305025024a774ec9bd3c09c14a0c4c90f01b4f0926800c640b494ab85f0c0546a954509cd1b0830928d16b27946a00016a2829e93539a4d0017a8040df51805c0628c6141d8c1a39724e401993d5803608d80d,
0x1244a282804c5c8d384694b2184d5cb03f01a6557d0b718c00016ad45a65d70728a0a0135c4ae32c648c9689213eb91718170186f4de00a028001451041fe75cee39621c3a4b48c008805c0628c6140cc0a2c01b0b781803d0460dd179fb0308c57d8527280042cb4e4fc8b80e9005300202e11b134080fe346320a180200005ab5169975c1ca282804d7124157d36f36c0031902d256a193f22e03ae65c880009cb516997524640532a473f6a60042fa6da1708d80d16e3181c1011340dd17af602208c36150636a19a20206e400028873030dcc05014462bedba27e45c07420000c1c0b5452d45a653914975254489c71632464b44909f5c8b8c0b80c37a6f08605c6da494318201123a45193531c0fc0501400183816a8a5a6538baad95ba5c895122560899d60ff202240540610c8bd81186c244dd808286688145b6043040dc80038e0e40dd17b7301405118901080dbc08bb000183816a8a5a8b4ca72292eab79ba21f1aa0a8b103c05866cdbb9600183816a8a5a8b4ca72292eab7849101062810b025a5aa09c149814067a4be08c4e48c880b440a2f0d8f0cc152071bab8e0c8185ba0206e4001b78116d810dd812a0545881e03b00183816a8a5a8b4ca72292eab784915072c014370dd1720009612a244a5ddb3941ba1497b0233f61b0a8073530021b58184846198d91b5860e1433440a2dbc08b6c086ec1b980a028100103720000030702d514b516994e4525d56f0fe7fae389e17c1189c9190004525d44a86f7f8dd54302f3620e161864290084149810c2dd010372000dbc0236c086ec09502a0018381694d29c929452d4950b4c388985bd2c8491011202a17b0040464044b800c1c539452af5a6b7a5912a24424a6b2bb6e823c27af600808c36078001838a724a514abd6a4a85a64a891172562a184784f5ec08dba36f008db01819430ac6da980014e8c5a90e370c28c7489645e1587a2b900183816dea,
0x10c8185cba135f69f8190e707c30c049b10548b80ea2f06e00016975c1cb4d45a9776e12c94a035b0b7c189921e0369e12df0018c969a8b25280d57aba29c8a1919b70922a8663230f0118668b30624781402704c08440829000a5d7c30256253838ba160e0a04a8830000b56c2f85faac4a7b9d6e81880d8002584a96a122012145cd01215043ca697b1f8ec0002045a6a5ddbabb5bc12dcb8050b61680012c254488943ad6e80143138827a05c061bd378234a583f0b61680d802060149ca00150cec408bb071e07d3703613c0a8951810520b83086401a6548db046e82dc6300005ab50ba922130a2dc494f0e2e38028240b61680d802060149ca00150cec408bb00fc0280fa6e06c2781512a3020a4170610c8034ca90016e3180002d5a85d49109871253c38deb6e805c061bd3781089a03f01a6546c0b718c14c43af60000b545b8951b7a98209213e82d8225b25a58c0b80c518c281993d58000145a8dbd40217b04418005c0628c6140ccd19695804006c11b01a0003a8b718c0e0518e92d67a08824d4e04a41522f06e00016975130ac0a78715b09cde18836e026c790c00887a4be16d6e89cd8d8135ec87c6a8d20dcd39392320548b80ea31030dacc187602e0314630a066b00050140c40b4028010b61680dae450c045cb90106000016ad45a65d5452e305087c6abc36e00a91701d64e2544182f080dacc187649ab8c4d8f21801100b80c518c2819ac00140503102d00a0042d85a036b91430112020c1cb80005ab5169975514ac57b231030dacc187602e0314630a066b003102a45c0746aa1f18a250168a215253c36344046081b90005ec0bc200313243c06d38e0260280a38000a0042d85a036b914301172e4041800005ab5169975514ac4a72e309e0e1718130140500d88f6f201c0f2fa002a180885913400016ad45a65d54504d72e0146d8570ca0009612a244a29d5afa186bd850002000138952d3,
0x143e3540014e12a8a43a9465a8c55df38325415805afc5feccc111180542d000176130b49574ca5d41597e2ff666089df3830164602603123c0a10f8d504e6dc40826052adcf982a16841440050000c084c2d279c8a4a60713a0588e81f3000c08bbac253a9319d27d018298d8bbe0ac0617e2ff66629d1902a6ca9b4005ea5b9359262b89a85d9502a0256001016323f44ad538053328ac5c85200406dba001540c558b0302ae003191285b28096f2d42452215181200e464b3800c64808fd1fc256a811b0495b60c5e1000448531102222905283a1464509d553aa3584ba84909f3667bc0b80c5189d4005ea518a600429d02e8f0a212d2460007028c5140253e829042dfc003025eea5d4522429a9847ba1125ee48030ae23e000152b0574af0161d944442dd4348574ce8152d3572088f938a01020817a6112c9f4001042e6770a014734c3884f3366bc0340014044429d18bbc044ae4152d34fa6c4080e1714020410002085ccee3f54c2c355033804a021888e153a9ad880821948b81522f362984001042e6771fc27d5860001fad9070eb04129f05ed215d10b6740a87f22f000410b99dc7f0fd130987240094040b86f0984068006b0e4836a7d5b20008260e3b8ad1582ba5780b1d60250108487b92f49c8985180d32a2dc630064c23a000104c1c7715a2b03acaf0163894fa094042124223dc9780607e9847406d4fab6400104c1c7715d2b0578ad5d4006070b0c000c115c48112aaa04a021c92d9000413071dc574ac15a8fe4fa0e161b366bc001bb0c10004130745e560ad5579f20acb857e2ff3e6ccd3e9f477c0a9ce9f2000a2c82128bd4801481dc4485315b1f456c9b125a2f000410945ea400a40ee22429824cf90565c21c03b8fe3e419d69a7d3e838117000516410945ea4007711214c132e745924836e0016cafd452545918ba102d3de1b70646011d0981254e750f8d54e04a42e12609e0e161800,
0x13aa2d400051406b4d45129132eb02a9a2606011c13ac7089c80060e25254169a8a55c1d158a8d576b7948adc5b0be26a8c518a250189926e0010a48d34064a1e1ba169ced0c092a4e04a4150370acbf17fb33690774a93a86c6003071292a0a2957074562a355d976522b617c301130eb02b03745ebf17fb330443d15c800514ab8bb2d813024dd40494709e96d87108c0e854880786c001204f2982fcd92724da87c7e816704e00828b4054364d880956006c1680040280c289295a6a28bb2ae518e9018b983706ec15b9b1380d416000bd4145582fb602be03ab004b682c4909f3667bc199e028805c0628c7104f57b0d70c4014e48650aebe8fe9190018c900922756ac40900709011c0280154e003191223f480092126404854152b970cc304c2b73d47cd9b37253002199afc5fe6c417b240200fca588d69c2f43f86d01a0008210321a50077aa7562c84411c90b416d0a8001318c83a94c7a2f6d6fa8d2e6eb42804d5a4bf84b88a0764081896e0682e8158004521d4a63d17b6b797e817018518aa3001fe4b89bafe13c0a8d88a60a621d7b2fd27e0004c28d2e2d8c7788200a7f82385b0b45012e01200ebe553ab16420004c6320ea531e8bdb75a14026ad2400b7cb9a157485010aa3d104014ff0480b61680063275a5cd0112a3febe406a9462070ce112f1ee018103720b0790000103c6c640407c526d8d57af93d69696a8312dc0d01588a00a7f83e85b0b429116086690ae885b3a054ae4110230fe0004c6320ea531e8bdb75a14026ad25be5cd01ab105e21409007392484bcb210acbf17fb3314c0b402801032cf8520d01740c4a11d828286038ab105887c6a8f80b416c7c89962a5b8d882a0005d84c2d229c928491744521d5ed84b62c724520d0076334798a20248504282f0acbf17f94a14c0e49097964206400176130b49fa1744521d5edbd1097214921260a053558ab169e1445103106866c1582c,
0x14260f81e84a186014fe9300ae1940a80055c489699fa096a35af28d1b02241000055c02416b0104a020210e624047c572d901e114002ae516ae814af700410ddb801762ec000632516a5d6bad4244b78282bb57c0c46416c3144743d2f73f03245900056a02569af75f6bf57f8754b61b00780e6880e84405d02c4145a3013029b80fb8702401c1f03d0940780100302a15005ab931e0453926d3de001572b12e4ae545a971305d4280935f04a891a140f4af805ab920a2d0002b11305d44992a2461d4f783e7640480394c2425e4da8053de6a401003132dd00080401e038002ae51814169ad52544a09120b0248501f14c2425e4bc01e0ae0015728c5a6136429273de3fc2711518e014311ff0546c404b9a3344c44d800258ad4048982eab64289e0620b5c12aa82188350600055ca32309b34b682c4909f3667bc199e028805c0628c014e2047000518a2c0431d742aede1800562a5d7c302572c043a06e602bed178374fc0004c2d85be5d578ab9044158153893e6ccd7e2ff000abaf52b1516260b81745981580f9ec5f8bfd9982f3629319d02a7507cc002ae5beb6158a8a5322610493838003504bb300c89dd780000183816104518aed5a2b118a0c5cc1b8056e6c4e02c5769c91921f1aa0a9188184c4c040b0ec704cf8678f101a7009c3b333426c628041f2911b180601cebc002946207b8c88000a280d4509855c4ad5d875562a34ea8b662a0c5cc1b867c0ac1621f1aa32578acc1649c0948370acbf17fb3305e3700d9b1054ea0f98000a38c94509855c4ad5d8755a85c16c0c5062e60dc02b7360b02689c4e4315c008621e3483734e6d63e42e00343e355192cd23211c240040f8ccd7e2ff1c8c74c187610a678d882a75026c790c008805c0628c6140cc0a2c0048189d21f30467545abac00014501ad35144a4ee079038ca93f86f45cf0d2b1dc7482843511909e531a706e1a4c0c0207c1b2e09c0023,
0x11423480012c2547e96fa970a2cb9ca001142ee9cf0d200400de232e03e3d4650fd09e08ceb0fb10cef5430043286158db536a42591782a2586c5b980a0282f01037200020831925000a5d6f82d5145cd5d2b963025476ad154cc8d322704d8dfc5481c0fe11838bb6318c606708f43e00145174572ac57b89399921641c8909af115da724dac69e1800572ac449af82a01c0a606e54ce50008041de3495300052eb7f072af574ad55ca8a2544154620277a08cbc37a000abcee9fb7740c4499491a64286f0161141d0003035eebf55d28a2a01bdd5a7036e2ac220170188f8df0ac4d8beddb0040260684c2b70c045c108311265a9c410a02c415968d8602f0d6f8005a602545a975be0b4a7074604e25b50821c67b0a00565f6bf17fb3377c0a9b2ac2130adc5a000516a5d6f90455ec0a6532d01240401805756a20c92e75cce207eafb43e0a08f2750420981382976c0109f0491543316d8cd130adc300b3000b4d4badf05a1d1810715be0c4499491a64280b0005eebf4a814c29c1bd6896b75834de18b30c0934002d3012a2d4badf05a1d17bafb5fabfd8114f368e35b78a0086ec05e90f71ead9341b42481d8a003858600019336020e81c50080eae100508e1561100ba8928a468c1235000b4c0494f516a30a62af3b83f96f2a24c69145584402e030a291a304b7c090070d612023811760008310430a41b9c7824000b4c04e0e516a3016ade2ea4a53423154415815389666bf17faca000a2ef529455e5c9589762e86d0f91b404ad496cbbc020eedcf38a010da83a82e748440939d94d0cb568a992bc1740b0005a60255aaf75fabed7f94f452a2d4bb020deeb0028013303ac310c722a41c8a0a100400c483a100eec4450197601808b8005a6024a7a2952ec0837ad955eb5d6dbdb7480485410f29a5ec0020452eaecfd48e742f0c699cc05208400297520bf58107429a6dcdbbc20001d0a8b880d63acf6812,
0x15a4ae8a7b957342840012c0127e96a12a0a2e383e868260a9c0063255c7e96912b6781f46893254eb9d46b6c0126c415003760bed3f22e03a003192ba55ca2c04975124b4d9b80568a3745c8525f69f80139a002024d882a0060031928b0125d449098244128952e701a4185c00020c4107f3925cc0948695524047c570003bca35582ba3ac0a51f304070002f528b51aac0169be02e8f8df0001c0369b728071e0684a021000a2de83da29a74437a2e72a444151922546040028b55e5c97bb032e85d1c793f6c65d1371810ac1782f9f345c1995c8005165c981974126649dfb37364cf13682a77c1597e2ff666ae9653445c40008328b05aabd2596801aa00e89682ea0fc9a00020c0b48245f318014009925ceb99e10004504ab1912228e6100680020c2e06108a4d20ed5bbbc06a610363443181c81ba2f0a284c048fd43e7ec07bc3738500190e7084f181512a50c064002de1305d66baaf05a0aa2f06e452e301c38e6d810dd800b5722541406c6886303903745e84c38846280640212860320016f0982ea24d5782dc1d17914a8b0e2be0fdb660a4e5000b8f3f606118a6863ae31ce04a07af21430196d80c1d800b57208c738005bc260ba89355e0b70745e452a2d6a2034267c83c122000abf0745e95a412542273180141236607ada42184a0a4e500098c4261f8050005bcb4c951229077ade400273400480af66e23e8722cd03202d5c9f3666bf17f8386081000c2310001384c1751260b4952295161d16a2033f87faf528d7184e8e41f421ee35c605272800402013000b79242d35ba4a9459043b8488a62249065c2f529452ef1d8d32306e8bd3826c6fe2a40e10516820de18460e287c7e8095c602d5c8002ea24c1686e452a29e321f1fadcd188561e8ae4230714740280a0003f48a54560e05a5d83896a2d85b849bfe5a65d1e28311265a8850002a0538a63cf788cfc1e162584adc002de604265deb94,
0x10ca1514aa5603e9b8c9022572c688ebcb09660c3d1051680a895181102001ed07555c260f7a1f1fa0248082c06a7bd539c91723742901200e0441f03d0940780104302aec00007555cb4d4585013024cbaade29eea94a93205c0c5cc1b87000982587a20a2d06881f4dc0140080401e0382c0eb79631c8a84e1fe41c8a03613ce653f1923060895c82a52a4a8c0881000f683aaae0a29592b0d90001d42889952a0092b01d45ca540181e43a01c0a9f70020100780e796001ed07555ca28c18b60e4ea12b8df1649c1360a200a42410b1a37660c6881f4dcbd14f3994fce18f9b335f8bfd5c82a254604408020060790e80702a7dc0080401e039e58007b41d55728a130a544690915c0184180e15a6cc1280861a670c5258460c458000a4e49b50f8fd01206c169b90284208b0184621880293205c3440fa6e5e8a789889b7500080181e43a01c0a9f7002011e5b863e6ccd7e2ff5724ccae0bf3640a895181102c403a8007b41d55728a13053cc187630605c0628c6140cd6000a0000194a00851a6e405b863e66e599afc5feae415295254604408007b41d5572d2796445c0bcb1dc3b1e61b9000f683aaae5a42654ab8252a001572d2514f3de60ec7047381e1623724445f055000f683aaae5a4264babcb06224c139ce078588131d13ce548670401fc1747611117c155e5bca102001ed07555cb49459b9222395a42b90ac1c03b8fe0ceb4c7022e1d8e941302705cc08dc8ee794204003da0eaab96928b2e8f2cc9022016ae41512a302001572d251626181bca0ac02d7e2ff3e6ccc112b90543550f8283a2f0c5136371e0681080055cb49458987b41b91214d60c2201d0494709e96da787860a0e89d020aba8f9bc21026049521f1aa0a9830a015e001572d2516260a73da450f241411e06209c133c302cf10002f729cf68a82f80e8530e83c302c415752c23a01251a2d64f28d84088a46a12c2e800516ab84c302,
0x1c1c738c0a6e03eb7d5f03613ce6800a8620200c048fd43e740058560bc17cf9a2e0ccae5258ab08805c0614523460917b1d786b44828b44e09b1c41ef042e3c0508e05c001ed093576a2cb902dc64a30c510c26ae581f80d236d38108380f0119bf8494709e96dbc602c3793c1d020a2d01738843e3f404ae30161582f05f3e68b8330811e8ae4f79061703099b0106e40014c0080260280a0007b4abc49abb5143b11019d61e5a43b28f24a0ccf085302e031460d8578658ca1856360280a0a74620340008220c2e0518e912c8bc000935140b5c917310238ce726e1dc1d01512a3023b04098a4ac001ed0753de0140082d3286158d85b0b4264cd82c43e3f5b980a0284c5659d64900080187f046d18ddb9e50c0108e87a20a2d0188c81649c13602704c084a40616a629d18b5212c8bc770740544a8c083f5b220d9b372000a600400f08a3b040a56314001ed075574738a78a9144c69a3a3f016a180204c0f44145a3c60acbf17f9f36663d15cb36020dc80029801004c050140001d4372af13024d451721dc05c061462a88392fa402e23fc971373a4890dfbc0528b65a900677e0007109e08ae7c298875ece3db506973c20871a6e12c8bc53a31324e701512a3020003ab0355e261458ec780019cfb760202554a2d9106d483a96b5a0448bf88b5a60b8188931d84445f01d45c09ce703c2c4098e89e72a4338200fe0aab28771ef314001ed0751329581889304e7381e16204c3787611117c0751705530619d698ee106cd808372000a6004013014050c50007b41d44ca8a3de6e40a2ca39eb50fca080ac1c03b8fe1948b8002af1325a8bb174306019d18bc5a8ebd810e1000a518800f01c4b02b01d7961c03b8fe1dc19d698e03068b8f78007b41d55718a02e030a31545e6794cf99c3149611804e1fe4b89ba913545e89995c17e6c90aab106c278298875ece3c3705200400d46bb00480140080401e03898057,
0x13a2001ed0935165cef50293ba1c4a698a31ca500060e05841492889740cd80838a010628762f324a001ed2af126aecb924b1fa02567adb0080189281073e04d3c0560bc17cf9a2e0ccae4eca1f050f0cf7adf01814c43af60727447624b0d2001ed2af126aecb91dd5e605ca31544925792c23025c4dd4b1ac17e6c8000931c0534048da0deb7d0aab16d29702b815004edc0fa6e3022cc4b8494ee9d992ad0080a3c00b6c060ee805ab900087957893576a2f19029bd45d4ee94d448b5038acf012b7c0200624a041cf81306209c133c35a29c13600b1fa87ce81051680b9c41ef0ac1782f9f345c1995c9d91d81a4003da55e24d5d9723ba53125a8001811055a4b45e2b1c7b1d6c68b870000126a2ef51713b2af9c78a60acbf17f8fe682528ecacf4022fcd90601666496823f51e005b6030774000a82af126aed45972c640a6f51dd28e1c5fa2d35a8b7d6687d0940f4619f31fc5282f05f03a3907d01842aac43285702a009db8012aa435c7abe06c279b603052a8c400093576a2f19029bd4774fd0717e8b4d6a2290a05d5681814dc07c5986000024c38a292eab7d4a8053301607585b0b406c002af5164b169ad424414547a88308000a863228e4891423f112d78803367141a4002af0580a8831debd6738c0a6e03e2cc302be0fc0d84f10100602dbd8010223a8078184620247ea1f3a01582f05f3e68b8332b927e8840504929c4d8403c45b64f938bc35a24145a2704d8e20f781a0261d4003da126aed45972c1e628c0a6e03eb7d5f0ec0fc0d84f10100602dbd8010223a8078184620247ea1f3a01582f05f3e68b8332b927e884053c35a24145a2704d8e20f781a026738170007b4abc49abb2e40b4929220e46101882704cdb4808030123f50f9d020a2d1c41ef03402c928630308c4170e91460918206d01a000190e720c2e06103745e1582f05f3e6199b1a2e57262876286008001ed2af126aecb902d,
0x14e8afd45817018a082988706e8bcc31c101aa5d66b6c00602c36b0471c005430044260247ea1f050254df3b052af0cbb2704d89c936a4d0ac1782f9f345c1995c940084630000751b07640007455e24d5d02d51a02545dea29ea64b301200edf10a80450a0030712a3f44882820240040d4bb9e0ea5ac6996d25000157afd602ae8ee14f0de5d80b80c28c5510725f480a64af2584604b89b9d24486fd4b9ac17e6c9af3cb0a621d7b38f2eccd844ae624a4e44682524047c5700673eb64e700001003c22b6d000f6957893058629d903d42a5980900759adb004803774971022311fa87c141d13c00041ba2f0161582f05f3e68b8332b9314f0d79b983de0107406d27028c678635ece3c469d92eccd844ae624a4e41292023e2b80339f5b27380000801e115b68007b4abc4982c0dcf2d5184852a1251a2d64f28d91aa5302401d66b6c01200d2e20446202cf000106e8bc2b05e0be7cd170665720bc7ea1f050255e1bba0001d157893c6477558ab55725c1468090dc53dcc00206023ccf0155620031928d5a6b5028122402b356687d42c32c9084f000abdfe96a2d85b8bb632562ae546bf45a614101a0459a1f4f000127028d7b03745e1281e823496d110d95625e5f47b0d64b4581023c35a29c13623f06209c1336c01200c023ba016158179d93e68b83305e0beae5c79ce2eccd84488d04a0209011f15cb64678631d01b57300024a4e40339f01e115b6a311fa87ce8105168e20f78007b4abc4982c29853979aa70081b00060e3f4538b924a44c80925acf6ec0bc7ea1f3a04145a388314259179562163592d2f3280495e19ef6bc0b8e700800cefc760001c427853a31020e7c4124b000f6957893576db4298875be0317b0393a2b44828b44e09b1c41ef000f684994e5177a837b5e062810b00277107bc1318a000f684994e5165cef50293bac1038af301a70ce100020c4107f39459e0bcaa90d0723f50f828,
0x14dc07c760007b4abc499755a861002a6863a03c22b6d0ae1940a80251e149ca0016de045c780a11cb8cc51446d810dd800b572001ed2af1265d56a2de1d86d54780104835c8080300803c228ec0340e1619970c8185b680b0ac1782f9f30cc500190e73141a57b184426d8d172b9000f695789351a51126bc13a04145a38843e3f4049ef000f684982d51a531589755aa3b11c9970c26e509b5212c8bd6c8ec14e8c42b1440260280a05e0be7cd170661e8ae4c50007b4abc49a8d514610b6b1b014051e09284e49b5e324d3a04145a38843e3f404ae3016ae4f782169c001ed093c1c0b546a8a2ea5100bae8478510919840a621c003da55e24d46809426935e09d020a2d1c421f1fa024808030166d41c2c30c80906b9ef03484cf880150c010078454fc0d84f04e1fe1582f05f3e6198a004231865c30b6d1b0629b1a2e572001ed2af126a3404a8b308934c237102401cb2aa36cc00c05ab92cc01400a86022629451ef000f695789351aac5459750a04a10012236a934c51846e204803a74330194dab6900602d5c9f00227bc003da55e24d46ab15165d428200244495450050c431c8a907228e640012c254024baa4c5aeb6c289f11fa0248080300802cc221f3a04145a38864aa282b05e0be7cd17066572500ec9f107eb642118c1b05a000013786d794c9ef6da628003da55e24d468095177a8282131fa02509a1f3f6a55172b90001d157893c1c0b546c5e5165d6f50714068a54523f0081f018827784099928007b4abc49a8b29c80c9122830873055a8a02e0314105310e7a0913526f0041b6b9f6020354baa359a9c136031308144808030123f50f8460f00e1618000d8a180200b0ac1782f9f30cc500c836345cae413b883de098003da127838168fe51a024ee24abd4538388504047c4028010d47c4da800c644a8911fb546014008482ccec80183d0018c8952d30a0488fe1ff4e804803a53546b80f8215,
0x168209dc40260961306206f45cf0d2b074584b28003da55e5d14589914c1597e2ff3e63f8a50a60005c8ba28d7e8248368e8780019cfa9444404085b3a13e000179b1054b6441092690ae9170ca308001ed2af2e658c190e75860fc1c00055e419581d65160b44f871314604953ba3209c0948961d25a46004408c87c6abc32505b58da72464dcd2683132e27cb1817018a31850335800280a0d836a09dc41ef04c084a42c30c8185a42ba0700bcd882a45c328c2336020dc800298010208003da55e5cd45092124c25a62ed4505c4c5a582bc80952abd5d66987116117e6b100bc30504790f8d50001d0b989505a6e08280536451ccb8021420c1329ca568da12d2d5054ef4c208a184658101fc2ae438779443202ddb7804484618300b32f87a4881e82d63a4b48c008805c0628c6140cc0a2c0200361e19282da93400074c1cc094502d57041546b0152e7e97ead429e628ab90e68c008342fa15e149ca0010080030728a254414eea97568b796cad22445100101b6e8dac2939402abe800b6c0860031928a254a354ba953f4b516f2dd5a62dd1d3bf1c4278388ed12a140442bb4e49b5269d020a2d1c421f1fa0bc1c1b532e190f78212901846318a774e780784512c8bc53a311eadb42b0b70bc17cf9a2e0ccae47600a11c510003da55e24cc20f43b2ae400093bd45c47635300029da908212c1903080055efe5feaba05a410b98c636a65c320616da5101c1b43083b0c50007b4abc4997516e0348d8b718c000830fe518e24da87808cdfc24a384f4b6de30161bc9e0e81051685d9c421f1fa024f78007b424c169755aaa29589b41da1c44aa1f1fa025e324d00024c169755aaa295894f2eca55e19764e09b13926d49aa8805ab963a740828b471087c7e8093087bc10b8f014238a204231865c190e70c8185b698a000f69578932eaa2c76389368c75c780a11cb8c05ab9288628828b417e6c93826c4b08c0f7981,
0x1062320589122fe22d6982771009825a1318844444bc34ac1d15b8980785882a9b4474001ed2af1329304c3bd6caadd610740546108c105016070adbc318813126049468b593ca363de8d4da0007b4abca7a3a6eedc10aab1314f1d708180846301902177cf20618050ae1940a80251e149ca001478dbc4fad94440400000873e65cf9b335f8bfdbab6c0126c4150030081d5d82fb4fc22488850110f0d1d18436884c17049468b593ca363de8d4003da55e53d7ba4c1c881199aa15fe3e80c21559ae38008650ae05573af671e0283f36c0126c415003022ec17da7e000abc491755165d84c2d37fa4a958a964789d15381200eb352e2041d01b4678635cc0c89c80671e739b52d7714cd9478016d80c0002afc64a2d5d02a20c778133862ecb4cb516c2dcfd1fead43f40b11106d1d0f000339f06465d1104540e5812d2d513e0004a82843e35415089222310262d90ea001578922eaa2ca7aba0e28e85f01d45c1540017599626444ba011200157e0e70e65d4000c0a621c562f6000a2d4bdea51a62839aa04e47ccaf98a3024a98d9b5290b0c3206105c0e1d82fb4fc5743927312a0a1e18880a0934e838843e354f79fc4b4b5482918016b8d9b0106e40014c0080260280a0093620a8cb984368001ed2af51484d0329d4fa0300d34e042581e19ef02c378003da514c117b94d3f801400b6f66c041b900053002016b4e0420c4640b12245fc45ad304ee201305b0b4264200fe148340010d90061fc11a4b0260280a3210221306216368853c3c91117cf0d2b07456e2601e1620aa075171b4000f6957a8a13265d1019d61e37c588840ec294488415a80ccf085302ea313e80c014af00a34e0420c5a0827710098260c40de8b9e19ef0e8b08c18675a6298c216332e001ed2af2e86d14ea4c6740a93e80c014051b18565f8bfcf9b33000248b9174514260530565f8bfcf9b332c6ef8150a6308001ed2af2e8a2ccb831,
0x10acbf17f9f3666d8cfa04b5ec0681c9d1000f694594d2e88e8c5a582bc924b8b5741c000a69733ba2541386f5246d1662a16c67d025af60340e4e89b4000f694594d452ac5099431caa84888560e01dc7f06f188f0d2b0742c88b833ad33f2001ed3cf0125d04c9f467eb095b8002e8265811640e8adc4c03c2c4155e19ef18812c888892c8001ed28b29a8a558975368220281055d47cd832a13689e0f78007b4a2ca6a295625d44c16475e4c868b8e0020247ea1f0500014a31000c039d1b015ec98993802006045b88393a230c1f24b026ec14abc33ded78b201a0ba12c1101d6880e95081c000f694594d452ac4ba8985a66d1d1a624961742582203ad101d01c030dd5e19ef05087c6a80276e00546901006024d882a760bed3f00601cebd9b811000a5188013602a857b0393a2068003da51653514ab12ea261698922c8a28b1a3a04204db82a0368f0cf782843e354b22974260681ca733e80a926184000f6957aa120a22028118016000ba8950de8a5692a021a5540339f7140219b0c132e04cdf00055ea2ef528d560a5d1e36f37c0283f2224e8d11478016d800c0c83b0300400000873e65cf9b335f8bfdba8093620a9d82fb4fc001578922e45d54594e1301bd4b28dc1cb6569a29514b80e413a1c83e80287d496ec04b8570ca054013b7002e44180002e58c92528b29cb796a28dc1cb6569850964b755da745c0e3ce413a1c83e80c0050fa92c0980a0fcaf81b16117e6b100b4412e15c32815004a3ddb8014e858d098ed076dd5b823f06209c133c30509cdb600936200c08bb05f69f80591820a7411d38843e3541524c3087bcda0007b4abca61f46ee629e38183e8f21b6003046b846690f478dbc4324b6881e04fad908463111011000021cf9f3666a857f809362ec17da7e77c0a81919701e114002af1245c8baa8b29c2625414c5a72c9fead95749d01891e04ee20f78263a284d1d0007b4abde8273,
0x11f21644983a0380895c80055ca2d14ad329c928388932467441f01e00400c0a85449603c0718f3dabd48e00055cb4d1314e4945c8918501260c449827710098c205d100f0cf78880a093082aea3e6a84003da516261691b44924c452341142c851fbc200803c071b43a28e8c22a1000f6945a28498e55e502e7920016928b55cf69140983a2019d18bc5a8ebd810e1000a518800f01c4b02b1d10067b5790700ee3f833ad31c08b8002ae516ec5db1760a0265248022b022d698d00785880004e762ed8280992ea7440900774c008018150a8be5729400d83951a80d0003bc8210374e124a71365b60e84028831e3e42cb3543e0a08f3c33de058499052a2ed8e8a3f7840100780e5426d0003da2988a169a3a7867bc0b09320a2d01411e43e3f41522e03a6c4049010068fde1011368001ed14c450b4cba9d14ea8d56b234062f08130273de001ed14c450518da28d5cedb0049b105400dd82fb4e6bd81c9d10349f9e485d5422d9249b4096e20f7811474001ed28b29a610090074981253ba764de9e16683d0940790985c134008f880106c278270ff51a611518b6784404018110123f50f8287867e16f80c03414c43839000f68a6bd10125d5262285a624d398050ae1940012c254488943ab4260f90980055c535142d344e13501a4c0ca0794900029a89d69a2809b20901a130e8adc4c03c2c4155e1a56188444448007b4f3cba8993680143eb600ae1940f03e49604c2e84b044075a203a038008fa0015ec0e40d21351adb0048fd006065d82950543550f8283a2f0d1d3065426d13c1ef000f694594d452261248dc036e680012c012ac16a1220a27d06e213036e3800bb04e838c1e3440126c409b70076bed3f0186eacdc0caf60727455023a054d782eaa1096068003da516535148980de6d0b08e258a7485f9ac52c4dc97017018518aa1b400c03873042280a518801360214c43bc33de0a10f8d5054ae4112a1,
0x12c824d260007b4a2cb91743fc84c508680004b1691fa2544a0289d902e03174b4b49e89851a8b57e5dd14863586690298875ec6cc568065bad18430fb000d657b86904a02186b1106a4ec288996e8004520d000400c0cad90ea0015728b452be43894f574ae15a2b256cb7c95128098140da0fb10c0480384808e1a8010b5562150579e40b00031928b574b496f9291a27642b2fc5fe7cd99822542344d60007b4a2c4c0931d6160013602f60b946b6c0e21190f8d5006064da3b00c02ccc092a7867bc0b05d54224c82918054ae5260007b4a2c4c3f21a24c868b7400206c010433da003192ba5a8b789104a2505ec090070fa014009c91a22e46e85229a5ec483b00018c96f122250134f682a324ef80028b1305c4d601200e1f402b603922e46e85229a5ec480023580041b09e09c3fd46901006044e8bb052af0cf78160ba4145a18b5426d017093498001ed28b1305c8ba9d943e3f4048460e2001149751261c56a9d100a4c82c0eb18e454839141483440012c516b4d5d2d75b6b78289ac264345ba00104806caf0d751a404018093620a9d82fb4fc1f8052f663acdc0880055ca2c4c2d35745d44918b0fa855d80b91bae500085200410c006325bc4890004a52e140af2130021f5a281e07c92c0780e6880e8011d906c5845f9ac402138c5a582bc80818827710098c20186eaf0cf78790384454690100606526009362ec17d9513681597e2ff3e6ccc112a1230ef8150b43da001ed28b13053849a130021f5b001e07c92c0780e074070011d906c278270ff0308c4048fd0acbf17f9f36666480181951a744729b476024d263c302cf10112a15720a86aa1f3a0415c41ef308001ed28b13053a659ed00ce8d2311675e4c8688dc000a518800f01c644029fe0b03ac2d85a0360015728b5a6b5d6d9225bcb756a0513b27649f80051624cb89923242cc30295000a2d148711265c96f893166180688a432440401819,
0x17b4aedfa14c5f0198fe0d14b4b54e8105230e210f8d5054ae4f78007b45384c3f20be7f068a5a5aa7408291871087c6a82a1fcae4ce82e2c624cf78007b4aed5c05e0380e925aa3044d10ee23a042d38168051b806c0101e43a01c0a9f7002bd14f101006010078c101202dc31f345c345508660bc17c003da29cac1fa3f333a1251c27a5b6744203863e6ccc380775720e8403c302ce0868aa14f0740828b405ce210f8fd054674d89ef000f695dab87ea24cdc81439eb50fc9b445c19da70d140424d698007b4aed5c3f513267452a2033ac3cff0761221056a3c30e859018b410ac804199e10a605d4627d0180295e08e1a26d1170700ee19d69a0804ee212b02605c001ed2bb7ea264b928c4046751007614a244ef1a2118b5187b7e51214c6f8311902c48917f116b4de187456e2601e1620aa09dc425604c001ed14e1320206d8032ea8046f8b1108f0c3a164062d042b0700ee19d69827710958130007b4539fa8992e45c1489743fcd042b3ae0e01dc188277107bc1302105c001ed2bb7eafc8b51722e0a5cda28001802896923158d38dc8142ee094041d434e634068f13666956186319e019d7a94620081b90d100003c752a1000f695dab856258c188c81624499cbc30e8591a234804ee20f7826042d38688c5528c40411632580a9179b153e384170007b4aed5c3f57f05cc498067462f16a3af1ea588708fe0004940780e5424b0ff201126001ed28b1a2014008c759c41d641312b06d12615219c1007f04d122778d108c5a8324999ad2a65f8b7a6b3386bcc02592e4ce19e2a16423440882e062320589122fe22d69bc30e8adc4c05504ee20f78263080751703c2c4364498007b4a2cbaa0100a31d671a136041d641da3124c4ac0722ba6d05d84d1221056a0c9162210999ad2e09acce1af2e6ce0ec801678a85908d10320b818b4104ee20131840381e4378560e01dc7f0675a63811703b4d2f0cf7874,
0x13ee00468b3c6dcc882893b06a478d9aa126613590819000f6838af9452f61e92d25beb716c2d65b4a30a79b400a71cac9ff2625600135c338004006325beb716c050254b549419d148341ba0990004b16f92a5aa4a02599c5cc0014a00f1824d4aa8380da3a09c85e000f695802930818c67bc000c2b54a135040dc86880062203c752a10bc001ed460564ae15891e5000300512d2462b0dc81423c4ccce1841921341896c7107bce582169c344003da28cf61ea3d27aca34b182511ad38901875cca51c916300c081b90d1000a851f0085b203c6085e000f6946ab4570ac0c202501003c6090d3a88a431a4e44c28c9aa5d0da0015728d568ae1580271fe58d61863452a50d2006040dc86880034e5dc1280861ac4550ad901e3a82f0007b4ac95b2b852aac48f1b939eb50fca08000019fa8992e224dc08891a2a8437a2e222001ed0995ee19824a384f487c7eadb3a2101c31f3666bf17fab90742a4403c302ce09c41ef1a2a84828b40546c4003da7ea260171d020a2d01738843e3f415093362198f791e000f695d85e372050e79f93688b833ad369c345010fe1781796a0007b4aec4c8934041985e05e5a824da7184042001ed2bb29a47824a774ec9bce884070c7cd99afc5fe17c1703a5422006f37f3084145a02a3621993c1ef000f695d94d13024cb020653a9f40601a4b4b55e1b70054ea05b3883de26ccd0c5528c417199d00a0b5a702112606d7a29e2020240100303c874038153ee0040200f01c02dc31f31a2a84a52fc5fe17c170fe000f695dbf40ccec14abc302cf11c41ef20a2d1258226880e80e23a4c41780c2310543550f86600400c0f21d00e054fb80100803c0700b70c7cc68aa1294bf17f85f05c3f8003da576fd0a60934c492dd82fb4fc089a203a0381780c3754740a85a1053a0f0c1411e06209dc41ef04c0080181e43a01c0a9f70020100780e016e18f98d15425297e2ff0be0b87f000,
0x1252a34821505a68096e095562098b70a300051c109b9028dac0c3750541881681b0040c00f21d00e5ec2f0275f62d0a8b8320a059c138856e1d1e19ef1660181037252017c070213e63f8130c802a7dc008190cc3455082e000f685189b3344e05180d52017c928203c44185c13900abd14f2092f63201681b308a753e80c014051a708d04a0209011f15cb640780e0bc3f81300206009c0f21d00e054fb80103219868aa105c001ed02904281c7bb1901003c072c13f417cb025a5aa7403c81c71087c6a82a7507cc4d8f21801100b80c518c2819814580090310fe04c7bc10b4e05a06c0103004e0790e807032199508151b634417112000f6838827166a54150fe254604598601240bcd98ad1b806c0103003c874038055e8a781317b0bc09c640153ee0040c8661a2a84170007b41c4139282240bc42a516d88796c80f01c178533a85427cc4d9317224041802705c3447f026000f68918c8040dc868a945b21780680001e039509c33844bc003da72817c028b67840b5a70210360080f21d00e054fb801140bd14f10106009dc31f3498a84a52fc5fe17d1b0494ee9d96da784740b8f78fe04c001ed2280cc124a71365b61401d0a9100f0cf781679834482aea3e63f8132a1000f696902e100141db00401e0385f3c302ce09c41ef20aba8f9a1a1a20247f026542001ed2d504e478d9b1459232cad0853520b4b18c8122778d10b12245fcd69532fc6bcc02597867bc3a2b7130154010031f62182f01200e1acce83c2c42316a08b5a63659e2a16dc5c99c3220805bd35b210220751702e39e001ed3f504c42410a2c00400c7d886496d00c09db33a1a0fb801678c840200f01ca842893b0720c413b8804c6d00e0790cc0ed348732be1c8ae9da312684d816368224420ad4162210d69704d66bcb9b38176f0cf78742c8ca93f8560e01dc33ad31ea178b1093028344170007b4fd4ba1cf10ad241681200e1acce868,
0x14e09b04d05c1748b04308a1460031912951aed8a620309a5d449aba1240c4109421545046603b76c0103e0ce1aaf0c0b3c41748b0431052300a4c092a054229a42ba5720882b2fc5fe7cd998a30002615717076c5310184d5aa5d02f86d648038179b1054b98c3b481caae5c30566182f97515e15c09801a1d00e36c3ea150d423486825010849088f704ea5010372000248e48041481b82d05b0b8c400982469c17d7e2ff3e6ccdb1800130ab81392951aa28332b970cd20728566182f9750fc1501997e2ff3e6ccc0009855c09cfd17075aa294bbb7406b4a35c610962b8152b970c6c4178560bc49827b2408a1b4068005281f0a586120c2e0c3afc5fe7cd99b633660004c2ae04eeb5452035a51ae3084b574198152b90166c404800130b496a9750bc0c4108341740ac1621f1aa8150005e3ae7ad2d2d5786059e61055d47cc149812540a95c80b1142a07e15e6189f81300343a36c3e8a40dc0480384808e1a8088661460004c2ae2525c1452970a08015e892062084780da2fa86d1b800c644a55eae029c531138746740a95cb862161597e2ff3e6ccc0009855c5c1452bd2e81999d02a57202c7b1882bcc3000098c64a5c91050400b49264917725d42f00203c0540004e515209d51220a04a969826786c005f96106c45177bb51a41b93923203045c4ba4b63e43c5abb40bcd392d026700dac180f90b86e50f8d54e04a41b8565f8bfd99b63216ce9a10f7632021609fa04ea51880206e400009ad53b81a06d8291466049502a7507cc4d8f21801100b80c518c281981458009031000130ab81392951aa282885f062084780da0380e80202e436334ed86c01e1149906e11428c002ae252a5ca82d3404a6582070560af4b924a57417969206786288002996081c25aa2429a0b96792f0004188239404e88d392320302490f894062084780da0380e9258130481a8179b13ba354501ab114ebcca9a414600157027,
0x10d4010078c100026157129518ac0a71200b077075800252b4d0185123e0e8400de6fe9e125813034ec0ee0581d6008218520dc3cc5180055c4a4a70742e4bdd252d3094b78a691e0882ace60d35beb453826c63ae09c401620a2d1e1829146001570e05185383a0936044486183e02401c240470d4140af06022e1251c27a43e3556d83a1109e1e22b100804c2c85871e0903131d704e200b1052240b5e18291466049502a000261571295185383a0921a20790e8073ee005a2802036024d88d12540888c02a006a342caea3e61a8020130480004c2ae252eb0494ca224ef8530565f8bfcf9b330542d00009855d35a651722e8345df21a62af08108565f62e851b4f2a2ba97e2ff3e6ccc111180542d08291200026157129518ac0a707515c3f41534f0128682c0685621640d86b0241210f82c0721985702d0f4b700386a08e010078c11a20004c2ae252a315814e0eabdc8900b0382a4c98040f8289c31f309619999afc5feae41534f15c0b43d08500026157129518ac0a70755ee80c68822572159a3afc5fe7cd998ec054c55e1021692cf82406b70011d6c024000261571297585383abce9085445702a634d3c000985185383a94c2a0199caa2a4205014a310602bd98b0e55720882b2fc5feccdb1bc3110141db0b30b83cc09007562120238ba1a0424c50be20aba8f9829794a342a0580d4010098240cc28c57000130ab81392951a320188210680ac163c302cf10491055d47cc279260bc87c6a82a57202c0009855ceb4a6203096b48a80702ea2cde182c06a0582e80055cbdc382b05f053c490310420d01582c786b440014c2a0bdc382f85fa5382f93725c05c0628201ad60298875226a8bd2c561c09404210454e49d7800528c04321a8124c401b09e5ce4c02fb632123ccc50a302401d588540b01202386a1341700106200601009af60cc0900009855c09c94a8d0942b8188211e0368e8bc3634b44828b4,
0x1560774fd93f02401c1f2cd07a1280f0023e80040a8c811e2801800055c4a15828d012b516992214c1597e2ff3e6cccd60a6000260ba0922e43b0530ec27e6b02b139264ebc002946201d4611a85f8bfcf9b331ca22851800130ab81394f294014008dc0b61680d8023daa35b600936200c08bb05f69f9503c305228cc092a0928d16b27946c0b01aa1f1aa0a8a52350002615712829eac0ba9391b82b847805002bd14f12f20200c08939016ae40009855c4a0a7ab02ea24ca5049468b593c9d11244145a2360580d50f8fd0128d4002ae29eac0ba8935aa4e4028011b816c2d01b1a20dd1781846223c0890106002d5c80055c4a158175126a2d6a12f36ca8c006322447ec47805002a9d6f31715611182a172481d94000c158e3c6bb1d33c23c090071400f81e84a03c3200103051a001571285a6b656ea8b5a8488281fa1a2014fe9300ae194002ae250489d58c878696c8722b48a2ac222800182b1788020062fcd92704d8961180160ba4145a0293029b97393003e5786183e024ac42c82d09011c688580dce840386a00804dc78240c4c742b2fc5fe7cd998e511428c900ad366320d612f000261570272524c8152b90447b071800130ab95d9731caae4113483be22851ab7794159860be5d43f0010af3c8bf17f9f36666b00009855cac0a7a8b756ede478505a43447b1885b43dd8c80804ea51880206e40010029d4fa030010031202a0090070d61a06d84808ec305f33a054ae4058d111428c72aea3e62b8350040260901692015a6cc64000130ab8139295144bc53348572e18f9b335f8bfc0009855caed4524a2e834424a345ac9e4e889220a2d11b02c06a87c7e82a3620250d01b00400c0f21d00e7dc008040eaa342ca35000261571fa758ac0a7a8a5a62b9b00db03c0f8d488500447d2583a100f11e1ad14e09b1c411e20a3945a01f4dc6048900c006a342c82d0161597e2ff3e6ccc112b91d834457024,
0x151624d698752f25b805ab93f0610978ad3664903b2253a62ac222800182b1c786963a5e4002ae04e4a0a717551624cee9870929dd3b2db3a2488f43c31a67313826c4f05fc002ae29c5d449ad5520a515a0743080c4109493d095d3826c4067a5988494709e90f8fd012b6ce883a1009c936bc302cf11c41051680015714e2ea24d6aa905281d0a617f4dc60414bc35a24145a2704d8e20b701f2f68a9080151904040181123a3ccc506914602d5c80055c09c9414e2eaa2c499dd51a5e424a384f4b6ce883a100f102fa7b71087c7e80920a2d05f9b24e09b0b700b5720015714e2ea24d4694c5aa4743d11d6344145a00029c24d6994c0ea5b82b022324e18f9b335f8bfd5c96e000261570272e82f97306d648434179b130e235a71636320207b827216ce815140528c401037217c0000780e1ca3b00009855c09cba0922dc9f40629d0142380028a530a30b18426a20c8c812501e038b1800130ab813974124a2c5f0be0084c98002f3622fcb08e25886fd7300001e038c388d1caa684e27246429d302502481d8cd82c69e2990f8d53024a8829180449c09489644a74c558445000305631d294628b70692803b015000130ab813974124a2c8216333a2e851b23784cf8006322505d26628c5fa1d4a88505b8b545f05f36ee20148a30005397c3025eea5d482fd0e8299e238802cf0cb190526c5380e3b600804c670d517c3cc53132294460110ec27eb30d62f671e1a4148a33024a815000130ab813974124a2ceea962dc4743d031042508a080029cbdca6220444b4c3a96302401c4282f3622f43f9212f26a57f2fd05887c011d9002cf099316294ae8763c3110141db0a015e3386a82a20aba8f982979428c0009855c09cba0925167e94694c5aab485f0880a0415e1b1576c280180be2c6084148a33024a8002ae250538ba09556132cfd28d012b505336c060298002ae250ac0fd28d012b516996310a945bd000,
0x11ee3700d80632203897800130ab8ba92824414495ad423446983a702520ddb83c305228cc092a0018c8ba950256255fe2d80e848c248aa65e4f1392325b6dd40c26212e335a711778675421025550835063100f86cc148a33024a80009855c5d42892b4071784aab1576ae6308f15000300512d2462b1a71b9028e8cbb825010750c680d1e2aacd39b334ab0c0006319e494078ea000ab816029562ae07b80d1e251d2f2f02280d84f06319e9880c231000418ba85125680c820291262f86e3af2f6a554a310040dc80000f01c06ce8bc34a4ca5590727507cd941a109c3fc5481c2345280b3827004145a005264bd14f3994fc0080181e43a01c0a9f7002044b700b5723dc5f000130ab81392f062085d53a916c0031914e2a04ad1411a1b8ebcbd800528c400780e5c606c011ed51aec00f9ec00a004992f453c5b880803022024d882a2342f80009855c09c490f700acf19093248e7189d0184649c84e39b394620010683ee005b12da00e280578f7632021029eb4b4b54188210680ac1621f1aa5145d01f3d828c82aea3e652813a94620081b916e00003c070f66740a85f000130ab8138925a4468188210680ac1621f1aa12c3d145054468990ba6189f85f0a320aba8f992f2940004c2ae04ea2cb70494709e90f8d55b6a801d0884f0f100b3c305228cc092a000ab8a717512a541692f70e8514028011b8ebc0029462003c070c235062c2d85a036008f6a8d6d8024d882a006045d82fb2344c8a527e17c0004c2ae04ea2d6992f04a020c3a0d4182b497950324c400780e000ab81392829c5d5458932345fc558442481d80b80c014238a291a304c748e96e016ae4002ae29c5d545893298b54a826041e09404187554894c2310026540f49cd2481d93926d0929dd3b26f3a2f0c699cc1561114000c158c753826c25e2b4d998a1e628c0d2782f202d5c80055c09c9414e2eaa2c4994d3241e82596e20a2d00014e,
0x1186000273aa0a12096992b02401c3e9192ce4ac006320a07e8958a374828c0014f0128a54bb025b6b6557ad35ae1bc10b150420016a14e12a1d5149234ea08400228298888a42204481d0a511a74428c002f7604b495d87452e45cdd021001839d612b290529e88517baee0799ea146001818750520a4518006041c478917146001814b30de2e85d0a3000b78a888a11428c002ba29e374798a3000a58a6831062084001482a0538a514c17c0480387d17c464b392b23423c08800130ab8ba9282443700680070ad618880f084398a3a5e2665705f96106cb1d773b31922c93812906e98ccc8050027189d0184649c9dc0f700c0389789243e3544bb9520420de18160ba3445d0dd20aba8f9815190008019ed022bed3f0291466049502a1e22f86e000130ab8ba9282444a88d0310420d01582c43e3542587a28a0015717512a541692f751653868abb02c1749c800130ab8ba9285f0bdd80ab929e0987b83509a0c4108341740adcd89c4e48c80c0d15f69f87b33a2ac09d4a31000c081b900001e0389782c43e355e1816798415751f304c00d0e807022320148a33024a8150f117c3700009855c5d494122254a286e90f69c58d6d0fc1ba048039d731091cb30050027189d2161f4009331ed76000319128244140952de5c0a295eadd1a20790e8071a20dd17818462a8c088020600546400b572001571752504882812a5a824c78abb4e49b40b05d1244145a0293029b80f9ed43e3f5d180f00cc057b00e25e474151b10123ccc521d1ae0480383e07a1280f002006054642a302282c5f05e1460004c2ae2ea4a09112a5aa3708a8c700a41c8a37d09c3fc151b101206dba0010223700009855c5d4941220a22f8150be0007d8929ee00c6440712f3620248d000130ab8ba928244144958dc062084dc02b7360b10f8d509a27139232246cf80c262136669d9ac334a3c47302a2f60457d8be0007d8929ee4fc05434130,
0x10224c00712f000261571755a6088a811e044074828b4688d800fa6e3020e81217968a36c9583e0040984900351a0781706a0224c00009855c5d4a70740626288900c5a24145a2704d8e21e18f1000abaf514e51624c3a302074984c092a69cd3c689931242f86d0f0246178a282a57202c82aea3e62298627e0224c00009855c5d4a72d205c1a1588b523e0031912924480c288264f02c86f82e4b4b5478a1b0e878d8c808526d90032e30b04bc7b33a4960980780e43e354c092a4e04a41b89b1e430022017018a318503327ab001206205a06c049b10540e81101d0d0ac40f06b02401c240470d40449834400026157175404249da0dd0018397c302522b617e94f04c87c7e809036aed3926d02c174828b41ee0181037200003c0712f15c0b4dc93d0484208b0184627c400aa74fc0d84f04e1fe1ac2c2b102401c240470d40440f130016ae413000130ab8baa021260e90c8782406e49e8242104580c2313e20053f03613c1387f86b6fe2019eaa70b0ac40900709011c0f1051682f86d0f003802c1d23749603c0706a044ae5a20112600004c2ae2ea8084994e04cd382c0540dc290168592600004c2ae2ea48c0f11d04c4145a2724dae3c6b81207a12818a141d01b41101d19e18c069042060196e8ef000c400780e25e8740381e0a81790f8fd0546c404aa712463c4d059004e653f0030224b46e000130ab8ba9282603e90b9240ec05c061bd378a0c06904206a75891173024a97bb8f1ae0582e8d1114415751f32c6b68ab02700cb7477aa7000c400780e25e678930590bc0542a01200e044492ae55a620e50f66740a87f84e6ba715d80d01480004c2ae2ea48c2592d2ac09d4a3103ae620e50f66740a95c80b00c081b912d0042682c85e25600c088547329f81f0000f803897800130ab8ba923406248490f179413c9305e43e3546882a57202c4530c4fc415751f30002615717575a80d6904b5164b40101e,
0x1000260ba0930740e4160a60be3c4002f75fa539482f852ea30a830203c1251a2d65b6eb08b8bf364961183c31e28d91a8a63024145a2704d81b81d26e1c6e840380403c3884f1711feee90f8fd05edd806a8e6aa74c5584412c8bce0b5a4a04903b2800182b1c786963a17453a31054ce88595604e018c600008450019197020e7c110820acbf17f9f36666b0000982e8a2c3a0264e09b13926d784c2c002af5178c849af82501d4372130a800096128254eac353b6130e34cd2457582fcd9258460298828b44e09b1e1bb905c00c2c023024c803586209011c78981000abcba28bc647e849ab55733594b80991ea4158af82520e80107f6b6000273ab0a120d6902e004990eb09645ec8c6810911417c828b41e29c13603a0060042e0540b013c090070d61897b04808e0b8021814dc38c0f1711fe0c4c527c43e3f417a9739cefc7109e14e8c408000010ee8a003232e208002af5165cc49a8d0ba0084d1267821e82610516800157a8b09c4b049ab9576c0946ab15f08a5d6850245214a783a02a84c5180251e004f686077017db63c161600c2808820a2d1530264e09b13926d1e200157a8bc647e849ab9576c0946ab1298be11492805c6744529a138c8dc033e3360b1c4000c64bf580af84524a0a882602e030a315441c97d2012e26e749121bf7805d40318c0000c8cb84208ae7c298875ece3db5069000abd45e0e3baacd5baba03c628a4061200b740031001ec758080601cbdc7285605cbf17f9f36666b00f12f000261570222ac09d4a310216ce8150ec572e18171f3666bf17f806040dc80000f01c4bc0009855ca280f2002c6e3c1205c1660c4370fc114620eba4a3d69696abc302c17482aea3e63c4c092a1ecce8152b90160081301e006044480a81ba1d04930c4fc08898000130ab8ba82e74603c2689c4e49b4030837860582e9051683c4c0a6e68a36c9583e03e240540dd0e80088f892006a340f06a,
0x15165381082109c3fc1ba2f016ae41b09e0540cc300711da468550cc19a2e98e8c5318000192980100bccb8220260284703517c0adc40340dcf0c410f10002617c297604a30a62bb7a2199cbb94146db1500023c0005b806e060241d0807032ec00009852e1bd5da295bcb5004ab512a0cc0680032c4185c0c266c65dde010000abd4be0e576ac62f02f4d89c017afb11419841b3602065d4c0080262041c83a0440cc3a02b0680b13f06e0002617c2970ea209c68a3186009478016d8024d880312002c8c02a20a1e8260663141d0453a100e045d82fb7380893f06e0002614b8752905295d94c516204e70830200000407517c2297db9c0280281127e0dc068000980ea520a55eb0e8234a5b9607e0340019620c2e06133602065d4c008026628002af52eaed46dea0748e4001cd6a4438ab837252b64720fa030008ec80116c64c918030221fc11ae301292dd83734649c84e39b362d10ed8cd144cd8cba9801003c2298a0342f81583469e2297da7e0dc0a93627005e37411000130a5c3abd15740cc1301a3f037c5903917c0ac0f0340002603abd129cbf41784418005c0628c6140ccd1ac00017a80429051a09978b2378422837000130bf4a881e00400cac0f24900546d826784ceccd9bb17c0ac1a02c1be2c80f28600887c6a9812543753932b4846198d9480c24fd3812912c3a4b48c008805c0628c6140cd6000a028360da9905860001fad9690ae81c02f3620a99b01032ea60040821d80e83a022000260ba06e2ae4387780214200c4d0592884405b80401e89c3017c2781c47689417c80c9438829234c248aa198b6c9112719a2e9e18f1000a28952f8604ae0a730120aa55469dd52e7e95a2fd0e8079d290a2d43784005078aee9cf0f576c0115c1817860a5d581e1ba5a47489643e3f5b999430ac6c828b44e09b045318290319178c2102cd8081975300200980a02808853a310acbf17f9f36663d03a2b9,
0x10fa4685510a198334b506e0002614b8740df2c94590429983a2f3aa79e205e20dd074089bf81620a1980980a0280004c2972a01c037a2451aa283a1054c29e0330130142382f0821020004c2f852ec094604471a0cc11a4b40e815a81fa21655813800064019cfb3a688a8024a774ec9bc4bba100e045b538a010cd8081970262345d3c31e29e09207606e4a415022760bed3627036e2ac222800180685631d4fc1b80009852e1d18128c29aa2c2f01200ea1dc406b09011c4901f3d8061192722507347b33a71c0058e85e50c27c110005b204c0d0970929dd3b26f5400a9908110dc1d0000980e81be5922451853545a94124b641688d0b2268012662f6235d8000c64a516f2dd5a8b816c92a0a0ae9589281244982781200e85d2995742c3e82c805002665319c6274003192943f4b756a2d9254ac49404b11a054350014d004c0508e03e7b173b1d20200c049b1054a180886e0002614628b1240b56987402a1a800a6866c114cbb8a010da8112e763a1980980a11cdb0049b100604419bb05f69f8059180542d082816788e206e8747862087886e0002617c297604a30a60815c6cd808372000a60040220126c4059180542d03700013183a6528a0cc234a5b962360fcda8000700bd9b01032ea6004013014238408820cc088000985f0a5d8128c298aec3a2b60649a19b01032ee280402217ae3419ba100e044373b01561114000c1581d03031d12a0840980a11c1f4248aa198b6c4b8cd174f0c78800130a5c3a3025185315dbd05162055c80b054a80370001301bd14ad20fa3fc2738b0da3a00309f000305cfae70dc8789a04200410c4802304430dc6ba100e0641993f0002614be0e57689914ade516025581dd5a61d07599804428c021ee000260fd2d32560cc3ea8f002db0049b105400dc6823496d205a1df56e25c5d00b75a1b9d0807008ec19683232e08882816788e21e18f10002614b874605838a62bb,
0x120c2e0610520b83e57180500231c8a907228e653f028066ec19b01032ea6004081016ae4270ff0880444103613c0611881f4dc0a8951810421b811000130be14b8614f02f86d0dd1e001024a384f4b6de30780706d4000640c2119e1bab20a2d13826c710000baaf80e8c0c49e0e5140b494a8c5741482939400207d371815c800c0880b5721d0001755f0a5c3a3031264a945050050a744a02840c2f94d8dd5385812d0d61ec994e53c37564145a2704d8e206c00d0009051419f3ca714270ff28e698bd1aa3880d84f0640c22a04801f4dc604010156f201c9580302215005b3602065d4c0080260280a02245cae4001755f01d18189351414091874776efc0017a354710cf9e538a0080938702a0f42503f5b2cd808197714021b53a100ee34958430a81d092076500030561f100201019bb063a6283ea7e0dc0880009852eb4d6badb5bab7b0728b1027209d21302a008218527280040063252eb4d6eade2541414a1220e8014008040660906391520e45050bb00e80004c2975a6b5d6dadec1ca2ef587d776efcbd1aa388e283499f3ca714af00202a0486b83d09419030ba100ee34958430d400402024066ec0e702202000004000130a5d69ad75b6b7b0728bbd61403a12b0d409147822002281e40336d80c1d8000130a5d69ade5177ad6a0456f6004753c111c30424a384f4228828b45b64f938a2101404c01043120e8403bb108a03dd8000c64be14b874126b5d6eadec1e111bd8ea030dd4049b10542d0828167881d40d2210144ac0186a002091c69ee74201c0886e08a03dd80600fa124550cc5b64f84698a0e8e20220cd174f0c410f10002617c297604084bd821098db0049b1006ec196815016460150b420a058408ba200069c50690d40054300439c08808000010f0c7886e0480004c2970e8c0945debc1c234d882a4d89c06996b3e40bc04a8f002e653f12b006e34cc02274201c020dd788e21d8060,
0x109e228220000ea078418be056228220340580c44121f03ccd8081975300200980a028088218290001d54504f66c040cba98010dcc0980a0288c47e8ee0f679ca902a1aa088218290001d5454cd03cdcd9b01032ea6004013014051188fd43e0a00f2704d8c30770160f44145a39c5f62615b86e04410c148000eab7c2209877aadc2a964000c084c84317c5049b14229c681a6bc446a00157af8298541812f75168941c07a0988d81c14f000abd7c14c2a0c097ba8b44889c1fb4d63c4d9e200055ebe0a6150604bdd45a2494e5381c14d1f82e4090073e085419bb00018c96f28d24412d010504000dc090072cc594006323f48082820024e0cd0a85a0b6003191fa244809003ad0421251c27a5b6f041c03152e9edc780a0fc184828b417e6c93826c7380a04502a362025b6043760084370220002617c2de5a60c027a970444982e213002024d882a42aac43285702ab9c500435ece3c1408a0141f830a310300c0370337600004c2f85bcb4c910214440fc0338a66c7c4008a0086bd93f03613c1387f810000021cf997026ccd7e2ff080f0424a384f4b6c1c0314f64145a0bf3649c13639c0428f1c208c0dc0cdd8297044e3c0507e05022830800130be16f2d3244b7418204462ccd7e2ff7085548696d2509c936bc3616229682740ba089a201306e8bc1d8400dc855d82cd0ca15c0a802060edc00819000262f52de5a6a2d469225ba24c149dd452b515d85007e1183c05f46c0017c14c2a0ac43a2f75fa89c1c07837c11824a384f4b6cfd86e31817c18a99184b980001306439c36b045ec9edc780a0fc184828b417e6c93826c61608845000130be16f28b1260b4108494709e96db1a78c0583c046152201e205f062414332704d85d8151b1012b8c3703836a0001f82169c1859b01032ea600401301405011000130be0a82d35140a1cb18e7204309a800c1ca29461d704274c7909b06e8bd54b9607e03400196,
0x14521bd6a94f0580a56e202254488252012501402785c04223dce81f0018c94594c448410ee5ea51a8089120009cbd98e9005bac0400106516ab8eb02d08a018080f71780a9d7b021c202c00294620b28960560700fc218e001207c0060e2e8a2cbb0440ce0880016b0861dc058002de0fc3800b0005b41c04303e0018103746607c0040006c5880f8007fc0c16a01f000ff41533803e001fd8285a607c003f90449ac0f8007ee0607f01f000fd005a2e03e001f980907e124550cc1740a5503c303c3c41c022062184161810124148c02a0160c0142fb0309f83704f0002600f86006002d5c86e174f0c7891a4704293d038062184b534d0444145a1810120a02782c03c0004c0930300c01401f4dc02d5c82a2541b8000989ae024c0a6e03e1143f00a016ae4278091fa1b878bc303c059e202c0ea0680981820a2d0150d543e0004c2f9050468288091fa1b8580aa0563305d2355a24145a2704d80b01402a1aa0d03dbc303c3c4c084443e0004c2f9c1c0607220452e3e81b80276e889cf9973e6ccd7e2ff760b35c79ce0a4040000081020d84f04e1fe0611881f4dca3c1104f002404018040123f405ab90544a837000131337074d7088054352862f611166a8f002404018040123f5c62d120a2d13826c0580a14c81e184b99de01037c6300003232e0897b38f0141f84080b5720d84f04e1fe0611881f4dc0a89506e09e0004c4cdc1d35c1685217c3686e8f0058044370280543540982400026266a005748a0948444dc6042f01e3140680f88106202d5c83613c1387f81846213c3700013024f0714d050f1126b3602065d4c008044a801886102c41433013014051e181e1e26049502a57202c1421f0880b037000130a2827b3602065d4c0080260280a2e30123f405ab905435437022000261454cd088e200f0002a20b16d81e00087c1483f20a460058300dc8d4810be0560d01603110487c6a82a61608821829,
0x15ee055338f300a47c0aaf453c1647c82b0681ed3517d45a8281b2b00a22c1db01d012544828167040b0958033ee0050e8070080f4002f9c1cb4d5706f036f0c0f22d2fa99d0029d0140503120a06c1e40e32a4fe1bd5801b05ad39ca0d260607404b8205807c029f65e8a790f31025600cfb80143a01c02000c1cb4d452ae40405475a1c06e1f8050520a22c001003008568658731a81347b806020ebc6ea9408a001880350f6104150c307c1305f3670588ec2595b7860783c81c6549fc3784403a0240a8005f383969a8b07a048038d707a128958034380dc640240fc0282905116023c020570e6350268f700c041d78dd528114003100980d43d8be6ce0b11d84b2b6104153c303c1e40e06f6549fc2201d0120017ce0e5a6a2d0101516ae745e8421cc8643881f00400c022643ac1c8d70c918a0c8f10dd1080886183e02ae10398d409a3dd8084c63a0d43d8bb0162f9b382c47612cad841054f0c0f0790381bd9527f08807404b8f09c003072d3516b5414dea0a40480386b09011d05b2e002a9c478040aec400060e5a6b7d6aaae5b8a314ba0202a568658731a81347bb015ec0d43d8bb0161041500216ae74191e25582a06e8421cc8d40f80300830c1f04c2b6f0c0f079038ca93f86f17cd9c1623b088074048313140540060e5a6a2d6a829bd4a342711909c0111a8323c4108730520aec40398d409a3dd8084c2b6bd81a87b17602c5f3670588ec1898a0820a9e181e0f207037b2a4fe1100e80900183969a8b5aa0a6f528d4040540121e3565648e0150a8003072d33acb71011230ae01400a8107a7d42504f108089c20731a81347bb015ece4d1b04307e380a1ae203e1041528d546c4c5e84e0088d4191e20843982615b7860783c81c6549fc378be6ce0b11d84403a0241898a00183969a8b5aa0a6f528d4044a8910523804e00680024aa140280138e564011ab766374080c935c1c8ce8190018397e2df,
0x10d0003192d22541440b8170186f4de28401a41081b74002a9c4c85310ebd8a60f8004d7c3f8bd090a50228006200f5908040018396928b55c8916d5ea4045316a8500a4db8090074b8e740fb210018c96928b2088916d5ea4045316a928400120b99b0342110b902800183945871452b6c2381200e1ac240470018c8fd2020a04a41e8160341290c1d80560d01e81b1601ec002f9c1ca2d5706f09c8d48d01e17c0b000220444520a52282981286595a03835c011d915e6700083b13a0dd9e3210320901984d1ee01822b1001cebc6e8002000d45f02b0580d00d04a0a2003072d2516ab837ca97a28a41e8411a81cc2208c0540030728b0de8a5ecadd0667c0090076385690a91c2b20cc006323f48002804d404b700e19c002cf19086b0320086c8560700fc1e83e0862f07b82a1c00240f87f17a0705783b13a0dcd033220a220280421cc018073af1ba0d45f02b0580d00b29408a00188000c1cb4945aae0def4514ad5bd4128c51091a00b44c80216a7902c39d03e000272d25164116fad5448922f514c3b88000e18a0620e40028b7a37a8a68160fe2f5ce8421cc6802801f0047645799c0020ec4e837038bd80b2a7642064420220e6350268f700c039d78dd5281140031006a2f9b382c47610415000c1cb4945aae0def4514ad5bd45dd0114c07a0480386b0c412023800c647e901009252070090070d61202399d0e46b8648c524a375970010320ec4e83771e003071fa5164a81606f452b56f52fc40453d58adc5180587915800400c7d88633a1cc6a0a53721041507235c37c130150182101132e0025e01186c5c476c1d0390f60280a060194e10188be6ce0b02615b476a1802336020dc8002980100f4288b07860783c81c0deca93f98302c07c2181d0120017ce0e5a606d4005310e2b0000e052ea340481576c010a89050381e40a81d0120f5e181e0360017ce0e5a6ab80b38103e1bc049110005d1452ae,
0x1508ef0082972983e00680006465c24104206dd00083d1320080baa764200c3f8bd0ae064238547860782281b000be70728b45280af52d50428f4318cf09a0cc0e0be0560b01a0063180002101073e084d492102401d2e39d06465c240bd0fe680280160f607c010033380041d89d06e0f40baa76420640d8005f383945a294057a96a86f08a12de181e09c0901e99d0780c04602a1160886c81f678c840201b08002c1f045000be70728b55c1213fbb60081100060e5168a0ba03e33a0f01808c05422c110560700fc2c81a0ae11c6b85478607827043280400348e001205d9e32103206c2402407c0017ce0e516ab91484569468c0503e17602dd98dd01c324588840442f9b382c47614d4a045000c400060e516ab8950710a08a49414c5aa80cbb859766039aa0dd346028648b1108088228006200d49d851786078270be6ce0b11d84408002c0d03e000be70728b55c8a56a048644120006325a4b69002d6404b542b9703127682216f0300030728b0e28a56b85402401db73210018c9692da4008096a9fc090018070f709a2442082a75e3741a93b0a22f9b382c47611020054036120058527860782729408a001880005f383945aae4537a81f19d0780c04602a1160882205300c0387304273aa50228006202f41f1a00a01480f817678c840c84b0018396928b55c1c514dea406b542a0020062405419d0321ccaf8410541c8ae8840443e042baf1ba2f9b382c4760000060e2544103885045253101ad525009cbb85300c0387b84d122104153af1ba2f9b382c4761101e0d021262816899060148428f80042d45e83e15e7902c29408a00188000c1cb4945aae0e37a901ad525212c448446100780b11118812c0f800c1ca2c38dea29a1480300e1ee13448841054ebc6e8352761445f3670588ec220400a4680280477860782701754ec840c81b016a50228006200017ce0e516ab914dea404530240b556215035001,
0x101607c001250018380322955c4a8160505aa1bde8a032e8048030f766c041b92980100585d80b196798840731a8104153af10c3ec1d89d06e2147c002006560790120321c8d708404400092800c1c8a49502c0a0b5437a0352aa45ecbd52ee0840a80c014424681b9210798168993380ec4e837004568658731a8134208560700fc218bc1ee019d78dd06a0a84980b03e0001510609c4b00322955c4a816050208b5437bd14065d0a781c33a0f01808c05422c1101c07a0640060e3f401914aae2540b0282d50def450100700c0387b8bc054ebc7a8301c21581c03f0240f40c8a537237c130150180281883917c0ac1600706810c4980b03e00092800c1c7e80322955c4a8160505aa1bde8a022e8070ce83b13a0dc398d40820a8391ae108088006324524a8282d50de4a1ecbd52ee0488e15909e2101101c00400cce0010762741b8731a8134208560700fc218bc1ee018073af1ba000928350540f40c800c1c7e8b822955c4a8160505aa1bde8a022e853c0381200e08c240bd0420f0180d903edb8b90286441000596f0300f81932100806c002f9c1ca2c0b22d2fa828c181f086f0c0f016034a91b0aaf58c09c8000202edbd909ce0200000402e0060643f8230901080d836000be70728b4520c80b0480a4f0c0f0b00a21001900b000be70728b4537a81702103206c118420780c06c816090149e181e05c07c002f9c1ca2d14dea5aa0c8260c40de0245f3670588ec22000c1ca2d578712985d00b24406a2f81582c0680583d8f902e0840c81b0461202103b13a0dc002f9c1ca2d14dea5aa1bc1705805c670008a32f00085787f0018c96928b906b556f85004215c238d70a8f0c0f07b06a0bc3f00a1ba63019197496c840c8ca0125a0e70100000201094f0901400d833000be70728b4528082104c1885d01bbc303c2c028a4b642064650095c460c0f84308002ca78480a006c002f9c1ca2d14a025a80cdc5008,
0x1452ab96a80c15a6cc0383114a2441902400c0387b8851f032cf311c6e8264010af0246743915d108088060732be1041536e3426c0b9828644768c49700301581c03f08624c0581f04a0519e3210d07dc00819066081b90000018396928a452ab96a8712e8054658f700c038569b32b4008d589905a01c188a512210415032048214130040ac0e01f843066081b90001260500581f001839452ae2541416a8714065d16e1fc3fc4a40600c02a6e40500000ca5d4a28d00e0844a807001838b82ae0581c4ba2b129e0900a80c048d38dc814210564011ab1f00b5a486b0018c94512a0a0b556e1fc3fc4a64202633a0f01808c05422c1103e07a0640060e3f401914aae2540b0281725aa1c50102572800542025010c359631164cc416180024a6900300e1ee95159a4b5c43f0878310640982b81b08c1c4d09b02e60a0ed1892e0060010030246743995f0820a83915d1080882b03807e10c4980b03e0f40c800c1c7e80322955c4a8160502e4b5438a022e80f8030101ee328048bc054ebc7a8301c202c001250018394502c2e60cc5f3670588ec0014c29c5dc190be0560b01a000298539e882e01a00092904206dd00089900400c0919d0321ccaf8410541c8aebb31ba038648b11080882b03807e10c7089504201c05800c1c5c114aae2540b0282d50e28089417429e0988e1593da003191285b8b7826812082244268560700fc218bc054000b80712e853d5c80700c0387bbaf10c3ec428f80045607902602a030050310722f81582c04232c0e0030686741d89d06e2301508b04404803814678c84341f70020640d87b528c401037202c000002f9c1c8a5572d50de09c030ea1eeebc6e8350004940060e55c0b1e8ab829e0840a80c048424681b9210798168990045680004e00c1416aadf5b84a64681c00c3dc5e02a75e3d4180e10ac0e01f82114a6e46f82602a030050310722f81582c038038018010320d021893,
0x12a65f82ab302be368162f8122015e181e0182b40300e1ee2141336e2e40a19116f03032c0e00307a6741e0301180a8458220d07dc00b3c64206c2000d00824c0a00b03e028198206e4058000005f3839570124feed82b03807e10c006322e08a0b917401a3dc0300e75e76c4e837528c412a2b31a8294038310720144981401607c198206e4058000490529e0252183b02c0158340f60280f0005f38395706f018688461de0aa1581c03f0820a82181f0005c0b930100a01c0a0160622944884105460c0f84308002c1c82e09831006015276f0c0f0b00a2014002f9c1c8a40503a212340430fb05a6701e03030607c21812002ef19a09900405db7b36020dc80029801000c3f823496c840c84c188f0c0f0211940255a90501853c0a8500360280a016000be7072295aa01406aec1be2c5473563acb2c988722ba210111c130c32cf311c00a0b40383114a2441905b0b41ccaf8410540008312c00c8a41692a0e2539018fe096eb4bb81230610c378091124440f80055ebdc0603a0622187d8020061fc1183d33a2301508b04405db7b21032cd808372000a600403905c03135113686a901b30c30607c2181229e0ec4e83756a054828880a006c3d80a028058002f9c1c8a56a86f0423ec4303a0620e41700a0280080bb6f66c040cba980102bc3f823496c840200c4d48281b14303e003072d2514abd132d50def456fa4a2ee0492196369c0bd6324a5cc001de0351843759b01032ea6004000c1ca2957bd17ba53c06007062294488410541581c03f0860cc1c82e02424c0a01f040dc80b00008002c9dbc303c2c02880c000be70722955c05412035001838b82ae0585d038bd129e04803b4e14a244ef1a217c72cd69532fc0b06ebaf528c40b61af3009642a81f3662b40300e1ee2141336e2e40a19116f03032c0e00333a0f01808c05422c1101504a0519e3210d07dc008190360cc1037202c001e181e04e0017ce0e,
0x8000020080000030607c218040040015780119c100058010aa07c001750040cc103720061581c03f08624c0a0440040100581f000ab8ba000176000058002ee010a9000001334008010040017c8000000080010700615c0881d0125c8140d72de0603e04001660c0700f03e10c1901a0261d40060f0043ec4302f0622f86d24d1e00b19a0020061fc1183d33a0f01808c05422c110d96dec859b0106e40014c008080034020930280580581f014328090090360017ce0e0026cc0383114a1292a989]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨1, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_6_eq : (fun x : Fin 3 → Bool => f_5 (insertBit ⟨1, by omega⟩ true x)) = f_6 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 4 → Bool => f_4 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (14 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_6 : ∀ t : ℕ, HasCircuitSize 3 f_6 t → 6 ≤ t := lower_3
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 4 f_5 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_5 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_6_eq]; exact lower_6)
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 5 f_4 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_5_eq]; exact lower_5)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 5 => (16 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (4 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [f_1_eq]; intro t ht; have := lower_1 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)

end PEqualNP.Outside.V_meta_126315__k10.Helpers

theorem PEqualNP.Outside.V_meta_126315__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708713928067321600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3708713928067321600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126315__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_126315__k10.Helpers.lower_0⟩
