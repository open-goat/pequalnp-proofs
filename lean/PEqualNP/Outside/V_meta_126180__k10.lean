import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126180__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (1089804946106155795 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (933050133 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (32117 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (125 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (14641 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 3 → Bool) : Bool := (57 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [6, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 14]⟩], 15⟩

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
0x137af58e400bd0000000000000002f300000124482b1706a67f8e1fe73c003fcfe9f9ce001fdbcaf17367d1846c449394e0eb6a00000237bc00000000bbc00374ea9f1a754dcc8d800001cb000009ec00002ee1d44049d376349921400002ed0000000235002ec110746996f2606b696eb2d4dc7298c498c65b925444fd8d1fc210008ceea8cae99e80062ce98c5fb69000ba00000000b9c0068d6d9e63062800b980000000b9400689247eae4684005b1c9549c868000b8ee2b84008be780000044000000007e6e000000000c5000000027700000b7d0fb7add7e22e8b400002dc0850e0d9f720e76208816240048c008b16bb6e2bb680000000000001a800344247d8c4b64ab002d8000002a8008a90d00275b5c0000000000000fc002401734038544cf4895008c004d8009d1c700000b5800000009cc00001c6058a90cca83a0690a42c25c001940067c1b7d45123d6a29c8e30c007d0e7234c22312136cb436800b5400716d47cc0071169000004d4004314f620808a5c33640000000002d30027242ed2b4400539f20f4c15a07c3610a0f000b400000000b3c00001c200000b3909298302cc56154474d00061e283f0fb300e6619085340089d33b35077054c614007c6ccb2e719c26f0000052e6e899f03e99e59c009b4000022570000b2ac9529ef599203e4bf2580000000002c800224001bf2c8ce3e0a5140a447e237ba6c6f9326f5bc888cd9ae6a9a6685940099c008859db1e66880002f949182650000052000b1ac5396c43dc4313c000000000000b0e1f000f635d313d6c2b06646718460ec0afebeaf6bc98e1e988009851e3d00059000aeeba3591d02c00002b900106070101eeb8adeb69821d0c8190d4421e8cc0280f018200540402027,
0x1cd8000000000335cd333cc80050f310006813942000006680000330000000029b941300000032400000005e4e2a68000032f000000032ea64f20000022c00000004bca193c0000000000000032d938003c4000007f1bd2e0000066400001b400000001784697722b2ca6089099b31e12d7840000000cade0ca800000a000000466094b0f056c9f9340000000a5d5a0000077c3eca400279981b8ba0a02e9300000000a5a95000000024b07800ca07e135182c0542e57600208504ef000ee190b845c67778af0c4ed2754077727002940029300326000d4a493f771b2565db409da6c4000024aa472500290c909c764e165d16404ec16100924000032392000000000008813063560574f9961dc936c175c88c876207000c71703491c7d00195094664ac0075c00c8400c8246a3f1fc786d6bd749168e455ae4ab1d6b400000000031c00000c6c466b0e09117326e8d75a8c00000000000000000000c69d50e85b6528b819d490d3dc642b64d7255c000028a18914c60ae00000c5f160000090a890000090715c5000002404a592002054f313000005c4008ff1281000000000001237cad0013b2dd9100000c4400c4000a200000000000870680c34f0fc38001680000013089d300000000006400012dd280c0063f0d000008fa87a180080a850023d0030c00000c2f0a00000804760020000284003090000000000c2307003060000000000000000000074453a0d56c163c0000000000c10000030300000000000000000000000001291363b026af017fc00c02ffbf8005553a0023b002fd00000bf2fbbe8001042a2d9544a2f92684534800a08000000000000000000000021892be1aa000000028100000bdef60000000000a0000000001481f8e891001d0,
0x10000000000000000000000000000000000000000000000000000000dae1a00000000000000000000000000000000000000000000000000000000000000000002190000000000000000036a0036900000ad00000000002b300000002b200000ac40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002187b5ec000000000000000003680000000000000000000000000000006edba000000000000000d9c0000000000000000000000000000000066c00000000000000000000000025d000000025c0000096c0000000000000000000000000000000000000000000000000000000000000000000d98000000000000ac181000000000000000000000000000000000003cc00000000000000000001b9000006000000039471eb5fdb8254bd85d0546c000014758e168565a85000965629617e519610021317dea5147300000d96af32c0000364d8f62581e957c00000000000000000000caabaadab361d835fd797dd7400d735b0035a00359d600000357d5800d5754003530000000000000000000095d7c95b52d46ab95654aaaa9aa0591c8791c400002a7d42a6d3c00000000000000104250e42f0bb28d03511b77a2a584aa48465300000000000021083db68395e835e779a0c6d400000000015d5eea3572a2796a194aa001e9f0de9e2c4187920b17a9d0b4d52897a38e0a78f4e9441d0274dd334b00000d2b49d234700000d18140040dd14001741100c0e001e20ec2f00870d134301742a7341d000000000000000033f000000000000000cf80000000000000033d0000000000000000033c000000000000000cec0000000000000033a00000ce73800337,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003720000000000000000000000000000000000000000000000000000000000000000000182dc65f87000000000000000000ad770dbf6edb40000000000000000000000000000000000000db25e86c000000000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x166046589333001838ba3f92e0765899822e201c06a8938e140071e55f6009061b53467e81b879662324cc3336e4a6c5308d184003071747f25c0ecbf362403821045194000831022087595a82d5f60247c19633a76c8f13d006af4002351304d8a92bc0c4404d3000c64b509528b012a414a2d95ba8057d0344667ec001de3b875a362f9028941938530012a03a3d05f2af8049e92881c80012c2547e8fe1fe2501455e8a2208003190094024a55e00557caf55e0001c0dc17900900024c510f92b02f84a9000064f8006325b0b70252010a0b881336362687400006008a58da4471bab84133626243cc00006008a50d94451b6b800925f3c801400aa2542002f528a366a7820ae25c2b80001b8890a740e20a2be5ed4303150aa80a329e53aa7c1c0c96e4a6c0024c2ee8a14e01c010a70afa5550c00126174450895500cb4a2aa95387054ca95a72860001d10fa9f0280e1282964fe2a54cb3715e8dce28f0668325b929b0005dd11a9e0280e1282955e44d52733515e7f4e28f0668325b929b0005dd10a9d5380c542817414264220d1010070006339688710e33255aab155b606bed79b936150c0012729b690a180022b50ad1d430002a6945a32860001cd28079662944030361600a0783344b284c0fb300cea6d9d1775f6871992a053ea794e80803894142b2b6660032ba860f2cc528b5b6b0d59aa3720563c19a21365607d9806750cce8bbafa6660032ba4550a3c411079662945ad3576aad4da937266c07d9806750ace8bbaf96660032ba43656a750e332540a7d4f23d50ca140401c4a00032bcd8536a6d95800652ce99f32b000c999cb3d65600192338678cac0032266eced95800640cd99d32b000c799ab396560018eb3466acac0031a666d31b90004a2cc9a5b720005e598b4a6e40004bb30682dc800520656cdc05804010cc59b29b660d25a032b68acfc3305c6701681d01c4a0d359a3336640033db72,
0x10ae0fceab326763e8308bf50607818a853524a40387c048374220d1001838a6972448a2e6aa909632d25682c8d1191cab86578c54049ee23e3e0cb14b3080c00012c520ad1702d99101355b03402083c8d20e36a8340060e0124155a84105c7dd16a2c3a4099a40aa1c2ce0c7a9d002010059690f2cc4648f0668dc94d8a611a46599896000a30ba1727e824d2f80556cad52f8001c0d8d4e82662cc554e82e5e40040200000c0214c3524e49359a81f6601b99a079662325a6b725361a01402b000a31e83db2e85c9fab4e0280e1281df2446659c85338a1e59882805608878b36000f41ed9742e4fd4b809969a1041715c2f4002f500836437da615c0820b86213a00a0048e00a16c002f50085186c94800569601c1c8d60c266c073490b4091a38020018395e2af5603f88234a00e0e498061306000152af5600a080b4900a980078191e68fc000e0518a5404b4801c9a13380020c3f88239468e1e5988c96e4a6c4114114c2348cb3303e3c19a3300cece84b0002e85c94ccd97e8d180384509c8147a061304000152b056aabc7fb450285f51ba5005a35c65a516807f43eb3f09057c006325aa5d17c24c5fac04a714c2a0d040a1454a0278e1000602880381496800501e83b4a01f48b933000be17eca928ecfc3cb3102a1b99a0803101359d0005aa5b8b81722ec2559f0cb4a289c7298520e530002d2514539e7b3d3924c42f0094449acde1742881c8002ae5a5208fd1fc0a2cf04981c3d0020bc8db3920015714e51692913172402cec0c0131c62ec5d01c3d00030714e494898b9200404cc81a0102d89e0ea9e5416038010f65160030729004e0b0820fe56acac8401d1969445f97d28a5800a25040e18c002f85eea2d0f2d494c8891014e79cc9c0a01d05e941038fa1da001572b05f0bde5314f6245903280701a650fd83501c7957d8024186d4d19fa06e1e5988c96e4a6c9088009ace84b06e66807c78b36,
0x107eb8c4884003c12018a85120d69ab2b51ba11068800c1c535e81729b08914c009528a2e6aa909a32a258cb495a0b1ac00e0042f42109a0be450a50d300e37dabab519a025a384f0965104c07210800c312b60000702b800c1c0254802c3b8ad16eae05b2b52442e33680d0081f95c6908070021ac4c09e000c1c410161dc56209dabb570781ec0f0910800c5428b51ba11068b5856a0030714d2e5361120095212c65a4ad0587715ab5a5f20404186500e1f012315004003072902080b0ee2b5578d60048002927a4c607417c2544db54438d1c330ae0c0cecc70b5001838b94d8012a425a2b529cb656eae057ad5c048002063e07f99d3b2610760030cc2b8006325b2b75702039224a0283540064107f91f00013804a905b213094b4768e59000106208e518a8030bc4e0060ae0c0100ec9ef6aa8704d04e03c12021a051e85b45a1563963708a05f00e0349533b1186384883150a2d58a964304d509016b1f83a0b60dd0883440060e29a5ca6c224530a5145cd55212a258cb495a410161dd6ac024818f81fe674ec91e32a00d8b00012e1882b000c6480d5aadd5b2b52429fa3f84a1aa949136af40012c56ab64ff1fa3f84a028b16012000a489a1360782f1381167a4a914418a2d0ab07246a00c0621c15c180201011d2910a400701a4a99d88c31c24418a8516ac55a398301c0087b3161ba11068800c1c534b94d8448f714a28b9aaa4258cb495a4101645f8d91a2320fe6a8d4d0e11417a5592180701a4a84881e27022c57060676230c7040062a145ab1568e66c07002084374220d1001838a69729b0891ee294517355484b19692b48202c8bf1b2344641fce318b0030bcc580605707e003192b955ead16ead940680026353126071991e8001838b914e4948990133b29434d5e800108260928b40060302b83f0018c95caaf568b756c84c25080d8b0092644582f1e92a43a4a20980e42100180c56c0010e040,
0x15f80387b2432d8521220e80004195aab91fc4114a2900527756d03402083c1c8f541c834041e2000a31581d820a7c8621900140982082e21eb81a598713e1d4bc33800a005a62610167c8f0284534ce45e16707a1489733653c0b05f8b82725dd99a9b000a30a68930eaa0da900b17822cbb1d131c7d8a133a0289415d9545f87d0cc3333a08ec678f166c801419f525ece100b0b5b46659c9625360014614d2e61b84cafd188640050260820b887ae069661c95805002d313080b6ac7c8ef9670daa78160bf1dc0014614d5ecbf1803020e2aec621900140982082e21eb81a59872561a497b3800a005a6261016d58f934e2ce1b41f29e0582fc77064330ccc0a0380f2cc41402b0443c59b01f6601b896849536cd1280530aaa843431d000a30a69742e49c80fa135fa4494db300dccd126a720f2cc4e2828056cd4001742e4fd4b82f854205128088364001ee87496ac114422e5c22d88e04105c56d508040000194b0085203753080557606c078194c2a200028c52c025ab347018159aa89103c12018a850e21e0380432da3145a02a336cec1e1aa1560e46b00e08413822aed0380cd8a80256ad600405850c0494e9181101283389d0f6148450ce0220280281b01e0659b07d0280742a8490fc9404f07f0ea320553480020b1a900b1041e5988c96e42044004d6742599c01f1e0cd19825f5360014614d2e85c9fa31d42caf44209826e1ada3803018ad80005707eae44884003c0c5428901ba11068800c64535120095212c65a4ad05aaf15a2ed012849a38f91a65104c07210800c332b600015d69800c64025482b45bab816ca02572024001435482f84d872006198570ea20272c0c2ed58cae4c61360018c9482dd5c0b65014895a626c4aa52012000db211420003192d92547ed630180262ec5d000c64808ff200256ae58eac66943e85f8a55a67c94426100aae46a8de23a4a00380d048c540108c240cc91d936,
0x1048001462b55780b1caafc01c8787a8d62600e4c102a000a315aaae5600b5600c43200281304105c43d7034b43e1b0618e167001400b4c4c202d331d645493d9c81f6601b8190391eacd08d0e453cb018c2fb0100b078b3609c108228374e4bf00028c29a5d1fcaaf5fa07d9806e0640e46b3345309d0d614701c0099b800c1c5cc4c2af05a3f8801045f60d00820f41c6d506808058bec0028c29a5d1fcaaf058bf00c0135784096e857130211698403ca0700f09d0f60440500503603c0c85225c1203e8912300c5428b5110128a08350485919d0144a02783fb4804c02d0618f53a004e4034020544b88070c2609898683681d4bc33803e3c59b3300dc0c9a280d0100b01ba43668a6c2c01d0aa7c9390710f01c143000518534ba3f955e0b0822fb012898e014b3080c001a440001980063257ab816ea023f47f0251285ba3e46980942451039000258b75011fa3f84a028a446aa5b45a06a68e1882b0430018c95aaaf562025482d95a8b75019e53ca64c91834020544b8a0b26030c70b3803e3c59b33009a0d41231500e034309836740380124406eb681b0005185cdfcaaf0584107f24300a06c07819014044b62431ec0990618f53a0040200b3905c40380d0c266c1a0102ba798f0a6428e001462b555e0b0ec103488104171f73a4a74ad805002d300200b0321e986add61c0014628b00a8302082e3ee8b5161d204cd207424429063d4e80100802ce4034020544b898369282c1d05a000a31579d8560ae4809e501c009061e5001838161041fc7656d00e3cabec0120c36a68cfd2fc68a0341b03225a0dc503360a04659981f5fa14c2ab300fc1254db34000a30a69735f27c8c19712a2038ae834020b68618e1670d20d028a00ecac0880a00a0041601b01e065a900b1160942514106ace80a2834a00cd8a8026947c9a280d06c0c896837140cd82811966607d7e8530aacc03f049536cd00028c29a5cd7c9d8,
0x1474678cc33328c051280532248340fb3061a0c542b0b0aa7507a07b5fa019078332c81142706c0be0440507f6901605e1e40820b8dc17f00a004c00f22466806502c0e21e0382865360014614d05a4107fb0e282128440144a00b43d85225ca6c100295da1605e28610a08c70b380a2058503366740031914d2ea0b55e2b4012a411489361a0512809d1200b42912e66c07d0691257c5bd9829b000f40baab05681d1ea09444ec2c5418d28c3c19a0002eb3304ca0d0289404e890062a141687b0a42280b2720401359d18110a8349a0233e41c03c0710b02f1433365360031914d2ea0b55e2b4570025483d812abf55eac613054874b470061995b0000ae0fd5c800c64ad15c009520b816e92a5b29c80a25013a0b43d85211405828aed05208026b3a062a14d48581781c54007050ccd94d800c64534ba82d578ad15c00952025658a0d062a14488d03524600a25013c1d4643385360010f2204445d55c074448f604abfc3e4bb40e05850c4603fb480ea3206186c0bece04404a0ce2740a01d0aa9401687b022028f204105c6e0bf80500260079123340328070020100b07a8f63564c01c9b52247c82908a5360d426b3a03e7a906b30140cd867b0b4e40014614d2e883c0719b30660800106208e1d070cd0961203eabd3481cc4c1521d2d1c0180c56c0002b83f572070489180fe1d4640c32523a1a43380802202506703c0c54289019e2740a25005a1ec0880a00a0040d80f032d48059105f20404186500e03412315004b000402c06a1359d05211407c780a736a4499a330140c2d9b29b0b00742a9f24e41c43c07050c0014614d2e80b10681f2c46a99806e064cd000173998249589b506804107a0e36a8340060e05841560352016ad535315004020162fc06a1359d2c006e0c83733403e3c59b3302321417eb334e40014614d2e8fe5858050020100d80f0320280896c3aad48059105f2040f08cc1061940387c,
0x104a12833b3a0b00742487e668a6c388780e0a180014d7a0f755c2dc7f8255ab05205a1ec0a01d0aa1243f25004a22c25067114059060150dccd01004d674cd80f92f1a083d9c3305360014614d254ac44929957040d5aa905bac600c013206858498e31762e80063205a4ad2205e2dcd556305c0d400c3305608640474a44000a3158a9957040d5aa905bab51702d92548300480023e3e0cb003418b184c0575a6170331ba372020020ac000a314c903520b756a2e05b24a9012440126f9090a409e12ca2072000a316ead43f4808fe051418a740080431e09805a0c000a300428b3d279d220090004080c013130b4d631ba3727953900e2906b97682009ace97d0150dc604bd80602c2282902d0f60440500503603c0cb360463203a89e0fed200a2500fa2ada503362a0a9070020100c542b180b01c43c07050c1243f334536ce00f9e90aa2f05f81253a0041633041ec380028c29a0b482092012c755b00007ed4c1520e5720702284201c0085e86c001838169041fc025482e05bab65002b95da2f4362ed6940a90701f3d22f19800e0841158e8170aa83c19b150040203fb4817e0494e8110140140082c03603c0cb0e000a30a682d20824804a29630051280ee2a8bf42991241aa6c003d02ea1d1e78993d2024002160bc5b8f49252883143916d1680a90726535c4680180c02e158219011d2cec1d1730642942a97c6e42ac238150dccd0119f20e01e038858178a183fb480020b10780051853416ab10128a55c0955dabb42c28610a08c6407513cce01482009ace8288161141481687b66c07d069120a60505e250630a6d98000c64535e817505aaf0490097b0f3d48229568c746407523008c42aed0b02f1430290401359d30b0f6ce00fafd2a83b94db300018c8a697505aaf0490097b0f3d482295681c58c08a0a42754d8160a2cd8001757a88a438895958c2ccf23a28c661998002eb32c4cafd1dc2fd4f154,
0x127218c0a2500fa2ac2487e5360686300346a0543733402c9949f0300401359d33303ed6c2aa573f82fd3eb3b07437cfa8231f65f1b920f6600014614d254abd588927baf395cab440448a413b95b8d840a2502805517e8532248354d8007a05d653874132d6dad94b0004b095299244ee1b000937c2902784b17c26c0028c2544896a2d90a28d42f2bd0002104c09700615c1f8164ca08c0fb180181acd88dc46a0706a0552dc10d9820f000a30a692a578abd588927baae55a2036be2708694267400c8d80009c5d64804c132c6018a8503c23d078b212009c2908a66c0512802509419d9d05803a1243f3345361c43c07050c000a6bd07baad16e3fc7f02553283150a078480270a42280b3530ac054373360289401284a0cece82c01d0921f99a01f25e3419c3305361c43c07050c0031914d7a05d5578927baae55a20390a8016ea350bc62daaac618a2d01520e0060302b04302a1b8808e96ac0e8b9b183563d81004d0346cc9c8630280742a8490fccd12802509419d9d29b6668d522006072358072652906b98701f25e34107b38660d6845b52016394f4b1d000a30a682d2082495c35e0125944d8f91a600c330306b6000632cc026070dd1b90018389529951440d6ea915c0b4d6ca026ac0245204f09600c1835b000319660130346cc9c8631ca7a5999ba372d582e0e002a1b87302009a0c54281e04e1484501641ecd80a25004a22da900b09419d9d05803a1542487e668a6c388780e0a181d173000a30a692a5620215c1035ba2556c23546a4940020451480a41acc012b30e00002584a94c924244ee1ad818316314b6800408a29011fe9068d401abd0008d4351525681882b0432023a40063229a4a958ab85bab50a806f45089d01b56576740aa88f1e2cd9001ff4028f1159996725180a1752a8bf5280532248340fb306ac15411a0f5360014614d124f75e72b85b8d6818a851226a4ad075190ce00a250,
0x126c1d1aa81c1a81a831056086001462b15a8ad5482d93f4b75019e5006178c580c0ac16c989e96aa830118e167010d63016140cd92200618a2d19d83215012018a850b01c43c07050c30445b52016794be372156d2819b1505483801008058c383eb53028a0d2835b03446599a6541e0014614d05a41186b1d69237c1520e1346b8a400e0043507b1ab000a30169041fcb656ead4406ad1060306c000001a35334910060c659804c0331d6940cd8a82a41c6b8a400e004020160f63568300b0a066c08c70b383d2080a084a04a22da900b3ca05141a506b6ce80a92d092a6d9a30d61c0688cb334ca83c0028c29a0b4822f96a6d4c0e0d42dc15821800518abd58ad95bab515a2b9406c742f1116aab187506b066c54018560860e46b1011d21b05eb564881703100e004020020210841140028c05a4107f2d35b2b754ca8a5c0b5148ab54181b05ea0c6940cd8a82a41c0380100805810822b0e1202743d85225c0c54284757c1542c0710f01c1430231c2ce00a92d092cd01014109409445b521587940a2834a0d6d4db3a02c2819b26548801907800518534169045f2a418680e17a1b0d49180fe1d4bc3380841144809d0f614897336062a142381525a1243e8144a0d6d4db346bc83c52b4a066c541520e0040202ab1d6900494e8110140140082c03603c0c8581781c43c07050cc380028c29a0b4820093cacc8be3720642a17d2443cac3403016140cd82403150a2ac3887850c738118e16700030714d2ea0b55e2af56253849a24012a5145a90950d79a40010581fc4f0752f0ce0f48e50c64e4bbb335360014614d1261bdad80346a0540b08a0a409c4833b0641b86097c6e4cd8060300401346301a3664e43181403a1542487e6689401284a0cece94db3303e4bc683611cab30099e96c0000cd35f6940cd8a82a41c22da900b63a1142124400c038010080582f43635e61cce19820f000a30a682d208249329b3,
0x17708ac4a89b46a001462d45b24a82897100e5c5448000540b1c345e55e7201a1c82a271ccf8003bca2a2fa01068040e415138e67cb880701a185070025800201635339a81c729e94024e4bbb33062a142407d0924b54d8144a0d6c2c28303e8319806e02a83d9a0710f01c1430005185356a9a962c000c6074396370d49180fed203a97868e00c060ae0c01d8398ab40008c70b3858c0585018159a15403020282128440b55f82404e87b0220280280103603c0c85225ccd9a9b15004ad40402c062a142407d0924b42c0710f01c143014178941ada9b67407d063300dc0559a20f000a30a6ad50128040c0135784096e857130b4c006325b2b74fd009520af570202400d48058bc1165d8e8a0221a5099d0144a0aecaa2fd3a0554478f166c800ff8d025ece100a3c4566659c9460a61548920d41ea6c0028c29a265062bb3a0554478f166c800ff8d025ece100a3c4566659c9460285d4729e9234c34aa2fd4a014c2a91241a07d9806e02ac7507b34418a6c0028c29a0b5a983150a120558391eac343e84925a0558ea0f668a6c0a2506b6161418710f01c14300051853416893418178c5abd000b18629251680a9319e9006158218391ea15c1fa0c488170312650aa22da900b234c34780a841ecd1a980051853416ad463a0c54281e12009c2908a0289401284a0cece82c01d0921f99a01f6602800b3365361c43c07050c000a6bd02eaf744c2b45b09940a01d0aa1243f25004a22da900b23412833b3a05a1ec2908a03ecc05001663a9102e0624ca3c0543341c811586a0f66ca6c0028c29a0b56a2b56a60e47a9e558c1703120c580020f10005184a882ad45baad5482d963a2783fa1f0d8d68729e90ea3200a01d0aa1243f3344a009445b520164698684a0cece80fb301c208d07b385360014614d05a2616e26503004c5123520450c0480042e7b0f58083c4b182e062000a30951055a8b650120c1fe47c0185e,
0x15b2899668030c46a55b00000c044050050020b00d80f0327a41004d67407d063300aa15c1fb3b06ebf0478fa0c28380382462a0096003a0f8d4c5fadd2f8dc907800518534282d944caf1050234e48e40880a00a06c078190401359d1810a2994bda1c3e4344220992523a17c8101061940380d048c54012c0414d4c5a858178a183fb480020b0f4add41e0014614d5b22565a227506d1c311a915cd503020058c6049a0231c2ce03fb4800c0440500503603c0c953062a1414a9724044d790010587a56e8144a0d6c2c2830e21e038286040504252bb140cd94db3a41e0014614d0a0b64498555f80dc1a90d08083dac0553a244d790473520c542a650b01c43c07050c4603fb480ea5e19c08813a1ec0880a00a0040d80f0327a56e85225ccd94d814506941adb15004b000402c6a60014614d7f224d822bb62a0096020a5f82405a8005180b256cb444e9940a2834a0d6c0fa0c6609942a8e546a04c0320f39003507002580d4d0081001009445b520420494e8010581295da9b578b340028c29aa296e803018a240002009ace86301a3664e43181403a1243f3344a0a6d99800c64f40babce532aba410700a02553281e04e148450144a009418a8516abf132b15004b000435351022da9021024a740082c094aec2c01d0aa1243f33403e831980a002c83d9b29b0e21e038286000a30a6a8a5b0b34919931ac0d00815d01c0096004209c269179892e45244d97100e0340402c4d6d4d1e1a9000a30a68515b2af0070bd338914f81dc2d493d9c85f228528698231c2ce0b88074d68f00b0a066c00c311a9512001a9021024a74008202823191a81300c72006a0e004b01a9a010200201601a232ccc0fa0c66019d9d20f000a30a6a8a9b2aedab9e143c3d49e1234840014602c56209d35a6b18e8ac18000258a65574825a6b8026a8919a12cb8800518b516cab00a28f1660db000811452ae9068d5b01840004b14c92a,
0x129e1bcba2bc59a0140080403603c0c80a022339a900b1041e5988c9284dc81b88a0a40b46029b66c2044018809ace80028c12a53c379745687903a9181229c80880a488870a70c8578d20f204105c6e0bf805002600791233403283605f01c008040040163d46b130072b3532840568294260490fccd0460cb4a295844a86062a142a899088345050da1663641284a0cece99c29b000a316c85044d2d04a8715ae40d5ca7202ead05284c0921f99a0110140140d80f0322448c14e0ea3215e1291d0d2000b52220be4080830ca01c0682462a0096000800802c460cb4a295844a86414368598d904a12833b3a670a6c0028c5b21404a871452b80ba02c59a1e5988c925ece1b929b1862a840ad73101359d00012a5d14a2b87faaf0070d6260000831041fce2541b15004b001d07c5f8a0c0028c560af15aab401c331230f51ac0e42104e08a001462b0578ad416a83022029390233e4a7c2209929c1b02fa4400c7902082e3705fc028013003c8919a01940100580e0041747a8d62600e507800518b64284b412a1d1122e029eac15e17556899481ab94e40180880a00a06c078190467c94f844132538948e8690004023520164417c810106194038df048c54012c00ba001462d90a12d04a874448b80a7abc2eaad01620f1969452aa5350c000a61462905291285541e1540028c29a829052bc000a30a6ad941e0c54281e4cad4c4e88809419d9d0144a00b43d8110140140082c03603c0c85211407d0633014005907b365361605e1e95ba1c43c07050c0014614d5b0155aa060568800118c80ea2783fb480282f12808809419d4db3858c6041497b50c0180880a00a0041601b01e064f4add2a6a0d6682009ace80fa0c66015507800518534282d94140240010300cd1c0880a00a06c078191f03fca59841d800c311a915c1819d80806a23105120226bc80082c3d2b74be3720401359d01f418cc02aa0f000a30a6850,
0x1579330b914e44c14170ad856add80280100806c07819014044673520162083cb31192dc94d8206e84844508009ace84b06e66807d9812e66c001462e1578262683755680c81b800518af1fa3f92e6dd0149f34b032d288da1663640014c96a1d4a73dc6c65d8963630012d43a86f6e66c84480096a1d437b046c632d28a582fa264a28442c03440014c4512d0a70756c432d288e611212833b3a5365850517d1325142216039c051282d715611c148ed1fa001462d90a0b8158ad45a42557ba296c20600991131815c750ec0061981822b0009c98e800c64b64282995c0809b001802624c718bb174003192022569c95a1e563ad693935f19c0440500520a06c078192061703135e000a316c850448b81243f95a8b7404a00012001222fc5728018eb15004ad40400401647c7c1962960c08f13d00615d6985c0c40440500520a06c07819000a316c8505c0b516e809404d797685f0d8be9222fc5728018e85c0c4d798a80256a0200200b024a740880a00a06c07b4820a0640028c5b2141122e0490b516e8092e0ae5af85f0d8bb40380d048c54011291d05780200b414d6dad01c56a3500880a00a06c079a66904140c8dc000a316c850448b81242d45ba024b82b9406d795a0430ac0fccb11f68e1880880a00a0047101b01e0640028c5b2b5004abc4064a5ad8752b424464023670a6c000954521bcbaadc6a8d1c330ae6a81810031d0018c96c8505c0025482bd5bad69a386615cd50302001225683a8c8154d219c31d02e044050050020100d80f032d48058820f2cc4649426e4a6c1a88110062026b3a59a001462d90a025514ae029e1bcba35858c2e8006325b27ed8ea000b8188f28110140148281b01e0640028c5b2b815aabd012b7558ad43f4c345e86c29c2783a8c8154d2000804670038210451e87517e315004ad42eb520162083cb31192509b929b064ad0f206e6682044018809ace80028c5b225514ae0,
0x1166364128144a018d9e800514c11692f70e85396f03150a95129aa9550a194f8004501d0a7ad901c2f48a04213401c6f93c50600960000c1c0b158ab85683f96c0415bc438001b83650f56a84105c43d702d825ece08705904c2d805005002d3130b0f5aa9399aad9332ce4bf15053c2c0471986661e59890d0503c19a01f6601359d0a066c53c1100051a5c9703f82ed004c40796621a0783344288f4e8a9b03ecc05033629e088c43763ecde54bacd052154460cb4a28286d0b31b20003a2e07b8540ba229518d556d8c211a4659992103e3c59b3300005d0bb28c1285c9fc9880b64c4f4b5563a3145a0502323f4769392eeccc018660ac10db00176a402dafb7806e0781385225cd65b90912b41d4bc0681863859c04822e0512804c14a29c2492d6e82819b2db31020040b3403e5099d3306eca6c000745c05d114976518890a7abc800de4a489b2e2001462b55b2b5028b780d097c3cb310005d0bb28c2d45b0b70932e4b6ca12db674325b929b000c10bba970289414b8770001d1ee4b460ab340280100806c07819014044673520162083cb31192509b93740dccd04505259aa6d9b08110062026b3a0001d170174452a30a7abc12add96ba3c0901f40f09d180ad05284c0921f99a29b4a8a18148144a0dd8000745c05d114a8c29eaf04aafd59a07966827000b80ba22951853d5e0955fa1bdbb00e17a1082285f0d85384f2fc1800b40a25011032d289f3414368598d95108ec0e29f4041294db150040e83e000518af26c174208c057e8745c2a8018a852f6a18afaa008026422000c645d10f2e14992d11d80900040c831dd1f25609a0be12a4000180c03827035b3b0108edbb1b729a0f42908a19c0440500503603c0cb362f6a18730cb4a23044484a0ce8282a04603a1243f3341b027c3a8c8154d20008b06a402c4104d674ce14d800518af04a9712e41d5bb8031c04543a09c0d6cec1d07c354ad00028c,
0x100087ca78580b0a180007429a8943887150c0011194d0f01e1430004425343807050c0010f94d54ca994300043e52d9634f50c0003a149442a9552a8600087ca4942284ce80040013219c33b3a0002566c84d09ace800095802504a0b3a00136449c013326659c8007fe26583b2f6720004abfe9aca694d33900135849a4f49ece4003fe1264bc97b38000ff44c8c8190ce0000957f9350bc1786700026a0931c23859c0007f824d4ca9966e001fd89960ccb99b80012afea6930265acdc004d2126a614c337000fe8498f11e2cd8003f913222845336000fe04acd025c4b99b0009a024c500a066c001fc09349c9399a8007ee26542b2c66a0026709349a9359a8007ec24c780f0668001fa0990fc1f99a00012b3343706e6680004abf525a4b59a000126fd666998330ccc003f31326ccd9b33000255f94ca2ee5dd9980099424c8c919666001f90930941294d8009b0c14e89d1536001824d9508a114d80060535c3a875536001804d54d4c1d4d8009a4bfd28b065360017f4d33a07414d8005fb340290525360017e4d14a0c094d8005f533c24849536002662f92244494d8005f1334aa154536002652f72724e54d8005ed32c1883150a00111220448879142260f21e5988002ec5b0b51702e45b8ba0cb1969440014828c528a715029807c0fb300002484a098028051280000e81b83826801c3906b130072294260490fccd027045180274038240ca2301284a0cece94d8144a009c0f2d90000a8832918dae54ba8955b0bf43a14f4ce9a9a901253a0040700201001010a684ce5900028a728d6488352024a7400834020020020214667ec418005151b19e9a22e401c0693c5060d00815d5b479807002580108272071280bc1e0cb4a2420b385403a4241d83d00183948ad45f0bf43ab0f344a31abac000e37c4d000c1ca44162b1568e35038cb4a25ed4303150a3f4fe2071321104429f116d480929d002010108da,
0x1452cc40f0274d00943c8780e01c5530b551022c002995b0c117e87457a5359801e04e9a0261330f2264222881b26a14f8ab67e00146ad85f0c117e87456251ca101e04e9a012879132a949394216aa2059800532b61822fd0e8af4a48c92743107204504c468648336b20842c90e000a35451b55c05c1242d85f0c117e87429cad416a9b5364cc59278000a354cad85a8be1822fd0e85395a2ef03e2cc128d713a9a01381e2f6bbc002d8608bf43a14e568a64a314c5369543c89908849c4429f03e2cc6d0254d0a6c002995b0c117e87429cad0a314c450bbc93a881661e46eaa503e35cf882d53e24013800532b61822fd0e85395a1462988a037a9b1b2a202201f08c150840700f2374d411753e078480274d01300028d5b0b517c3045fa1d0a72b47a29e1192792fe328fd2404ee0982c90e00a5e8ad81253a00402021000a35451b55c05c1242d85f0c117e87429caf0169041923654404403e1186b9f10e01e46e9a853e078138ab22e9a0260c9488170702ee16c0289d8f300ad30078d204c1656a82e53ca6da901253a00402021072a0c66246000a35452975c05c1242d85f0c117e87429caf0169041fc7e8073644f0689571fa3140008329152a0b4820fe3babb83c8dd08849c4429f03c2745587d4d00b4002995b0be1822fd0e8ac5ea29b006af5772ef0d425cd28301d8444af1275109740f0274d00945981f26635cf88b24560002e0e06a40494e8010080840028d514a5d70170490b61822fd0e8538951047a0771ea8c9192dc94d8001305dd56aad6e400126977558ab1b90004965dd55aab6e40012497765ed75b90001305d52697c2f8dc80024b2eaa19ae372000924baa564aca1800074452544bd97b50c001139514aa9554300044a5459735150c0011195165ad4143000442545552aa50c0010f9514a8951430000e853d13a534a6a180022529eaa554a8600088ca7aa8550a180022129ea9d53a86,
0x146a01c4d331292cc0f81dc2d44bc049651366fcd810c1e288d241c61e01c98e8030cca2400352024a74008040423191a81300c72006a0e58078562201248cf40d04a0284b40a88a000a2948a952e4b81fc82c71ab656a97566e81c6684b29226c81a726680700060e532a45702bd058e356cad466c01cb91a20685756d1e601c108a489b278a0c270cd09640d393340b8199a933e02c32d568802822587392d028cc05b00a390035070cc5808049233d3e20209d8f300ad30078d204c0494e8010b2b541729e00808419b591144840028d5145c9703f957ae319a8ec0c0d8001b3363a1881822b00000319299522b815ead45b24a99a0092ca13c258be1361c80012c522b516c9fa2541459980929434c11a992ca26cdf9b02183c511a4838c3c03931d02c00d448006a40494e801008084632350261703301a196ab44508d1845a425121000a29489725c0fe5572b9126cc05e91400e5cd9800e004b002104e0018394a82c718ae0f880e198b005e99c48a17c8a00701acc40413b1e6014bd15b07842c95869190710ef92260e0cdac8c159a07c8483b21456454b062f659c9d0c404c0494e8010080842c90e0da0f93403855a1dc14a9c558a5cf880051aa28da9725c0fe14600e004b007b19c51c8c42f9ad4600d0081a245e6254633000183948a95568ae15d02c04ecc4c51ad17a0d00815d5b47980700258010827000c1ca555c02c04ee319804e40eb600060e522ad15c02c562a6c03a9b3fcbbc12065192d48e884d4ce0346633d6b223c6594f044c3c0413a1880980929d0020101085921ccf8408e725a4483725025c0512706731000146a8a36a5c9703f82ec7c40f0274d013099b3353ea206cb34000a656c2f8608bf43a14e57a324f882d4d02200f8da510ccd4fb31192cc0002995b0c117e87429caf4a33340f22642212716a0014ca1e57a8a25a33313a35c0f97b4d009c0f0005b0c117e87429c520a6146,
0x14d07849d8f300ad30078d204c0494e8010b2b541729e0080842600051aa29241705a6bdd809043b8800942f829cf453201f08c3602a18617061c4f80052ab4d7bb0129cf443a9e1012000989bc18eb300981c3746e4f0a6428e001452d325413481a0251e0617506b13862c928c52da3180028a5c2b4d5e04b51807cb41e00eaa68b532546c759100d8214930e8302218a3ce51ac28e398449872763cc0297a2b627d351780464047486c17a038212de3a21341897703416cdd8091ee3e07f91e32a10c1ca831983902704507e15db0003666cf84110d55a0519b93a1880982c90e63a0c1158006a40494e8014881703300701a020020210481959eb5966a4844528902cb114600051aa28da9725c0cc02b83f08acc00d04a046a65b000366cc74860f10cc0c1158006a40494e8010080852200600e1f0ca06567ad640028a522b80baad957824d9b8092ca6fcd80be1361c80012c522b64fd12a5b61459b05e316af58e8c524a2d01520e0060c11580051e728d61476ac0e92205c0cc01c3e1940cacf5a901253a0040202101c331ac8e40841380028a522b816cabc5a6b6d6eb8c660a0c0105d1c82d80500569803c690260b2b541729e08ad146002d4a02807d0630624641c8a522e9a03e8485b225089198028cf95681566095841352024a74008040424340387c3281959eb59000a35451725c05b84c1755b2af0a7b3532a10c1ca831ee579549111d8bb80105d2763cc2708b1823902283f0aed8001b3316c02802b4c01e348130595aa0b94f31d0608ac00352024a74008040429102e06200e1f0ca06567ad640028d514b81242d92e0af0a7ad466032d568802822587392d0281291a88a24200146a8a2e4fe4ba2c41ce4b59f12155a0502523566e4ec79b36010d485b00a00ad30078d204c0494e8010b2b541729e00808419b5966a2280028d5145c9703f957ab65448cb55a6cc468c22d22980028a2e4fe4ba3f3,
0x1522a54b917013253cba2295f81d17f300254140162f61347c4038df66242c95a680a6a84e234d05e8f43f000c1ca454a9722e0264a79740e8c00162b452c14c17a3d0e8060099263ce260421154d0a597b32437e024000172ca2f84a9000018394894f5f28a43a2fe254140162d809ac951e82f0a60f05ca6832e0030729129ebe57e0740592b5038092ca2f84a800258a4495126760798818b744c9c8006325c2af4959a23445c8038df278a0c1a0102bab68f300e004b002104e40e003072915620b15a23d02850440a1447a32d4ba3e404a10001725c25a8b60922e0c1175141028518100005c22492617547c220202d94d0b385b00a4a0280318fa518d489d8f300ad30078d204c0494e8010b2b541729e034129350e10ea93ce8999390035070cc6b2b000400447cba80b201248cf418919028504102c411400146a8a5245c970bf959e01c0689a3e2cc41e03d21627ce21e000183948a955fac058182c29e1d5671cd1da9a01287913211093a9f080a21479fc000a654aae15a6bdd80b03608ab8a728c03e5a06c1c33c06185c18713e0014aad35eec058194e0ea7f00f9c10760f48524c3a0a61679c61e0b3943a760827e1018260b2b541729e4961252688b51e991280a03a2664100453f800c5ba2b000d480929d0020111f2440180194601a0940cdac80051aa29492e12eab644982d5d424013a6804a1e44c84424ea7c20288000a6570afd608ad1ee87411607c598d91b47cc45800532b84a73dc51e220202d94d0250168c0000b857eb0405aad0a7a642bcaa4728fb0548393226a1c27852b1690624657713b1e6445a906b066448cc0150ac10c1ca83448924e51ac28ea3c0d04a488018070cc6b21082710c1e23905b00a00ad30078d204c0494e8010b2b541729e0088f80028d514a48ba89305a135c61fc4d0074769fc0fa6a0af0040422c80028d514920b82f7208771001285f0f40f095e3f83b472863,
0x10020101085921ccc00028d5146d4b927d4fa14c0060e522a54b93f87ea5381612a0a0be514b002a01bd92b011a0003072917f0fd5fe02c254140bab0c542834aa07e0005c8b80995f0c140f83b2ceb05808851de60c2305400183948a952e4fe1fa94e0584a82806f452541803d14fa06009a7d24c25c350761083acf304f1242a00193e4a20000308f00183948bf87ea0b0950505b85d5808180269f4930970d41d8420eb3cc13c4904715ea840193e4a20000b8511720f86582b04454014000c1ca44b93f87ea0b0950500de8a56e3d52e8b051e8730e800307291059216442034fa3e4ac1e620000096291254b716c04d4a201c3e1940cacf5ac8005140b15e23b03e0ecb38b90a2400f30f92b0214779832f61182a0535421a46403e4d05007f1d716800c5ba2b0009100609c0d6ced861534760714fa9c558190d98cb0501f92881409a744bb28f5d4088a7a4e2a00cc15000c1ca6548a9572ae18b92e17f05381698703e360c380052a538a8148294f60c1a680ee54ca027d3d0a18c180c4c60188d9395fa0030717260a264a7074578abcbaa513ae2d0cf1b36301ac0004e132af15797540660cc12ea04453ca80945828040805d40e23c8db012a88349cafd4a2c1514b062f88f927183000a2948a952e4b85fc14f6485d47d1c801a66d3181c00183a2f29170c53d6c0505aabe57b2fe058b0481a720018c82812b4c68f43987403004c930970d41d8420eb3cc0000e04f12400c703255b20030729129eb60282d55f2bf81607425466c5ba2b000d480929d00201010af65b22a5831a2038304962680da0f14b05d0d23201f182070190d98cb0501f80a04d3a2ba81114f49c5400028a522a54b92e17f053cba1834d04b0608336b23b87d82a40e0014530529e1d17b02d30403960a6333660cc1000514e1d038180261d0930970d41d8420eb3cc0002789208e2bd3406d078a580180c02ec9428a075421f80060e,
0x15cc6e06534a010002f50db36ea4d5782d578ac08213a06a8ec1520728205025050000a28b989855c438a08140941401aa3b0549e41b201248cf49d0c404c0494e8010080842c90e40e2281b9444fa00146a8a36aa1d7d84e084390229c801a0030745e522e18b989856aabd3c809000845082520018c8950502507ed3b8140941405a0c52820d4358ea0005cc4c2033fa9d82f12657a2104c03f26e1ad3b8030180c16fa2b0009100e2cf6a40c8969120dc74426a5025c8ec1a9410289389d8362743101301253a004020210b243867a7d000a35451b57f0511878871ee024f61eb5de26cf3217288014bd15b50e9d815207006030182df4560013901c59ed481912d2241b8e884d4a04b91d8352820512713b06c4e862026024a7400804042164870cf4fa00146a8a36afe1012775cab90bf8ca694020005ea1b66d547ab05780b5579042888c9202774f25fc6500e1987b05a0c52880247b8f83b0478439670060c16fa2b0009102e0e059ed488906e3a21352812e1ac0e5a48df05481d1d83225a091ac8352820512713b06c4e8620260b243867a7d00a5e8ad81253a00402021000a35451b57f01d16c2ef61e0e82d0b6014015a600f1a40982cad505ca78b38760e615c1f818026170331116a40494e8010080849b8ea34e3b00028d514ad1582f8608bf5dcae0096b7d3402d13a0796c8c05de0014caf80e8ad1822fd51ab516c1670e655c2781824c79cf31001302108a80316e8ac062ba00004d2201c61e5340f9090761500e96707a22d47a640018394ca91568ac17c2bc608bf416ae159e0603589c24c25c350761083acf304f12400096204522af0952e15aab6025aba47a29c3f1ea001839489735682649d9832121b41f10a2b22a58312b4d0c95828692f65d947a9c55832c1430c0fc3200a04d3a2ba81114f49c5405ba2b0006880e23b30e021a935940ec909d0c42763cd67b115beae80297a2b60980929d,
0x101e3481301253a0042cad505ca780202167ad64a218747600146a8a058324649d109a99c068cc11e32ca782261ecf8409412a0ab48906e4a04b80a24e0018394ca918dae54b909857afe0c4276010b94c406723632d720b6014014ae00f1a481087a7d056088452d64067e020a8704c0494e8010b2b541729e008085831440501f80028d514264c3a2b000d480929d002010109a202e8ec5b8290eea5d342df07c22854b062f6a590ab2f28c0e0348c8538ab13b03a1be61c0028a522a54b90995685dd721832121b51412b000a557e2fe600540a70715be60cc12970c86ccbd9090da0f84510a2b22a58312b0d2321342e4070a7156000514a454a9721325dc1698730e0f81c1885cab7c5b00a00a570078d240843c20a8704c0494e8010b2b541729e008084a208a0ce00146a8a132ad53ea685c8b7d3e8a960c1a46417b538ab00028a522a54b909956a5dd7e07430ed480929d00261c04004042d6503b24000a2948a952e4fe016ae15cad480929d00261c04004042d65038290ee228c12970c86cc0028a522a54b909905a1d037a292eeb91158006a40494e8013440711d8b70521dd4ba684fa0f854b060d2320bd838538ab06582b044540450280fc46d3b0080080840028a522a54b909956a0b16f98307842436a282560014aab55f8bf9801500e29f4c19090da428ac92b4d0c957b03e152c19828692f60e14e2ac1960ac11150050c304507e19098c0e000c1ca454a9721320b02827600a57020a8701e348050b647a0d85387e3d433c4527604c0494e8010b2b541729e0080840028d5145cca216761e21c7b8093d87ac4d9e642e5109d2033f000c060305be8ac00244038b3da903225a448370336b274426a5025c051270374f22d8050052b81054380f1a40980929d0021656a82e53c010109c801a81d0081006c4380028d5145cc4c27657a2113b1251681789303f0004b148973130abd5a12a0a280ca22e7,
0x12ee0693413a29e001469755621d0a714a28c255691ba0123dce014b0604789e80051a4b0952e05a8134dc81f166094e884d1641308906e000a34a814e2945184a871274094599d109ad013517854a07ca793a0005d43a14e2945184aa94570ff0c40093746e40012c25583881926250808c384332a3dc0c0131446bc648000b64946296d18c00146e32254b5004ab1096b4cb38831f86006500005b7a94c1041be3fcae07965aaa9972542f6954000742a253d3406330a0946d0000e8c117b94b2887c9530700f01c43f8002ea1d04aa94570ff0a693a0301d0930005228115a9fa3f87fa440d20126f0dda210004b095128756324028010089811f91c014045a90ad000a454aa980b2b70e92b76860042c8005160145b04105cd08fba2d4587494e800516014700593f4901172ea3fc99c3e0cc67a0cdac8e409c114b3b5261e0205b00a00a57020a8701e3481301253a0042cad505ca78020212241b8e884d4a04b99f08f196ab4a78221ce4b4a20812820512718830e3240028d5142f4c190808c150f0a565dc444761120dc27d351780464047486c17a0386604209cb78e884d0625dc0d05b3760247b8f81fe478ca84327480cfc02a40e3902283f0aed8001b3367c2095681466ec7406030456001a924400ccd41027d16c0280295c01e3490210f082a1c1301253a0042cad505ca78020212422280b2c42880cdac8c9000a35453f93107f00d04a0ea93c4a18821a0c48ca501407414c26a1c2744cc8142820014529152a260169758029f40fb405a07786b82d4aa1e44c84424ea7c202881ca18d3402551ed480929d00201010950198d640028a5220b570af75fabfd80b040e8620d614701c3902104e08a991691de4d0220202d90004194882d5c2bf57fb040e853ca826859c940500631f40944628c40843c0d04a062465350e10ea93ce400d40e804921d13328f8be02051205962188010d485b00a00a57020a87,
0x1066c54012b50101ac4e0e6112744268731b8768b30741d62540484f1462480c01340825c350760069500013413e9a8bc0aa6905341ea5025c3380880a00a06c078194ee98d160e725a0494e8016a41bc58082282030f19b72100748906e30c2e0a780012a5c57b9514c00247c95817c254800002584a96e2d82501352a00340c6f4490a4000a314584e0a0b5569129458024002631f25605f09520000c0622c56a021021e336e4200e9120dc5341ea5025c3380880a00a06c0781926827d35178154d20008e725ad48378b0104504a780012a5c4a89dc25090089af20021646724e154a64fc1690941bc005ea2e224d1689a09cb606e1da2cc1d075895012000278a312401c06b57066c540106b138398449d109a1cc0c01312e1a83b10803a448372774c678cdb94f001838a89043b84a16c200096b704aa2c0ec5b971000c641416aa8c5b0b7100a040d6774831135e40040180c1242900c013144408a19b603802000009bd41416aae1518af0949fa1e43f0418ca00a5700385a048c5430a0e00444d79001008d281a941064ad41b07a10c7e05e8b60a032d569b311a3087392d14c000ba0955c2fcd4698f4a0b3c568ac2241b8e884d00e0918a86141c0089703768a035a503606a5041912d3c41bc000955c25cd5780716c63d4e8010080985b000516020031f81123991f17c3a21340a1f83f40003a9512ea80cbaa2733c6cc9cafd0001d4a89751327e85c186034128189190001d4a89751267e00a24d09292ce086e224074232fd2725d4838002ea1d4a48bc31ea74008261781bc160b6000a2c3a94d3ee06009ab3564ac55800900086d0d2194300a51f17c1a2950b031d00c05897014140bf49c9752989401e83b0005d43a9473749a0768fd5b2130529ba288744269d20625dc0d1120dc00146975562b484a8743c29a03194c0984cc002f75f01d0a39d215645c591120dc1e578af00e207c8386353e3f476831,
0x127a00cdc36a02a08c7005b1920012e81a2be5542901e04e0031912a5b0541fa3f32921bdfeafd43c0245184b2cc34c0012c254498942d45ba144dc1070c69f40f9d22241b8a21d109a53c00074298254a72f734018c8381f3a45113e94f6a6b65b08202820c4bb81a2ce00cb881525a910060062241b8e884d0005d43a28c5620b44a84c5b26200280100802c0d80f0320280891f1fe7a4988c90009102d800c64a3016ad45b212d699670120008204f14612c390030c459c002b1c644a8fd28d5a6b50260091782f5051f703e2f0dd05403a80c001755f05383a93004e0796ca68128130528005620b57c2d85fa53c6b18801c8787a8d62600014600805ae24bf84105c6e0bf805002600791233403294f0040167a40028c0100b4820ff3101500e81f1786e9019880005317c1755682557ea94520ae1fe14e4861e46ea802b49a8bc1cf53ed506809004e9a1218005f05d55a0955faa51482b87f85383a1881b4094e884d3104cc260005f05d44aa94570ff0a70740e290c1ca8300490d5a9e943ed14068360640dc2804a0285041ab74000a304c3f42e6fe5331c801a0cdaca074020400060e57aabd4521f06add1271994be0502687e518001462f89b25d0720c43200281304105c43d7034b43e1b061a9900a005a62614cc7591512f1c81156029e3f0ad544962354140253130100101ba4e06a664da95414ea843400b000a317c4d92e8fd5462fc4cec5401036000a30b989855e7615aabc208a240f8462c01500e8002a0530a72f843c1d5438b304a9a00f9d2288000a814c29cbdd7c06e6081d13eafb09c11557000c1c260ec17355ead48202d4ce941a081c0100543411231a1b935178154d20d492e19c0440500500206c078190288b45817e0005414600929cb54b89ae01c0081d1731ec6aca41ae1e87512000051841158ab45709082f91400e9ad6c03a2e6001462b1568ae0162400be4500380d48448d202d8,
0x10260fc9b18c0ae00cb8b1d0b81980028c568a416c84c250b517012a374220202d94d007417a3556a175321d1332080248060220280290503603c0c816046a641e1123300b5280a00284b40a88a000a30a7bf97a8024ba84d5aa1541fab6000ae400632568025482d909ab757004903004c6d8fb1700c48c92518a31c64aaa5f40494e8110140140d80f0320f01ea5014007c0180c45e00131a00478155051ba38292c24a4d214930e8298610d20008041c205411a996a402c0d2db63aa244b26611a2995684a49c0515087e0005c0a8632530fd1462b00eaab81f99623e06009902286c7400632520b65002b409a4a55512e4cc32d5687e100258409412609401e83b03e1182a02f03a4483720a0005c0a83f4518ac03a8955420bd50ab50109a8bc0aa69007543a0a2241b91c28c3a21341381e2be17070155554940970ce0220280280103603c0c8e76a41bc58082282000ba3f45b0254b8a274801ccab8a40e8370d8818026b888109810845419b15004ad4041fa2100748906e4a84d04fa6a2f02a9a4001160d48058031c08bc0008228298cf19b71cc224e884d44e5d53014f000b604a9715185455510627e3242d800258a60952e15a612d1783402048cc9a832ba0380104209c269179892e401c6fa6b000a33071045620b15a2354800f01e90b13ea1d051120dc8e1461d109a09c0f15f0b8380aaa50066c540100800802d1a8cb55a1f8400960644b4409410005d16c0959a2ac546104602541508406aa094442680005d18228c2a08a437074518d55502b50741f135178154d20008b06a402c4114104a74426a6804e0792815f0b8380aa94f6ee000ba2d812b344b9171518af11a8050020100581b01e0640501119c32cf4a3502c001462d82d45c8b616e2ecfcdfca890b23385508228232d569b311a3085301625c9410f14f25a9a0bc26a680a94128b33a213400632254b603a0952e4fcca4a800122f88011e,
0x1000b617c17529ca30f32804bc0180fab71c0a191f17c19ea7cf901a2ee0c4c20dd04ea21258d705a940972684867442681449c0590695429e4c0f320a000b617c175518ad459b680f21119900800802c5a8b367e69cb71a40e400c1809d0b632404b714368690ca18438000272f8494b817ea8c2e4ad4a721e2a0b4d1422296851d5bb3b0741f055ab40d60012528c2e4ad4a74a82552455e0b303e2cc6c800298538a814a7b892c0f8b31b2368128005f0c10a614e2a01c521a6804e078a00fe000b617e8745ecb4d149f25682942608c04a74426a6804e0796c83d0789409701449c05906954000b617c175518ad4a79e646a174a30005b0be17ea8c2080b0a7ab43804c0d00005f05d44a94c5ee538c20093806100012c2544a0923b813a2740f2d94d00741782d1800016c2f85faac15a14f28c7c82c2a7550074178430acaa4a7243414448370744a04b8f301404676c749291d0be4080830ca01c068240c0060098a226e2b84c08422a7bda4001008d4805a2b012001318063b07001823e49c058be07e1502f84a900001839ca82c2eaa316a2d809a14839957148060099022866d92a0004c600c0624d4080188d8d01908d42e9ab272bf57516250c43433822056ca02915511e5180a24e4961a096815078000a7bd42085d5462d55120600987312e1a83b2774c629049000c64a316a850400ac025a4d4d04b06083362a3b87d82a41c0082e80029e4117b3050e80b4d59ab586b000060e568a4082a4c580910b8a4d42c0180060e568b6548175098a316a23c1fe47d260030c4003192b45b2a40ba84c518b502821646a8f10b1710018395a2d9518b508205149a1280d05b1920000186247c6e93197c0fc2a000632568b6548175098a316a1280a093017a350ba2501e01d400448cc02d4a02800a12d02a2280028c29efe5ea1042e05d56aa4b0901f5342d900053d6aaf80dc1d1001841d83a8048001f03fd51818,
0x100e5cc12315004b01130050020106a8de0f4219201f8158a6c5094913652869a4413a000a58b7000ac71928b250b756cad45c2145090bc1422ec71a444244c88b14a1a60240004f14612c390005638c9459283f4b756cad45c0144f90bc17a000508bb1c69113905e1264c88b14a1a698c7001525a080a0b1d00cd50b280051aac569a292ea1bc4a9e64a009c0f12e02c001149750de2556c165226bc8008041f84a8039731341396c2e307e7e05629b62c00145ab1258b756a2e0c1c7e8fe1fe05880c2892857aae16c8bc0de7e05e8bc1c4508061b900000146ab15a8b83192d33f4b74950e00f226422288496b64a7a9f000c10a6074294891132281bac14470142ee00145af8994248b93f21a4181a534501a2ac8b9cd1da0c4bb81a0f21e03807153ead4040ec13a060099a63ce024ce9d9592c8c863023a0779389702c60148e0110f4218e59010069dcba0c9284380119784d42783f859226bc8008dd4f07442687b05a6e40018103c09d2812e4d01314014f2600191f17c02a4b40a24e02c834aa1f817a7983782c3e40016c2f82ea5382e0d20266d8a19020b83acb2803208380002d856aa44260092523740c0131ba66800632255838fe1fe4004050121e1f234cdc0030b63240005c0001396a12a098b7569928284024001b642284000632254488fd8dd3680a9073454f00d00825c4b6968390031c06e51f17c02a4b42d8c90345dc1898401c008f5987334da43c8dd0886c9259a822ea7c1d05a284798e884d0120010da1a4328600f0274a04b80a24e02c834aa2680980180f8460a8a00a7930000b617c17529c530f926a680a94bc21e4bc7c80d00625a5dc1898403e4cc6b82d4d090ce884d164798a79304a04b80a24e02c834aa0005b0be0ba94e7a0a000280100806c07819014044e7b5201649c3c8dd088a21258d705aa7cf901a2ee0c4c209016609d2812e4d090ce884d0289380b20d2a8828a7930,
0x12a8001589755181344a2990e85397c27d1e875176afc554d698a80256a0200880a00a06c07819040664e8a3c4140c48ca6a1c28bc891982843a4ed9ef69000471023532050968150ac10c4508f310060098a220450d8e806000ac4baa8c5b2140948094c27084f27d03e748a214f0005317bb015f01d0a730447845c242d914a800002b15aabe03a14f45e154981123300f5280a00284b40a88a0005d5463f909ab54048752847a489af200201005a2f0004c42d8032e2508060235320682523e47859c310062f8228478005625d5462d90986205209219216c0194b000c740d04a2183c411a992d44bc0a12d02a2284780c00c000baa8c5b24a8262d52ce310c800a04c1041710f5c0d2d128d300a005a62615944119b29e00802cde9af0129bd371dc0e40009628c5b27e8952d35b6b756f851296de11aac0142910438b14c600158e32518b64958623084483720a0625dc4a14b0281280d1674767e0300ec456001b00066a402cc40032e21883f0a8000ac4baa8c5b2131702d42548f0c21120dc82818977128bf0300180264d8c60571d43b0a4b1d62a0095a94b0281280d05b1920013180668e00dbc23c010010058110140148281b01e0643107e15000158975518b64262e05a8024c400500206c078190140448f8ff3d24c4648004c616c0d177062681052a5006de11aac0010010c400c5000549682028202d8e80600025558975518b643a14b1444580c0130861589b8ea15c274000b127a52c180005638c96a2e000c7e826a8014412c0c0130861589b8ea15cc74a480000c2c49e81525a0c0101415000004aab12eaa316c87429ea94f2b344c6d81bc352016c351a82462a0096000701a175359886a8b653404c14a4483701525ac74030202820004aab12eaa316c87429e131401302c20017c2262ea1d51301409406896815630000272d5098b4a481752e6274a58002584a0953b82924749418a35a17d6c357,
0x15b001c0689a3e24a08e8051aa3798087a10c0cd8a8023c4370ed1660e83ac4a80900040c831135e4004021f8296340641395faba8b12860440ac251b342a9586b0bd1661cc3b0d427e4343384f1462485407e11e2280191b018019068002ea2650199e0e62ccab8a417a6f50319e3662a03f0180262892a0004c60188d8d01909e94822960c8d123a7350a2108a88f114000ba89909a8341c97f1662f51d9f8226bc8008043801ad8c13f0d425c3b0030182b0c40062362a03f08f1143406410d0ce000ba899578130f12774e44180c27c27000319050922809dc9fc3fca60e000327c9455d00002698c006320a0b556c2dc5c2af14898857404c19b15004c045400327c944000ac4c6070478002eafd5fc0502e4b7170af660b838820072967e15a86f3c400145e0e20a358f491a484d641986b6309003a0eb12a370ed166012000278a303004d020d019025c350764ee98c520921501f80191b0289380b1882960300320d000ac4baa8c166b00040040167006b25025c0582e0b33108348906e000ac4baa8c12a52c648001624f4988c759804cfc14b0860682523e500018059a40ac5f03f0a854a001589755181350681802610d7d01253a0440500503603da410503208d4c92518a31c648001629840b24e0964f40d04a47ca000300b2f81f8541a40aca94002b12eaa3026809296080181494c252c0031d034128860f1046a64b512f0c40180b1993a28f0d48312329a870a2f224660a124e0284b40aa0d41c0095a80800802d3e8005625d54604d5aaa956000800802c4a289260448cc03d4a02800a12d02a835039e954a001589755181356a8084fa9f5a900b45e448cc01425a835039e902a001589755181356a8080e8a95200741b86c4150b43ae678d98180268100311b1a03213d290452c191a2474e6a144211511e228002b12eaa3026ad570c265069d13320801822b0001880305c478828189194d43840a20d,
0x14d03b5890312ee3f56c81d05e448370140940682d8c90061981814900028939210272ad42eb520de44c88818026018a592534e678001750a08095814f422d2846288080b65a280d1800b50001d05e788db0f33a2664100312329405026a1c21648919847c5f09c8150ac695a400134c845390a20060304e2b5010d483791322206009806296494d399e0005d4282025c28413402d0f61305923c260000bab045eebf580a8d520be0a70f33146b42f80701a268f88f2580b602e89421627c1e03d45e014008d51bc16479a3f6a42b4005ea530c117eb0152ab557c2b129e6d81e23d1bc3544a03d4a028117a10062465069123300542b1702c60148e9284f61e84316e36c004041d13328f8be139040d48568002ea4a901201bd44a14c2e109b23108a88118d28f10551ac2f42e8405b207417800bd4a6170b045eeb5546af81be53d582104d0779389d05301305923c062465350e1260744cca3e2f84e4100002eab8546af852453906a000c63e80e82f000bdd6aaf8560ab8a79e23a6684c00072b89a4b205a40a3d0005ea530a346fab01fe1547d34501a2cc6005501c0095a9873340240004f2ae674ed8634008f15d8312329a870912330054a12fa0380494e8110140140d80f0326953d81649c08d4c8002ea4a901201250383070091261358248c9086d8018c759840c9c1130b63240d04a47c46c061490002880c27c2964946827200c5f09c8002ea1410149133c00c638c50b63240d04a47c46c060ea13a0005d943546018be1390005d4281fd24a00c639250b63240d04a47c46c06137292000810e300c5f09c8002ea140ff94b0060c07600009c14248bb95c046c048001746d908a104a4003190503f634126a0411e228680c81662f4819c06304fc868672261a84b8761501f8cf0032360300320d0005d44c9394ee9c8710180265e4006320a07f0ff202bd644c89af20027e037800532a2ef510335a6287905f,
0x105a3d41c8f51662f46b2c00005d70710524aad4043520de5e4929730005d428201226448cc015478c39a50602700a9070020100c48ca6a1c25097d01253ad20009a50e64d89303f02c93811a996a41bcbca644a02808996424a540e899947c5f09c820060524000a212600c06006296000ba850402410b999802a158219121e60c48ca501409a8708b30005d50184d126c10a72905624d88919802a15821a0d166d28301380548380100809c114b816300a0048e00a0224d83a3520de5e4b99132c8494e8999040940501d05308f81814900028849803018018a597c272000ba8504024115a95026c5400105d1281d13200040680416ae1608bf57f94f2e6c2c6034501ad283002a41c0080417903cb5cd287314a1308906e4a60a44e1384d03b47ead912844cb222924a0c4bb8140944e40d05b192000498a200c000ba8504024102594b00631cc59032f216c6481a0948f88d80c222524000a2126018be1390005d42820153249430a0e1b67251d80701a0918a8021a81809c0004068048202c53044c1a0102d60494e9561f62e0fc9935b4624b900701a4f14180256a6004a0c11127442683c07a014008d51bcc3c041120dc94097016480478ca9a52e67843d086166d48379134228a4888312ee0502513903416c648030cc0c0a48001440600994b24a69ccf27200c840001750a0808b20fc25401c6f89a09c3c9349640017a94c02c57aad06e8ff30001cae00d2ac5ac0929d1f62e0950fc3000380118747ead4040091f00140091c0224d82bb5215a304449d109a8a4189770281289c81a0b6325640ff0005d4952024037a8942980961d46d1225b2901b300855e000952024037a88204b24a37c80a3f2f008c809a64d42783f85926c15c2e268274828c214f288744269d2260448370002ea8054c04b12abdca72290f42193281e61630014aa968a0140095c1e43f0418ca00e168123150c28380134a118094e884d,
0x128c9409705c2241b80a24e02c4e400175560ad16c04956c0001f9642ce98c030490005d42828c520ad1702d90a45240034715c98c8d80c00c1817e0490220280280100802c0d80f0320549685c2241b80a0523d24e4a13150043589303a0b4590a80002ea1415828c0581995b00007e5910b0060005d42828c520b816a2d95681240186609215c1fab4166d68030110140148281b01e06411a992c8059270002ea14146009058b80498526b40180b24e0220280280103603c0c9e9182b34149505b21488192600802c17823532050269d12e64e4001750a0ac14602c29e5093416541e0a554ab42840440500500206c078193d2540a00fe0345dc0a1192720c56c94b0a440c930040160bc001750a0ac14602c29ec10b9aae45a01056a0300c6600a06e2724480e8002eaac1462987a01d42905256c0001f803018018630db2c83f58906141c01c2d02462a0095f0475123015a1420220280280100802c0d80f0327a49315024a17417ad90005d4282b05180b0a7b045ee1d0a5a4e02c050b2ad94d00944634715c5240026300c46c330602c84e4001750a0025482e029ec103a2bd2849a01e83c4a0280318fa0624641288c296bf1550110140140081b01e064f481649c44c648004c631c0180c00c3186d942206010059640341298a8021ac4981d05a3a26651f17c272080001750a0ac14602c5c254020288118744cc8205b22e07d8312328f8be1392960918a8070b418507002580000bae0e560a314c02c5c2abca12ae4ea80c03198224508e89990400c48ca3e2f84e49b20a0005d55828c530b855e94e2969f857a6804a3745a84051092d0514f288001462e1608bdd5e94e5f21d0a123c062465350e1260744cca3e2f84e4100002ea5317094e5f04d86493118e00c630db39016903a01248cf40d04a47c46c060604763d4b222b000d480929d00201010a6300c5f09c8002ea1415828c5144981c97f000ac146008,
0x106023c0180c00c15c1f964092d15418390a40410700224a0e82d1420e2000ba850560160591174789a8708770529a03e8480e0324639d2260788189192246600a12d272054dc8004c623c0180c00c3186d9640b0508001750a0ac1570710f2db5b636e53edbc0fa5d6d653c006324061349494e0e8519140700f21e03807154c3f4e68ed4d04c0260b2308198189772241b80a04a0344e400175560a35572d20b01e5542a75521607e9cd624001582ae5a4be17b94f0cc00c0608b4c6018630db0a404107142066c5401125074168331640341291f17c272000ba850560b844780500258cb820d238044799d1332081280a04d4384f1031232448cc01527a3dc3d0863f02f4378e2192000030c70341291f17c272000ba92a560a3570aae904134459a151401c308342a271ccf9c80000a8ef386560a34162af0a422d478ad3f8644fc0bd28423c189194d43843aa4f4c8940501d1332081a2b4a05401c1205200098d8aa0e0040682523e2f84e4ee8030180184e06b2c84941d07c0005d4282b05c2af0331062200d0080d44667ec4186519231c6d8610004b09520372ae1969abc09aee4138520123dc7c19607ed141520e02c938ce9db1d21b02fa831989181c8235324789e8153304483303a0f8148002442345080d04a47c5f09c9dd0060300309c0d6590001750a0ac170abc0120b44780557ec5d679632e083532250140744cca3e2f84e4103450f80a9072830044681c91c01404400175c1cac146ae1578a440482d5f0198c496c1e4014008d51bc1e8431f8194d280387c048c5430a0e0043506d8c7192418818bd0082b00012c25480c822b051ab4d5e04d772a402924b65c5101891904a744cca3e2f8081343620a2be081aa904e73caf2561d0d20d18ca19c23d052aa22600c060060ae0fcb22506ea1480880a00a0040200b03603c0c9e9092114272830720cd8a8021ac4981d05a0cc4e4001750a0ac146142,
0x10f2024000060b06fcd810c1e288d241c61e005096815272478438710005d4952d50e09380b1670604581001425a054258a417a7e08206f1c41c49c8002ea4a8948586a42b4821494560000305816e1c4001755c20808b84830253d341300982c8d49363c40c48c86141c01d2200d048c5401125142688031123308f8be13902a12c668200e2000baae1256161090bd16617849806046a640b24e47c5f09c8871621c4001755c24ad588201821807614947c5f0449d109a4c08906e3c216c648004c63dc59995086160b201525a00c06006040050381390005d4280710b247c7f81649c7bcec82353240c5e8b30b0388648004c616c0d04a006030030200005d4280930e0014008e22c65c112249394c696290c1e2ae1882c7644bb18cac25064f00382a41c6483882462a008928d40c02b8b21c61e0050968153724e4a487a10c2cc2c35215a8ac0026300c0c03c8002ea1402682007a0f11e8de1aa0a90700224a351280a045e8348919802a5c0b18050021c02b0433a26641007a10c7e05e8b30b01bc710c900098c030c71b61c4b201a0948f8be1390005d42804d5c21e43f8591e6744cc8204a0280818bd058279350e14d04c0260b226c1e5318062262cc0b24e2183c4b512f0c2838011251a81e0189192246600a12d2720542b0430b0590001750a0135578710f4218389496a42b51580006001c0682462a0086a06015c0031912a406800822b151a1356cadb5be099700791703ed17800562b557baf855e53c3c0f30624640891c36c40d280a04d43849411d3f02f45986f2246600a12d27205400175562b56f53041ba1c1101d646ca4d3824143a038010d408411555011238014008e20e03d0ea000c6480d001045621356cadb5be4a4048da05a1c4070021a851cd61ca492890b81633387591b2934e09053100040641026adb5be4a40482d1fc37c3807a10cd4856805002155158f22d62f4cf8ca1c452400263,
0x117a000baa8a0de155172e16288742082e2b60100000652c020d90dd02c51d8da6c3604307880e00449450842134c580001649c050968150963349c8e31742ec2f09300c22c388f440a0680017505208c0385a1347c5988a11586458b00002c938718ba176388a50d3046a64f81dc2d44bc0a33e0963340d0811601bc1a93222c434102ad2721c522006116000ba80709201cab16b0a41680820e0043580424400c4a87e0580aa014008492060103d0863f02f40d13222c0803888b0005d5468060b80d00815d5b49100308b6ca1041717a544038012af24a02000175bd437c7f1dc0b00d0080fc2548c54719c3e0770b512f00e0344d2da416038011251ec7c40412823a528698235326012213222c0818b00002c9380a12d02a12c6681a27238c5d0bb00c22c820710005d6f5009530374249f217a2cc2f09317401811a9902c9380a04927221c5888b0401c4001755620681a0102d6558f69af3c24c0fc9935b4624b900701a4f1418021ac6008193222c080028010083546f07a10c7e05e8b31588f450a4462c0002e1120dc068718ba176178498061161c40017556225424a683cc78459ad90e0130529120dc000baab112a53c0d1770346bcf688b0e20c45c0fb09295d5480415816000175562254a78750e00598b00047a910718ba176178498060e24b92830f14222c0a92d2241b8001755622543aa910b001d221922ac5ac950fc2062f4af2561ce2cc540871621784980624a020991160401c4458002eaac51214c55d7a8248340209712da5a07e210da2d80ba2503c90b13e9a8bc03c07a940970160921716307201228c8906e028a64119b80000182784b0b01c0389390005d49508b4d05956c84c14a1e42e2c60e4024519120dc0514c8233700000304f09616038071272000ba92a0e8124da02a41cd1424ac60680412e25b4b40380112530e668399a40e40e82d0090000182c04f14612c380710005d4952b0,
0x14886880b8290eea5d3424a266c143683b07c32c158221140a03f0700008a495ab028e5c84c97009232c468c214c1280a05c55a124380005aa538a81721301e46588d184298250140b8ab4248200a870c2a8b110e98c0b8da2fa8dc240700008a495ad529c540a58711025059f0005aa5c8bb17012a171a906f35c39c9688228208c580005aa538a81721305c4248bd69c238d9b4d0e01f8003d07b65c84c8200402c13a86769a118b40700fc1242a8b110e98c0ba4b28a7f42401f0008a495ad529c530a81462941606588d1842c0118a60940502c2ad0e00016aa2029c540a4bdd2e4260248491602099f0812820016aa2029c540a4bdd2e45d84a8580804589903528298d441d109a0500a85a020838012c006c9100b87e14e0011492b560f743a1730aa9982905036612853a4e0000b0151de70cac0b989302ad34231680e01f8bf02309a7440a81253a005a90ad000b551014e2a0525eedea5305c8248cb55a2346122d14c1280a0700017a8b909413008c739ae25a050d98cb52e234610a61a414c230310c641d341451c29a9a00250e00016aa2029c540a4bdd012a2cb930402a32d4b88d12c5a453177028a60e81de5a21f9a70bd08c5a00d18e5081dc149a24760c43190702a120588874c672006a4402e81d0081001040c380004524ad6a9502937a94c82021c5880028a55c928b981a2c4c008907d4d0438031d15181c05e9453fa00114ca9560540a4a99514ab83701569c118b43460e0000a4a99519364b90064d08985a8290aa40c7e12a264458100074881681195e4ac9f83420a0b81784980624a284020490fa1202c1123300509693902a12c6681a1161c4001750e007d2f1d26e053c981e2062464891980284b49c8150963343886141c008928a100e9100308b0b406811a0a0b812400175450160a78b803e41ca61850c6788189192246600a12d272054258cd0e27202d01a48801845a074024919eadd,
0x103c1886684b518744722870aa98c0ba0a11e7382385c0e00011492b1305397c0a80982c80f9072986142aa68170c9c5e9ce1fa6bcf68500949fd7a9b04d89d078af41162ac239123300c48c82703cc580003749c38c5d0bb0bc24d280a00284b4190cd096171318170e20011492b130a344784c14a9a0b08005628997c06e29e22c65aad1002587392d1025042c070000261469720e232d5688d1842c0118a6094050380001305c84a058196234610b004629825014116ab42488f0a40340820e004b00508b110e98c38a4402e160380004524ad6a85c1ce4b42e0005aa5d94697212a22cf10312ee1408906e0280540002c054779c32d556053c4c2ae2e6125001120dc7900a01501a041070025802852207019e998538490002e85d8e30bc24c2c1612de2c443a6302e120478004524ad6aa8c0e2791001120dcc591387025a1715682300802c0012c3f47f0ff051250b54a7874130a30b9049502c99659c469aca8913071960ac1108a0501c1341612de1202982f11ec14538b110e98c0b8680921f800229256b544c8582803f99e0db0a40340820e00435850a444e42e85d8641960ac1108a0501c1341612de1202982f11ec14538b110e98c0b87e11c2f4d98004524ad6a89951a1253412c24040d4b8ee0c86cc6582b044228bf1f80de0b0538280fc22c0681041c009600a14882c4438580901c4591f72982fc5e9a9092155318170e00011492b5aa538478150f20500002c054779c31505aaac0a709413022c8b9120dc9a09d0002a12a4a714a51af443a14612a160db94f000144a885562c0001b92e0280540681041c009600a14881f853a5007a0ec0f2382c01545888749622c2c0711c62e85d85e12698c0b8004524ad6a94e298540248bd0d01f8471b30922c443a6302e1e400229256b54a715028e5c8458592d8754f71d80a22e4741294daa44428ef1b01a464263220be4080830ca01c2d02462a009600a1,
0x15732c05d1c068821c4909c27e1a83b000408b856a9fa3fc8094c04b15007cb403b38677c1e06d17e3b80028b5f8bd97d3022a0ad43889a03e4241d90a2b22a5830cb4b2c2509b032fc7e0379626089410a30a02893c3a84d3a21c01e06d4d01dca792059a0a49f9062063880193e3623700c013144408a18d002e00114a8b60abf03a2fa604ad4282b95b84a449803018070ac22527e4185d00e0842682f04715e214778a85b01182a0530521dd3409329e4a08e9562d60d0081f9326b68c497200e37c9e283004b00c010300a004020d51bc1e8431f817a2b11e800452a357cb055f81d17b2fe6000b3072bd562ad033aa438019c681492a461c0001c11e370598004538395ea985720a4819dd0a0b556e1281740240001711e13c518922cc7680193e362001148505aab709448d16660c858002a0a555c948294f60540fb1dcb7c002fc5ecbf98015052aabc388936ce060099371d461c0001c11e18000229c1caf4149033ba7e8944900ce9a03b82916e524a00fe2e83240001711e4100022960a1d17b0090a2178028011aa378c01030087d833ad83ea3203d0863f02f51aac01588f41b0a70fc7a86788a000264b985c1782f51aac014e1f8002914da170d10a11742ec71a444e4178499f60ce7d4641d83dc33c450b315098c0b8004524ac479401fccf06d9c801a91103a01020285390ba17698c0b8643669a01c0cb056088450280e02bc2385c60a1a05e88f0fc2cc002292565c85403c3dc7602899703e1181d86d07c1515f0554c605c5f8ee0c89a01c0cb056088450280fc1c0578470b8c14471b31660011492b2e4a2c479fe0d0854659c5056088451623545501407e0e0001588995f018865aad1005044b22725a6d49092e0282812802703c188458ab08e2a0890b119a12c2e26302e0100588f0e00011492b1302cccc01406408c37000562262f54cd16232d568802822591392d36a5509092e02828128027,
0x11de60c178460a814c002292e4a2d7ca4a60abf180150c1cac0282950de28842ac111e0ec778d803e1182a02f0a65ec901030086453b12c52e1a4642681c6c141f0380c84d5428a960c489838cb0560884508e3664ec1407e0e028800229132a2c1660e568ac1488e708e66c2899711eaf81781f2d00ec369c33be53c5f8ee0008a545af95f81d17b2fa5fcc081660e560a44280711c61dc148b74560000e0ad11e9a16f83e152c182aa963227e02f2970c80e0348c81960ac1108a11c6cc9d8280fc1c000229132a2c1660e568a44288a20ee0a45ba2b0000705688f4ec2b0c89f8144a5d3409a07c1909aa85244c1cbd8381960ac1108a11c2f4d985c0501f8380004522654682cc1caf55a8d24ec2b0c88041a42f43d0860bca5c1c06436632c158221145f82e0280fc1c000229132a341660e57aad4048a2068040c512823a8c16d1a351a01d958a201aad4028011aa378cd8511720f054b0611e42c5d8a85560a43b8460a814c238af60a480962681340f89aa85244c1cbd85e52e0e0321b31960ac1108a2fc1701407e0e040c00229132a2c1660e57aad4048dabd4348950fc1e401c8a05f0000b01510457b7a94c0dd5703fc51018026288810d00018c8281fc4044a46600900005c47a251f22f8801662b000114ad852a1356e0bc1d61d0e001710e270350970ec254049be11e4189f84f1462480022956ab856a9fa530b60258ba4d00e0778ba29c1a46406d0780f86582b044228471b30b80a03f0700008a44ca8b0598395a85029ef645d80900023c8313f09e28c490951d600c0601c22a1d19da390a22e41d81f0008a4b924a5f8543072b50deb84a414a5aa5302829829c2a08192005800145bdd29a24c540130521dc68152206010562c10060312a0000381445c83c3d0aad7b8dc16611c57b0511e9a04d0642f624d4b83e0704d54292260e32c15822114238d985c0501f8380850008a44ca8b0598395a850,
0x1044228471b33d40a03f0706a628400229132a2c168a203e4241d86d21456454b0617e3b9340d45565ec19b150046ac6b0d2144c154b83e0701909aa850d2320913071960ac1108a11c2f4d985c0501f838000452265468a11ee21c238af57a0000e08f34e3a89b8a11381ad9d9530521dc288b9076214778d803e1182a0531262f4960004525c946af9494c157e3002a18395e14e0de350712540000704780327c40c338004525c945af9494c157e3002a18395e06f094b616e0501421a83b0030182f0288b907607c16018026350bc95216611c578851de60cc88040ba1182a0531a02dca480002e388040a10521dd3409a29e37c1d000452a2d7cb055f81d17b2fa600c0b078a21344d54292260e2883d0864d019d82aab07c1a46417b0bca5c1c0641960ac1108a11c2f4d985c0501f83835215a4417c8101061940380d048c54012c01c60011489951a0b3070d220c7752a00011e214778d80a22e41d81f08c150299200060300e09c0d6cec6092c2a60a43b8004525c945af9494c157e3002a18395e2980a01bc3391d250628d685f5b00146a8de53642c958670028242899710a820348c8052b346081f382a509aa850761b41f10a2b22a58317b0702fc7706452e32c15822114238d985c0501f83835215a4417c810106194038df048c54012c00008a44ca8b0598395e0da5681c4511c00382703993f0d425c3b04757c0bd828030bcba8250380c86cc6582b044228bf05c0501f83813e1784a08e8051aa378738004522654582cc1ca60700091b4ad16c2dc29eb85580670120006606a09e28c4919a0e61d823abe05e00c0601c178144cb88541023c070025803d8f890b256b7d340a25565ec2f12823a600818050020106a8de0f4218fc0ac1ce19d82a9707c0e0320a960c1a4640cb0560884508e17a6cc2e0280fc1c0690004522654682cc1caf4718bc0a22e41d81f1264b00180c0381d839b3b2de11c57885,
0x115ec14288b90788d56005d05e080e209a0ce0f86582b044228340a10b80a03f0700008a44c82c0a01bc130eb0e80617596e12e1a83b0950126f8478a409e28c49000452a30fd2d556ab60258161b82cc5209203004d020970d41d80180c178b808784105c310c800a04cd2ccd8511720f11a83e08e2bc54b0607023c02b4c02c8c81a010462ba18f9b4024a7400a9e00802c5d8851de42c8a05f01c0096003a440671228076409ac1785360a19c348c81960ac1108a0d02842e0280fc1c0680170008a44c82c0a01bd5d09a0ee0a45ba2b00005c4789a4d01b41d81f00cd480929d002010058bb3a2a5c3117b0708301f0cb056088450681421701407e0e000114899058538338200a870c2e00013252c3100900023c5204f146248238af12a3ac0180c02e4543a33b5568e51aac0010010058511729a1251330c419c3683b07c32c158221141a05085c0501f8380004522641614e0a051c4d0a42ae1cd9d83a0b4aacb7a5400023c0180c49a8100b84715ec14288b910a3bc6c0691909a01c06d0760f86582b044228340a10b80a03f0700008a44c94e0a051d5806714855c39b3b2de9500008f00603126a0402e1445c83b10a3bc6c01f0d23211a8d61442a15583e2f60201487708c1502984715ec15340674181794b8380c832c15822114238d985c0501f8381e9206010058a1134001148995162ec919935060081a010460b682f914346a34858bb46a3582f2970c87a40380d0ba9ac508a205e14d82a6807032c15822114238d985c0501f8380670008a44ca8b29e26801a5400023d1600c1fc50126a0402e1794b9e908eaf81781f382a501d86d21456454b06418c142899710a820348c846a358040040162845109a07c1909aa85244c1cbd8381960ac1108a11c6cc2e0280fc1c000229132a2c3886703e4241d86d21456454b064d019d82aab07c1a46403362a0080410300802c2f1ab2347a4322972f60e06582b,
0x11f407c8394c30a18ca782b05c001148500de1d17ba8b070a8046288080744268d60ba9a8bc0aa6904140c9e91721441e1e46b01c5138cb55a0b84009625a204a08700008a42806f0e8a2ca78952e40b038adb0e0ab46108d14c1281600605c53c0f0271800b5280a0122569350e10008a4fd06f0e8b4d4594f55e24c13034020824a8b130e033c5819f4f22b00210304c838010d606c170002293f41d1822d351653d578935b2ad56e973058c347001711e1014408c048c540b3520f00c48c91216205533b130e033d1680d020838010360b8010568004527e83a3045a653d57904126b655aadd2e6a60130590f60b5280a00fe279350e10285041a8260e28288182c00026037a8b29a0ac7e0831943c8028012b8d281520e05040c1912d028058123150041c46b03a0f81e84320a3f01bc160001301bd4594d578098970373aa5b12802d0f6164132f902020c328070f80918a80206c0003794d5305cc822bc12a0b0141785781c0948e84d42783f8000de5344a8273baa50130074cec4c3822d06e9380686141c0081b0500940004c5ea2e64101409302c24c7281f20e530c2863062464608353320502c04d3a24b0000980de54182806484930c404715ec147a87422a1445c8dc362214778d80d23200180c02e2703582967602155953066d643ba680da0ec0f8066a40494e80100802ce88623042ed4b8643660581317b0708301f0cb056088450681421701407e0e00011489905c0a45ba2b00005da900b0bc23c3ba974d00e0a00fe2e80805d86436632c158221141a05085c0501f83800045226428826012888479313786ed10800452a29d58200e655c520cc46891d79a9526aa152a00011e00c0624d40805c23abe05ec142899710a820348c846ab002e83c0da0f9340381960ac1108a0d02842e0280fc1c0130670008a44c82c0a00580480011e3304c07422a9bd49281652489838be12a4000180c02c3400b847,
0x1514538118cb52e2004b12d104204a08580e00004c28c532b8582172034ba84b08028297c5e87025a9801181a43e0200202131c1052a9865080b8ba9763e653c002290a0a29e72e129c5441f8cc2860240001742e7b0f588f02c6519e9b56760e83e1aa07ec84152071620b87a8bd024a74008040428ec002290a0a297094e44cb495e04100675c5a09c0d6000270505c2b495e2af4060fce88e42242c47a8bd05c1c0448e603e514221601a25f44c8944761800c0132224dc7511b0188ac00352024a740080404223c200d04380c0002290a01d5454b407c2f5051f70001d4a683024e4812b81f28a110b00d12fa264130e60802243bb73060001148500de0e05a8c12c20003acb47ba53c1303f0560181703104c001148500de1d0181c801a0207a83225a2f40929d00201010a074024919e90e196ab4468c22d2298bb8142321c000098994a28032b43ca340dd030292001adb5a02ed791392d12256935178154d203c84036492c1f0d705a940970ce0220280290503603c0c9e90e232d5688d184298bb83104c1c02c03800c0b8a788f0008a42806f0e85314583f6b67a4dc84867e4483701f384278660ea15c5240008f06000c0602c02e078138912b49a8bc0c30d817c0382462a185070020806c92583e1ae0b52812e06ed1406b4a06a504281770644b46b0360284641882600c170a780045214037874298a2cb98380b2b4cd3018026630e59011a0d801f8570018c8282b45b2b757004b058940168c025c0dda280d6940d4a08502ee0c8968d60ba0b01c0142320c41302e0008a42806f0e853c1f26625a33cf20bd196ab4468c22d2298bb8142321c0000980df328a7a8a0701e02b04359804c6380301805c2d8201fa3b4890b11ea2f40929d0027200680840e8049233d05c010108fa03e41ca618529e3941c0630008a42806f0e8bdc1325005a3009703768a035a50352820c8968d60ba0b00a0261a005c7e8ed,
0x13e80748903e4d45e06186c0bed280382462a0d4a081402a0b830a0e0043581d05a0460481f8004521403aae15601041ca8368a0dc2905a020838010364cc17053a4e0005cd5790456024c0aa8368a0dd2703902a0340820e0040d8191980281b8000982e6abc824cd07c07c2303b07a940500541f62e01891936a551250183e80c0000980eab84b9aaf2a0f440d26631e1c05392e0282812803d07607c2305405e0c0000980eab84b9bf32a0f455801801c3d94583725c9401e83b290c70619784d427c6c01f08c1501781d2241b80c0301e874cd081a5f2040418650644b40382a41c0918a8021ac0e8c90352820502505005c0481f8004521403aae155c08d4926e012000478f92cc5609a09f4d45e0619291d01656a1e00eaa691531e5d2905310050028248e0116563d0e99a106e4b92803d29a08c1912d39275cdea0630c2e0189770f42180d35215a00c06021026340f19105f20404186500e0a90702462a0086b03a3240d4a090803a448370140941400903f05c001148500eab85571510301ccab84f03004cf380900005c478be12a4004c08422a00114850560b5426a00250b60118180d64e04e0970d41d8002043f4b855e2985aa12c108030189500008f3f4935020172100748906e29a0f52812e4cc4d04fa6a2f030c948e86900040200b3d2be4080830ca01c1520e048c54010d60746481a9415422381912d0281282802e0240fc002290a01d570aae5180691a82f066c54010d601001005b7707807c230d813e9a8bc0aa6901500e9120dc5351383d4a04b8670110140148281b01e064f4871196ab44009625a204a08700b00b8fb8004521d545ae12e40480d0bd6a40494e8010080841497611854c1f16121c0b8e400d0ba25011a074024919e8004521403aa8a07e7307f0412a687d4383f1700c4031121623d4e400d01081d0092467a4380d0bd6a40494e8010525d9b183007c0b8020210008a428075,
0x150e0c0001505f0878a7075070038010d630e8780e06a12e724b68733481c8049be19a13c518230008a70728b5603f8943ad06889c3800012afd16c171058a30380000dc1d0a8229518c101298f0e000146bf35c22540d1e40e00004aa8c0de53d5a0186821c0006325fac04a814c29cbe16aa4c02657c38000c645412622801832c380002dc5c8bb16a2d85c0018cc18a36c630c90b61988906e0625dc0180c3720000b88f0802202482a324041070021ac4381b03225a4e9460702f63686c8253a20840a04a0a09a00983805c0680c000452140118910585192812e06ed140180c3720000b88f080221001120dc460a726a2f030c3605f6942309d0da1b20942900d020838010d617a0d81912d028059460703a20841717b0309a0098380008a4282af03490ce88211642940a84c2240f82804a1ac2f41b14f4d00004c06e0e85cd4689302cc4c380b002c99c1ba4e00e0341231506a66430a0e0043585e81a06c1402501409a0004c1739b2085331982243903824e028134000982e73654601a3a21342c28c0e01c41717b07004c002290a05c80c01f04c398449d109a1600902e07e580689450885f44c8290300c0002290a01d40981f05e0c89681d2241b8730893a21340a04a0a004c6b0363ee0004c075516b80a31482945cc090e61127442681403e0bcda81203a4481f0300002603aae028c520a5173208abc09b130e02c00b26706e9380380d048c541a9993a22247301f1f62e0189190601850700206c0004c0755c0518a414a2e6411578930246f5031861700c48ca5400023c0180c1740dc680172068241a0102a271ccf9c801a04c8424e26827d350e141c008a683d4a02800a12d0641040d01d2240f8170231ac0d80903f0008a4280755c20617d8361141382104506e001148505c25cd579045aafe56c2dc05a04c4f9344a80004794d07a9409726614e7e8fc18f0e000c060210263400b9030082d884018,
0x1282160c680c0380200200b0e205c0b0002e53304c01e03e1180e8d845027c0b8005f05318094e0ea0681e83c46ab001781d1289414102c0d00300e05d02eb640b0002e4be04aa8c2e2b50a78184b0058a78002a205c448260522dca49d109a800d70552e24483715a12234c7c80900023c820be1361c98e81705808d35178154d20008046a402c388820062055689625a200a085805c0e80022902c098148b713a0000b8a414612c448383983f8ba01a04a09c0f1710304480988f4a00802a82302c7441085c0008a4b983a4cc661270140dc0004c173519334098a70f00c48c850094999270130b8058aa07d0900e8002292e6b557c0180300513401d05e44867a6614e6d4000982e6a3254ccc0e053c490130686d41a9411865e0281771ac018189a00707307f17403405070a6a02605d280200aa08cd481631a5502e0360008a4b9ad55f05381d0070d817da507c048c5430a0e004003072b0578ae5579040689989692e028280000982e6a32680202080251108f3786ed109e904008c00229518eac0d0343983f8ba0c900005c478f710e08d280a04d4384c68780340c48c9b50824481f05c1ac2f41b03a0008a4b9a8d02c0e02a82339c22c558472240581381e080940501b507c1701d0d617a0d8208004525cd46ad40342c93c2433a2085340380aa08ca311204e0782003f07c3441481a3e89a8bc0c30d817d2812e06ed15418390a41680820e0040500a83a1ac2f41b05c0008a4b9a8d5601048200909e28c258723f02b19980063a05c478230008a545ad45b21010002d180584b7848068448c6800452a2e662b05688797eb015aa0fd340380560b8098170aa08c3e8480008a545af843cbf580ad54985381a0284d01f4241a00701548906e3983f8ba0c900005c478490960d07a1d3342411a90ad0460c8968312ee4417c81010619403992048c541a9410281282805c054838010d617a0d8002292e6a355703a,
0x20f0028070020000023500400c0200000c0015a00558000c0300020a010178050020015800007a000020007aa01c4a0010080001680603a04c020007a00156c8160020003a00403e4241d83d000cb01c01301205c0380029c0040501139e3746b82d12033d3312d03c09c0026848604c0e01702c0140201b01e064f480200c0c4d00070280040400029c1d004a3c00e0c48ca6a1c204c0e00029c1d04980100202c000e1008940048005f8000020000017ac05820010078010009a0025050020005340380b0040000380035e7b42804a4c63801180c4744658e8102aa280ff8e136a0780c009000001468024d00a0d011027405c0a944038748189770260947a1d3342be4010830ca01c1520e0420918a80d1ac2f401835282050250500340780400051aac00480e01a358c3a1e006ac158ab25660e01783225a0241121b4348650c01602e040090080181182a01d0260780028b12a09c7f07504a2246081c5b2058002bc29e0544a2d902c095351781860d019b154a04b81bb455060e4290210048380681402a0786b0bd0060200028d560abc0d03003404c13000568c0546afd29c0953402b0102f4260b204a04c0028d568c057e94e0e80999f9a81ba2401381603e7084f0d705a9a12181303805c0028d568c057e94e0e85301298d030000002d50464480c0005f204c1f050094050370d617a04c0401e00600266818404060000005c20300601002e0580024c0000000800025a088e8818000c140e01c0060031981002000c001df0040080180020e034068030000ac10821010078004d90301700f0001320201b01e00183c018bd0d01f8471b30068517f8180442292cafe0b01b8040002e40794e2ac02c000bb8183fc1a03f21560a4480f0002e5330042b4156cfc0f9c213c2d4d924b1203746b82d39e0440500503603c0c8274a0a08162680349a8bc0aa690005a908248674426a0a0304480188155a25896880]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_5 : List (List Nat) := LinkN.enc2 3 5 (LinkN.rowFun 3 f_5) (List.range (2 ^ 3))

def c_Kw_5 : List Nat := [
0x1a3e8e000003b8a9c430f00000c398a000000d8263163335c00c370cc2c001c89da3589c2a8c52d2e003093b5f48ca8b4b50ca2800a26880000000000000008c5f38c308c1c00000008be87c1b05c1000000002a08c7c9698b9bea1800a15bdc0e2dc0a84c068325c517c50b4292c620003b1098b2825a14aa04008adf061dbcc00008aa298a2ffbf8007bdee89efd000007b5bb899ec00000525baa00c4894008912b61800bf2fb6e4c352167000003adeb421ea9fc00beaf9be000bdc0000000bd800000009f800000000022300000bd400000007a5b8000007a27d0000000166075070e80088800bd2f3bc800001b7615e71a800000002700000000798008844a0012a0000000000000004a40051c5a79528002f1002f000000418002580e518228827c9ee1f9e8000016508127165e4bbc00bb89541400000c2024580c4d65161e22c9418000590003540d6d83fbb5444110349800bb2792cd63496786d5623a800000006d21d872eb58584000009dc006cd8378e76002ea0000078800305e16ca7522ae9ba000352e7124a7298a52c869140000010249068581b19d1010f8006c0482901f17c570c02522400159af19c9b7807e400933000086e1a3a5df779dd3a0009ce199cae6000009c40050c00b9670001ae9bc0057c00001ad6b21860ae428e6e248b139d231f4009b66c605dc6017f289ab85c7c2fc710e4351ec005f97d3fd422207a2c000b8c004894139800002e26a9a9b8400b800085a6b50000000003966a6a000392df4fcd317adeb76dc69d7c3fa15579db1e4d221c009a5a63f52138c009a1a55ec008521376800849a42f8002be67b6c004807013c005751f2b800154471beda7655c4fa117600b0446e07013014080280c2f40101846,
0x1d3800000000034dd334bd280067800000fa13a5400000002bf00000d2477af8000034800000674000000094d9c5d4000019b00000000815d0b900000194000000013464000b8d1c000f45daf400000000e000000230a0f9000002dc000019a000000003c092bc66400000cf18d1946208d180000000660b600252945570000081ebb940005cdce13000002ba45d72d16b973416d1000338f82653817040d0c2cd09cc3347665d373dd36064003303b0ad1632c62114de001713297072c5b08556818b5001552b08093e4eae1ca00341d033fcfb3d001350024dade4ccf2b692e054573b726b57233a003393d844658f5810a027d341d49e9289000154ad0f49273880d9510d94450f31fcdd2ac6c4ccaa4c8f2325c7acd130ccf1001c6002b21d16f92000ac737cdb35ac19391eaf00202002aecd2ad8060091b33716acaae459119200243cc88f7fc8ecc4f01cd317faaa90aa990591aa240cc1126418f321535496e372a731d51a984ba94ef44400001fd184db00150001c4cbd6d000007f1fb0000000000cb8000013070c000000063b2d000002d23f8f800a9000000000001b53d100032c70aa30032b5388d8f4000032a00329ca0981098d7e8008f0004bf27000275b1c100000002a28ec005363a6300000000a8400c9aa08e400a7e9e7e72500000000000000000000c914c003230000000000c8800c8400c80520029d00000000000000000000a7015c7d6b000000031ec771c000000de9b7000000000a680000000000000610f36b1b7e000a6400c6b19a6000318320016a00297002388ddf7a5800364d87d8008d8008d63400000c6295c5c00c5b157d69400000a4d0e0031400000000000000043692c4c0000312c4400000001ac4162dbfa4690,
0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000394e4e0f00000000000000000392000000000000000000000000000000b5dd6000000000000000e4400e400000000000000000000000000007540000000000000038fe3800e34000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e320e00000000000038b002d600000000000000056c00000000000000000b578a00389e2000000a15691e750912191d21484b50000006d3f2626897a5e400e1ed3472d2b47860038574e615e0780020db42cf980000000000384830e24f4000000000000000000002ab3acdb3383e0b81001a168380b2f7f001d20037edf4000037cdec00deb790037800000000000000000000dde5f19b76dd774dcd59dcb71dc25e9765c96f6fdbb6ddb36bda80000000000000013c2f13b384bb0682f0d0d167dd1969779660b0000000000001d0b2b69b253a73e0a38209b200000000002c7b1b6846ec5d9ec4962c30bac2152c12b45395f664e6560a5765611a05cd037f659541001f64d8f6200000d8760d7f5e00000d741400c0fd700020c120101e000003ec2d008ba0035b20b5ad6400d60000000000000d5c00000000000000000d5800000000000000355000000000000000003540000000000002c0d4c00000000035200000d47500034f,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000399b6798000000000000000000000000000000000000009a75e109980000000b600000000e5f9668c000000000000e540000000000000000000000000009966498c0000000]

noncomputable def c_K_5 : List Nat := unpack 10 c_Kw_5

def c_Sw_5 : List Nat := [
0x12de58c5b34b1943041bb4c052e65608009501d1e79775f6040089ec44a90c61a241de0152088d5b8d480060e566ab95b2b151ea4d5a2dd39e9040801128e598632fb22201d6e9a61a25407e800c1cacd58b8b04eb70038035b83f02517b34eaac0288d606044c7800c1cacd572b651ea4d5a38a6a4040f622548630d120ef00077959ab6526ad1c50296060100113a05c21c549770eed040013138ec0c551090018c96aada5a47f0ffb4a1522bd050040042e8682594b0003192d23f6d04050ec4624b085a890008114cabd920b085e2d1584950b88892505d1a706105e3041bb4c052e65608002ee52d080bc5a08412a0980d04145c2bf0c2090608376980a5ccac10005dca4b251782812a09809e4145c2bf1ec0f4b20b769a0a5ccac10005dca3b1001ed9505a5e53e75d6030b0d8b09082c31400a5ccac1000930bba2861803c032554161954f8004985d1142256160492bb736de969b636a6d2a7c0007443eb0c5e0a04a8459881282e8d386530c1820dda6029732b0400177446b085e0a04a83dd46905170afc6530b1820dda6029732b04001774428410834a59ab3165b82702e01ccb8353e001272c16bea7c0022b580d794f8002a695daea9f0001cd2a01b69295c168531582281bb4c2f25e005b461f2d05a883b46c841a52c3584b056000601e951a93256960032ba9f036d252baca6fadedbcb991260dda617864a02da30f953ed441d9f66960032ba456a42dc8201b69295dbf37c6f4de1bbb9969a02da30f9470d441da956960032ba4364ab010834a586b0960b2553e8e00300f4a80032bcd8682d61a0800652d45ab341000c9da83556820019234f6a8d040032269cd4da0800640afd5fb41000c7da6b516820018eb4c69ad040031a696d8dcc8004a2d29b13990005e5a4b617320004bb466b2e6400520682d3cc608100cd25a72bf68cd81a93416b8d5c5a0826a05487d00f4a8d91a634b6940033db99,
0x11726c4258513341647a9810001f83d00869c9a06f2d31789501031a0541780b8220626655f81b6920a5ccac128826c3b350128171a685f04ed3005b46046d2c0022809c48cb93f229a80c2802d20aa344c2f808aa8d3e92e3d00000300851aa48dbaf708acad1112e36e0000300851aa40daaa5012005b3ac46cc002f50083669a036af95f0bdc001b8890968c42a54d01f42d0bc4a875d6025d0889712da5a53e0011414d05a4157b87079ec68c405a1789501505e3b431c0b82269875d6025d08877cd284a36a0c4cc80b23ad1811b1a696b052e25b4b4a7c0063220a0b4a6a2840654091ab02e6c780033f5107e15e83215e5a41db4b016475a30760d2c783ea6854a0f9a820b5c20383b9870a03540063220a0b4a6a2840654091ab02e6fcd8d0000fc1e80403215e0300004e246141fa3f32eab84108a72661f03216a6342f06e8c54a80a80bac157e02da303b2d20c8578000fc1e86cb564e0178ed0c70ee61c2811d50e86d70b366960002710505a535019235605cde72ba49ac78520e311c22c3a03f028c796080020a0b4a6a0349a12c37ad96342d54f3246800005531a1784d4872540400c41db4b016d181134c582000273b6908f442809879d239eda4d99ad580200201ee4dc920e001838829282548093f1cf0200447d1073d29f8fe0074281e19a8e20c0014a900056040157828058d54e781002241cf4a7e3f801c018fa1f8180028c72a4218002b0200abc1438866a014638d166a648d4060240001582af574405aa0055503f5200db10c18071000560abd590ff63ac750f8b857e9840db491f6684bc90416ed34001742ec9112324a9a22659c804356ce49109e0004b16c2da2544a09104d6a60100103806844c3e09e0003d055000c64b556c0502544a24235200e00c7d2aa2ba36c721911a417439000560a355a2b6052a54b48d416cd2c3601b6929851b97852a000bb0992d85b8b928a996c0c5e254,
0x173202da304d038d45608001245d54514c0ea54170a360001dc0702d13c1f04a8b857e8085092616ed3405b4609a0711b351000248ba9fa5145303a950246c902282627a70cb625a0585e80480141a569c700a25842c0380341c754ea09603c3703d00804e9b0338a100c204b5ac20260b4b11982983e40925705e0900c017044d301e82b06c0f1a680b33a419a8b465821fc000771682ac738001245d4fd28a2981d4a81235c08d80380300c8d8d03990f0344638960ba2384580a0267c06e07a01009d168742161fc000772622ac73b3601a1900a01514ac681405603005c1134c57ecad3c0d746a46c5e2540c4490a60f90401f418ac1038135a8b4105a00016ccb124255450085325c8baad229ac780231e6482ad400021322089880099624af50085c0b48a69500eaa35142d92504899b00a5ae6880c8a92820b8198d01044c40028a5a4534a82254504a5959761521e4411315f200265892bd40216914d2a01d546a280984959200015221c4e8e6000139692d909849d8f2602ce010011a25f25257c0001903ac251a50e822c470e3634384030de464638ae8d62362144c88226200016ccb124a28042992e49296914d2a01d546a285b24151b3032c60c5608b66965e4fb1a146c4740002d51532c4caa5012005630463f2138e084525c7a03682c54a43d34000bd402146a906346345e809002b148d1e22ac52cce0494086b5a784525c6dc3682c5ee2e4d884b0a26682c8f542ed380586c6165a4190790005dc0700f00c46da32c14d0002f500851a535144cb3f85404904c0ea4957c8043ba7700012c254488943b8500b843ba801d6128d282769802da301b6920a45b34b732b04a19032044957c80e63c8384c80f31c5740060e05a41546a8a29a8a26595012448d7c3032c60c5609793ec6851b2f80eea007584a34a0002702d20aa354514d45132c91a032e4fc97c80d0e822c470e30c80500a8a554a1b4162f7,
0x13ce9f0e013d01200595b2a282c20741c34b40b0228b94d0058001752522610187529924428002010b143682c58cb1534000bd40206fb2b3ce700ad86d05846934000bd402002a8b1baca805b4609a0703fb510460301900001c0b571b4b0005d44c2030ea53248850772ea98400b68c1340e07f1d05b12d02c02c5e9a88230180c80000e5c60298401905c0cc6802d2828e89eb4b0005d4280982521d4a649100636d810124ae154331081e2030118440620eda58890961444034e0d013c0a814098afc05b4609a070aa351582000ba8984061d4a6491754135718124ae154060230880c41db4b09022d018890961444034e0d013c0a81409802c5c09557ed182681c2a80000702d13ad45608002ea1416ca030ea53248bb05120240091f6545a03a1a42f45b022aec0002d055a800042ec06ae333a419a881929e70d2d02c2320287612c216a256101305a0003a8292ea531702bd244142482ff008009c8810022bf80f0671863bce78855ac01c01a7e00c4645d82d1a41743904802a050320124ae11c0402705e0900c017044d301e82b06c0f1a680b68c18d5fac10001d414975298260912024024a1fc2e303e9218108c2b8024009190de1380d1680e85f82e34d016d18b98591ea85c022e31760b47309d69c000ba8982448049404b012b657601a2d01d09e19f732bb1708fe15e1145c9c34b40b16107f00023c508ab1ce0011214c208139021dcbd4da55e975516009703f45acb6491ac900e00d649391a25447e99030a0140e8c628e003072b15660b0edafe008869379dd0fe6b502000258489702bd5baa524884b59001c01ac841282163800c1c0b0eb9cf020044e7ac96d0b200060e058415651cf02004513afe55ebfd588b25768e4c58070060184096b352649aa8856a86cda2a9d3f07995f35063a28c9a90e1b215c1bb4c13448da129a37e4985bb4d0d80492b8ff1242fc6e8c5606280bcaca342dfc7d9a0,
0x12f402400b2b02c8e8740ab038b14763080005d4948984061d4a604d010b4d630124ae15422031076d2cb119829894c4484b0a2201a706809e0540a04c57e02da304d6a2b04000980ea5315e2d3802b14092570aa198840f1282700f38440620eda5a730d00540a04c57e0f41583657802da305c03e3ccc032923c1145cac52b68497b06d0584693401669ab040017525226101875298134042d31ba8e8092570aa198840f12828e822031076d2c4484b0a2201a706809e0540a04c57e02da3076308cf938b2d6a0b04001752522610187529813569b626df11c01ac5012005958162b68e8a0b0258a4c8e32e358ccd80017525226101875299245840170300784b10a3a43e0040420e0c680b33612210c0686300003816912210198092570aa1101883b11212c2888069c1a0278150281315f80c046d2da600b68cc21608002ea4a44c2030ea5324884c58c0500a8481167c4e90124ae11c1782403005c1103d0560d81e34d0c8034218916340599b07008402013b4c58c07026b5157eb04001752522610187529924426095610690b625a0583a03f80016802400b2b02cc0962b360005d4948984061d4a6491098b80282c60cea112400001c0b4799801182b40f85c02495c2380804e0bc1201802e089a603d0560d81e34d016d183180d51220c5801a09c02400816610b195fac10005d4948984061d4a6491012cd80f0961b80000702d0fc2f82084602495c2380804e0bc1201802e089a603d0560d81e34d016d183180d51220c5801a0deafd608002ea4a44c2030ea532488091bab180925708e0784b0dc17c1042a00804e0bc1201802e089a603d0560d81e34d016d18b98591ea0004180e05ab187f0263b06b0598ae69cb040017525226101875299244048df6100492b85538c1101883b696301432b40b25cc4484b0a2201a706809e0540a04c57e02da304d038551a8ac10005d44c2030ea53248bab7641356306d,
0x12360343201402a2958d028238afc2b01802e089a600b568681ccb465820003a94d1245d4b91263f81317e2a637004008a7f3fabf12288600e00c9f2a94d4cc80060e51aac15a9043acae413b0200e390c89401ca1cc00106560af0822b6052b5c052d73441954f819086244170331a003c0301600053512a91450b6494af618a3743eb0314024c450376983ed3e028238b040007529a9284cab45001e83f0ab56807026b513ce0080686402805452b1a0504715f89904a02013b4c016700871350bcb05a30d60caa7c8d82d0001d4a68922ea8089428d58c0101c0422441f0218002584a16a2d9254144f38e70fe42c020021320946b11b08e178bb00a026208f822d0e861cf38e613a0005a0000ea53449202250a356a2e05b2130282b45f23146e87d4f80a08e2c12560100109904a3588d8470bcd6d4107a1b80003a94d1244a146ad409812c934853ce0107309d0f4370001e7004264d11095f20946b0c51ba1f53e0282384ac32a9f236038079751e42580401b6920a5cc83028826c3b350128171a685f04ed30059c021c4d42f2c168c0003a94d51a24958ad9406a843e0430089800012c5b24a8941fe248144f3a9636a2d9a58fb6062804988a06ed30628dd0fa9f01411c5820003a94d998264e0009002cad9513d3801145caa13ce1b4162b44d0002f50085169f0e013d0120059591a08a2e550a7c0017a80428b36aad1189de40a071629d200003816af6224420330124ae1542203107622425851100d383404f02a050262bf58203011b4b016d191d0ec610000ba92913080c3a94c50c0240081615c2ccd62b450c3002c9730de1380d0b040622c240124ae1542203107622425851100d383404f02a050262c101a18d5fac601808da580b68c8e8763080005d4948984061d4a604d5ec0492b84701009cb11982983e5a882f0480600b8226980f415836078d35608002ea1d4a62bc12a8e8228b965c5b12d02c,
0x144aa29f9a8c7e85c96cadd450abd7c80742a3446393f402000832b0208ae4169da18e76965000c1ca31581055ee31ced2ca5680c01083e001839453f37f2a31fa1735ec7a8770fc0200449c9ce00e2186db5552c73d63003001839452b056aabc822b4020044f51071dc0140e86024037d04000c1ca295782c202a58daa965682d9a5b031405e58c1a163202da302202e0602b2f66983146e87d4f80a08e2c10001d4a689238023871aca552018180210c80500a8a56340a08e2bf0b01a41c84d6a206da4829732c08a209b0ecd404a05c0be09da61b00560d81e34d016700871350bcd19608000ea5344928d5ec04008a2365e89d231a800a8fcbd8df00e00d531c510c73c63ad700183946ab056aac95d2bc51e411548053246a55493e0000a95aaba05840d530100226e1531863765b8728070f0344029c51b673d6321400183946ab056aaf0823895ae01c3c0c71a41744700020cac15a90405ab180214110e1e40028a2584a8913ab556000478a10fc1e8190af00013969ad45ac48d5080742a805349a7556be045874252670a59563c46345e809002cac8d04525c6dc3682c5ee2e4d884b0a2669a726869eb5c01aa158c0e4f20591ea6057e329008be58f0e613a000f380e6100080e04d6a226416af601a1900a01514ac695f82501009c6b0060caa7c8d8c51ba1f53e0282381580c017044d3005ab4340e65a32c10001d4a68922eac09811cf00a5480060e51aac15aab9050410162f85f0b28001234518394514d2a132c4928d20aca47387f216010011760018c97012a250140259263fac7873a80156000962d45c04a89404d61001c0192128039439ac20261fc7381c09a0140eb0254222c3a2ca39e0198f2773305307cb510642bcf924a092670a59563c46345e809002cac8d04525c6dc3682c5ee2e4d884b0a26682c8f53020117c8c51ba1f53e34e4d0d3c001e700426432a9f01c0b5632f604a020138d6,
0x171aad17c80503a1c82e98f1fac657f0066529ac4781f0b8d3405b465f2a19cc08502495d8c1d641e9943d842276028098bb2743805d02d5f8e1800075bd40204c1755a81291432a0c80500a848582034218a257e0003a97525653c2889556aca4a88c26344700801139c73c029500f001c01aca00c70046800bd4020162b13b43f95a31900a6447215e228164b9b4e2a01e0038033800742eae327867dcc9434f808da5aca2ae2882180d0c6afc9d80a0262ec9d0e01740b40014cbd4020ba92b250890162b1126be58d0c218c5209800511a1c8005ea0100b1589dd568e3571ac51d8b8d5587a0fc03011b4b46c0718400250cbe416a7c630001459930001d6f50081305d56a04a2a04a97e00a032c209610b2a88d81180c34404d558020f41f9a5b1830e3c800075c64a28baad42a04a82804d404be4028720ba63c7e807006b288e0b032a010d50380681085088f03e1717f1c003a0184284802a0503201e0ce0492bb1805e0900c017044d301e82b06c0f1a680b68c18c0691b57eb0400075bd40204c1755a854095051516014390d22a03440002a058ad1589013803bca40100227390480511a5403c000c1c0b15a2b15227688191c634c08488043540e0211220f810c005ea010b50950515b246c001a2026bf17c849336d3c192ab5c20398100201a0204c8715161954f91b01e0300db490522d9ccaf600c18c7c0170301598d0a502a050262bf582d30a1a7c0504708190224a08da59c00001d4a6b180e0108f3800258a316cad42541458100a50259ca48f130e3c80028a408b4d6a202754134d12ab5c23c4001e7004688040990caa7c0702d2244200600029a895453f37e85d56ca2855c80d7e1ea1dc3f00801127201c430db1863bdaaa9639e768019f256c6b4020e640622d5a2f712c3c800032556b84071e70046880400c1c26800db490522d9a5b9958250c819020bea31459581321954f80f00c9540014d,
0x14b0828006320a07ed9238c27801c01a7e3aa750020021c00cce817601e0180014cbd4920b82240a0809001fd6140280993b1764e8700ba0018c82812b386114a79c32d8968162dc002cac005ea010a61800093485e8000e01bcdc16e06b0f6a2c238124ae0798c02f0480600b8226980f415836078d35608000eb8c9fa17412a12d582d111c38d8d2f6594ad00303004218d5f83e036d2414837698e65609434f840c8102369617c005ea010fd0ba09351a0c02800a026064481092562a980337036d2414837732510380040040e01a06b08e0600b822698285011010560d81e2c11361d9a80940b8d342f8000eb8c9fa1740964a8a88955160492b81e5b80198c02f0480600b82207a0ac1b03c69a02da30235c69f145ad051a0b568837698021a5ac10001d6f50087e85d57e2ab004a34042e101c0c806000c64a29fa175096141f9ae301404d4301905c0cd4007f5fe0144281d30e19c0925705e0900c0170440f415836078d3560a3a016d191b023018d2d8c2d006ed31a0832556009468080f4c28168000eb839453f42ea12c282b15b863d6e0005678395882730e08d7080e696c918c0043540640501312cb8d7e2d006ed31469871b80201c0340001d71928a7e85d425850562eb585023018448a4b4b648c60020020660003ae325145d4a804b254490931fa3fabf01180c22459da5b246300100102e0001d71928a2ea5402592a248498fd1ff5c62583d8dc0844ec050131764e8700ba0018c96a04b256a357e2d051aca800075bd40204c1755a8129688440aa03011831076d2c05b4604405c0c047698b04000751305d56a1515a04e58c807006b28e001d2ae1757c88414410d71a7c70ac28482d21881ec21025276028098bb2743805d0520001d6f50082eab511492b51a8d06ba360c60355fad102495d8c2d051a100000755145d5149462a05396c2e3020045719472cc3180288d0e473c03000bd4020162b1,
0x10001d6f50082a024d1b236076bd1a5b1820c675a881b692280820b769a0003aa8a2d85b8b81502e42651c01b6921b0c588a1265e11c0007ea5c0b92e11325da6c2ab5562bc0012c5144a9d5afc140c0c000755145b0b71729962657a2801ce0009612a250ee15004c02805469b52120afc058fb3ee4389a9af582d1800075c64250954842a24a0b9ab15aa7a0020190700d08990a14254d1627d602a807c86553eca9968020b011ce192e5460b134045172cbc808001200492b81e6300bc1201802e0881e82b06c0f0072d101e0181801b6920a5ccac1442c0026b511361d9a80940b8d3405837698d1946afc0be0003adea010fd0db86d3d06dc001b83650f55191a0da0b17a3284d002400b2b15ac9c005ea01000d47a7d00a1287131d03ae34ad33134e01c01af73aa750020190700d08990a24e6682884b3c271d82aa34fac0432a9f654cb40105808e404e19f93d01b41611a4d011804801656cb9500f9000240072d101e0180925703c0c18c02f0480600b82207a0ac1b03c69c06da4829732b0510b0009ad444d8766a02502e34d0160dda634651abf02f8000eb7a8043f400acbc020702fe0d08985014254cde000258ac1592d55ae1349528c406cb4470e3594aa4108640280546989e122afc348766a00e426b513b60100113b12003c2983806844c2804714254cde0580b8cb51d86e382138c68bd2020492b81e6300bc1201802e089a603d0560d81e34d5820003adea12a920b8173560134028db65c6a0c92f8252670a59564ec92d17b4f00ea98a90690ecd416300310cb5c108640280546989f3e2afc1c84d6a29f80cb010caa7d9504720270c078531200492b81e6300bc1201802e089a603d0560d81e34d5820003adea12a920b817356013546a9152a8099680a026c299200f00c000a65ea4905c1120503fc809003010080089d02e33c0d08990914254d80800c641416aad709a7fd950040042e868259,
0x13ac768148fe7189eca88c20200457f0c31de73c3c007006b28e005d0e41200288503a61c3382b06c0f1a680603c0492ba7b6300bc0c017044d316086809e0003adea7e8255463d45dcd4869819214c058c2991182b40485408c10432a9f654cb4010300b006da482906ee658180136e26c3b3501281702f9010560d81e34d0000394580808e0600b822698b04e1a561200003adea7e8255463d42a29ec059d368c1717708c15ad3431a7b03413804af408c104a22f057e000700092e2c0c0d06f012bd03709743a9ec31abf01674da3027698000700092e2fd57800b3a6d1813944082151a61735e02cc5734e000024b88df5e802c5c21f634c295fb4604e6dda60232869f193b4b0001d6f500846e010011c31220e01a06b0f84cc0000e13e29c10863036d2414b9901822849925046c158c06553e8dd3e0550880c41db4b3c212c2888069cc6407806634c284804703005c7c0d302a050262bf016bd1a302736ed3160b030001d6f50082e0c9c020021760641c0340d61f0998001e827cf8800c64a44282d85aa8058cb52386064853056301954fa374f878425851100d397c80f00c240698150281302381802e3e01f0210c6afc0db49052e64060550880c41dac160622849925046d2c05af443ad18139b76980003adea010a318534a10472185301000532f5170448141242d25b4b550120060a0100113b0e00e01a06b0f84cc000f413e29c00632518141692d85aaabd5aa035f28d86a945170afc8eaf94f824c451b76060003adea0105c04caf41a86b86e8c55e8b045b34b036d245010416ed34000755145b0b71702a2264b92f9272c6403803594018e008d0babe4005ea010ac55a02c46c1757cb195fc0186a9e316ed348e945170afd1c27c12622805b4604e6dda62360001d6f50082e05418193963201c01aca3800740305d5f22140f01802e3e0dbb4c0900492bb1811212c2888069c1a0278150281315fac1,
0x130e19c06864028054242bf0341bd698124aeb400402f04806da482906ee641829963001826b5103005c1134c07a0ac1b03c2d8c0c009b71361d9a80940b8d342fb4b5820003adea7e82555a8dd5ae2844781f0b8d34021aa65220d1b83806810800075bd42555a9755a853c28ad3500008e18b013a1fc000b42a8bfd8c0000eb8c8baae057a0a56ca90244140a220e0d20e42c01b6920a41bb4c732b040404702495c0f02f04851179af25e289c0014c1c183804bf47ecffa003d128ca355aab0532b2969800c1c02482a27020044dc81a0de024ae08c5521b84b9fd44e918d400547e5ec6f807006a992008639e31d6b8001c183804a8d560ae95e2b256a411072a90421900a0151a62783e2bf0d21d9a803909ad4516301630745cc9441aa1954fb2a4ac2403f20e3781602e15314240415836078d356087b0f414c00075bd4255469512e6135581234b4c741f1990621102a8c84560989eb4b00ea980e86958c00c108640280555faf73a80100c83806844c85301532230568090a81182086553eca9968020601600db490520ddccb030026dc4d8766a02502e05f2020000728b01011ce180f00c24009257604c6058aee0480600b8226980f415836078d35608000eb7a9fa0955185b0220662203a96495853ec600982627a5b12d02c1b4b700f831332b840730a25e2f4b11982983e40e04d6a2124ce14b2ac6c90013f5e8068270090a811820aca39ebc17f00510a074c38670560d81e34f64e0080793814c02006864028055772bf036d24148377320c00f01802e089a63030026dc4d8766a02502e34d0bed2d608000eb7a9fa09551853d813296040003a92c12aa30a7ab52eab516c85164e0005a1545900097fb180001d71929457a5d414ae05ba4882830a27c9ec03803001839482b5208758ed0292003f97a0c22a2344080111be8200060e5180b1589da052405781ce020044dcb3000e00c69000c1ca415a904,
0x169c1a0278150281315fac10001d6f50935605cd158001908ad2728a0001394c28b0a0b4970a014cecccf692f17a9a97a01a09c0242a0460826e1139071d40007060e012ad55ca8b3ac0a6300fe3ba968301206aa0140002a560abc160282f4025339a42f4000703703a801cea9d40080081c0340d6000070c84562186daf8214028098502124ada90d33865b1818013a2e655a06553e241a080f0aa0492b86607c08c22031076d2d8c0890961444034e0d013c0a814098b049499b69eb18018210c6afd1385346e0003adea126ac0b9ad545a1405500038c3f8050130320b8198d01044c40014cbd45c158248516890282d25aa4a4b61bc0b054ced80a0260656e25a29a4780491f29cb5d4c06553e0c04f32a2026f44f8d302a05032021036d2414837732c0c0089b0ecd404a05c0beafc0000e516020239c364803c0309002495d1686e12e5b0dbac96300bc1201802e089a603d0560d81e34d5820003adea7e82551622c2a65fc02002244278050130a0d48e1b2a1043d0dea8513e000a65ea2e0921120505aab5c26ab0244b61471285b8141a91c3122c058c8821e8000a65ea2e0921120505aaac0ff2d8760a456b8093b056c000e01b4d8d4c80724250072873000418822b05780a48e11e29a4a8c81a6020044618ef39e0240091f29c4717f00700689ce005d0e40144288d30e19c9c01e46e0003adea7a2f4c6d2b429e8b5432a000470c3fb015305614fa2d0e80343201402a1215f80001c551450da4cebfc0288503a61c3394401e0711d0263b00256b86e12eb4c092575a00200db490520ddcc83053201826b512d8c0c009b71361d9a80940b817c1782403005c1134c07a0ac1b03c69ab058c0000eb7a9fa09556ab24050131d87c06e07a2581fd8f1c31fc2bc000b415639cd59814140031928d5a8b815e85051648ca20440cc440752c92b0a7d1381304c56d9304603e0c4ccae101c5100781c4740144281d,
0x116cd2c8319d6a206da48a01aac0c00a3711424c820b769a02da30271f005c0c01e330b053c34c0001d6f514f26a3642b86c036d24608fb3eec0c00a3711424cbc29721c4d45180b68c09d3c34c0980500a84836eb055f8000eb7a8a7ab133041955a395762c83992100e1743919d6a206da48c11f67dd8180111424cbc29721c4d45180b68c09d3c34c100144258c045600d1393846e7000288511a66160b4e0001d6f514f562ad0db8d90ae1b19c8c13ec3146e89a0c03898e1f721c4d451a9b68629805b4604e9e1a6252296558d91ff3dc708d180900247ca7148260174370971840417d1472cc318e788527e01d0a2272708dc3c0d12a0b05a78000eb7a8a7ab156809ccc21940a79c0100840607162a473de368ea13c33e8b40780d0c6124cdb4f3305614f80545600d138c0380074030850900492b8550880c41db1811212c2888069c1a0278150281315f80c036d2414b995820c1353030026dc81902046d2c05837698d191605f0001d6f53f44f001c721910ba1c800106208ad15b1000528ad0ca053ce00804203038b15239ef1b47509e19f45a03c0686309266da79982b0a7c028852a47c001a2700c120600124ae15422031076c604484b0a2201a706809e0540a04c57e0300db49052e6560a2b606004db90320408da580b06ed31a322c0be0003adea7e8ac13500410e1e41900c000c2001008386b845a000c64fd1f99755b2b74942e00a080c038e43223482e872000418822b0568ad8149f000839901968034138d6ab660e4bc5e8090a8118209f01e4001760b6696b84071e70040205d8001c18c804bf47e65d56cadd250805168191068dc0501350cc60170331a00b400075bd4260baa24252660001c61fc934ef13c3a2e6432a9f4ce64d168da3a82402aa5a25266da7ab439e5b4430db6060053c19829894c1c91c2f45496300304218d1385346ed44092570cc0f8118440620eda5b1811212c28880,
0x10040e01a06b0f84cc538d3000038640eb01404c8c9092567a0e189002c11da080f0a6154092570cc0f8118440620eda5b1805e0900c0171f013c0a81409802da30270607389a8b857e084d534c5820003a9731ba41c771200200446f80720233c430db2f45481f02369602da30dd39eb18018531bc002f5973130ad5581ce0200449c9ce412000ee60e05840c80aa90a66302c05c69a1a43b350072135a8a3c102378005eb2e6ad5580951ba028098506a470c0b11965411c809bd13e34c0a8140c8000072d14740e426b5164803c2989002495c0f03004ec601782403005c1134c07a0ac1b03c69a02c6e88126a515a306357eb04000752e6fe0d52dd0a678c5bb4d36a2d9a59e42e8d386a8376988f11e80000e5cd5a0991ba8ac01a2746e790ba34e3805145c2bf00a4740e9873c62dda680b68c09da61aa00c3553c0dd0001d6f51350f8279a98023860000700f00c7dd3b156296949a79f646e745cc83e046084318dd0caa7c480550880c41db4b1a67842381802e3e13c34c02495c9ab1811212c2888069c1a0278150281315fac10001d6f50933540240091f29c7c4d19c245ead53706e12e4280528214e4cc3e00435470c1c0340d6424958aa648209260002997a804a4856a890282d25b0b696e2d525012cfb826532004370975f23f9590001903ac050130320b8198d01047200014cbd4025242af56a890282d25b0b696a9293ec1f04f353000720cc002386003190505b0b696aad72506dc0217f0681ac50a020004b16a92a5ae4a02599802495c2a80c036d2414b996060051b88a126494118440620eda59356300bc1201802e3e0278150281315f80b330d1813a78698b0400075bd45c86e8124ae6b89ab181fe2485f8dd18a5a46a0b66961b00db4914074d1b88a1269e0820b769ab0400075bd45c84c9980a0d484a8b857e70cb6305630560cfb9928c5d1a70574ce038079381b47511c25e53eb48ac8d4,
0x14b8a7c0022329a96d2da9f000884a6a796dca7c0007444652d3c36d53e0011094b4ecdad4f8000e8884a499d33ad44004001323e47cb510002566c84d09ad440009580294d29b5100024e6cc014d4af9a80007fc2652bb486a00004acd70ec1d9a800012affd2a2bd6a000049cd77fe949a3b4f000ff44c99c338d3c000959a8ff11ca5269e0026a09333666da78007f824cba17469c001fd899334669a700012b349fd080100d38004d21265ccb9b4e000fe8498b8170afc003f9132190322bf000fe04acd00981315f8009a024c3186357e001fc09316e2dda68007ec2641e03c69a0004accf0b8171a680012afdd1c2bc69a00049ccf7ee0dc1bb4c000fd04c822044d300009599a09c13b4c000255fa8f81f0d30003f51273345b0b6696001f9899332665a580012afca6503b076d2c004ca12608c11b4b000fc84994c298b04004d860a8dd1cac1000c126ca2c53cb04004d66068514eac1000c0a6b9f7646b04004d460252ca5ac1000c026a9f163eb04004d25fe14428ac1000bfa699e8536b04004d05fa0500a2c1000bf26883606cb04004ce5f67854d2c1000bea6781702eb04004cc5f2438872c1000be2668c518ab04004ca5ee0c418ac1000bda659d73aeb00002224408791222844c06c0db490005c8bb16e2e05a8b61740240492b8002a0520a314c2945380580b68c0004c0921282f05e2540001b8380743540492b84863022425851100d383404f02a050262bf5820003aab52a024ca90124ae1540601b6920a5cc8dd1584d44509324a08c22031076d2c2431805e0900c0171f013c0a81409802c5c2bf68c09da62c10001d55abf97ea34cdb95912a518ba34e0ae4985bb4d036d24501451582281bb4c1208793c81626a0003aab5c64fe02384701009c0db49052e64a28ac26a26c3b35043c9e4092570900540a0646300bc1201802e089a603d0560d81e34d016d1831abf5820003aab57f026048004,
0x10001d40c0121baa741489b4a82b09a85f1f02511c0440001d44a8150ba1c8029870ce01c018de20233c9a8fa3802344289003c02d6800808e0901e82b3c21718c02f030438138bc052054000752ea110e008d1201ec210441085788a0591705089a0492e879c0102d02c4d40404701a2dc698000ea5d4498155120288c99e506acd922c202653d6280c03880c068b70925d07300400470c0b17e1e607c1b9e105619c88985020044678df39e3e802a9538023422085364558f899b3182049a89018002d680290101a02781506c18d8c0890967a0b9800140b840702d08e530000752ea24c280d3008008e181626a21c3c832018b840702d08e530000752ea24c2804b14004008a263fe4fc619300ba01c808cf00a8ac018de26a240e78fa55a0003a82c56cae080044020044679472cc31802a2b0063789a8c00967a0b99c003c73c7d08d12021405855018530221d70460902781506c18d8c02f0304385b0bc0523e0000752eafd4239b701e3e8468902b22543214633415c930121ba280450ac2080f04982202c4d4000751320a4090dd140228561352080f04982208e0b4148000eaad4480944702f0a92560243754ea7a1584d42f8d31200b4148000eaad44c0471782e177a381280486ea9d0c89e8561350be34c23a9e0001d55ae32052a80e18160fe0001480201a02c1203d0567842e02f0304381380e2a8b080994f1024d51d31803894c5e1525a0190040d308e0003aab5c645d54f0163ceca5698000eaad4961755a8b644a94f0a20a414b995820004c17753ab35cc80049a5dd4dacc73200125977534b2dcc8004925dcd01a07320012597533e67dcc8004925d4e89d173200124973530dd94f8004521d0a8a5e4bca7c002272a219432a9f000894a8a976eaa7c002232a2a2dba29f000884a8a8a6e4a7c002270e853cac15853e0011294f50cdc54f80044653d4137053e0011094f4ba9754f80029a1d112a5c,
0x123e5380060e56b7a8049d6200369599da052a40239aa07e2901505e120a58239d70460d8319f13360845b80f46e9a81c8732807841b85847e5ec0d06f0122b8599ba4889a4938b80200446fa080dc25d780d520e3b80281d0a61809003e2984385b02b030000ba0932e63800482c20221405a5e5d0b9ce61e82e62c41f8360c66a81d03514003c298d910a4385b02b030000ba0932e602480a8b57a77546afa520538a6090016978c18b5428948349923500147814003a14c3012007c5307486246e9a81c8b119a6a82d8401405a81482116e008411931200d8318180005d04997301240545abd3baa357d29029c5316a0851d81fd500d30a60018400238612c6a82b288214eb82310464d350390005d049973202a2d5e9dd51aa40a714c5a81404800b4bc584749b42306a8670d814062d1b8180005d17be329b0538a62e110a214eb82306c4385b02b06421c0200272070c5000f2d41d0b40900c6000ba093c1c404eea9029c53028128096489010d3036a2d4501561619505800c645d12622814002d2f09217e5c0588cd0806a82d09c0300017bafd5f0538a62d85a48a44280a026678e800400470c42b2401e003071013ba140941224048004838f386028099764b003c0060e20277428202400494428dc12c0280981905c0cc680003261f85f0005638c946ad40a04a4258000fc2f84e8b00883608c0b221a5c95080e138168769960520081a9151461002d9aa0ea48c0da824ba055431580300017bafd602be15aab1c640255eab351ac117d29029e11c020e613a6b502000168c20011c30018c96a2e05b2b7491050250110f388314410c002b52580256a2d90a20a4838ee240040088df00e4052d0015685b4430db2f40741f1cf3b400d1385351a738108b70604a4ba01253a088818290be408a60002e824dfa02b606005468ac0005d049bf42e20a56181800087c0a8121baa74818ac26a4948114c1780a40a844,
0x10721cc7280503a1807100700689c238012ac1b84b83e298434b91f133612c1482116e0080780606a4542005b06c18cd502a14606d4125d02aa18ac01835000049af82e6ac6f5009058401469352b823111aa72020243781a4f689d0493900a900300fc10c1e09f000c1cabd5a8e00120b0800da56440c23a374d40e48c0d8088434b91f1336a844e05a3ae08c769962464d41480210464c2005b06c18c0da824ba055431580302c83992100e00caa12717089c598ae0120043781a08e0845b9cf5fc0140e987270000499735637a80482c200368a786f5a84a159956374910d3a0d000adef510405237d490ff2a8160338f606e784000932e653c37afb26a374b08621888cc672374d40e4398e500a18071007006a980e82116e34c4402a1ac0e8d51563ae08c9a95444e018a90360c67a0b98010300f8a6000126be0b9ab1bd40241610051a538d401b61a4b42d01552e9780c00b1240801ea731ecc389b0005ee530a72b25f61bcab01a0de024570b31201b84b8a407e6a81505e0300017eaff5f038004a8d29a5480d94a25a1680aa974bc1940589217e3fc101d70466a8a901800024d7c1735624101610051a5397d14c2a8014398e50729a91b8dd2001d46218919818071007006a980e8530422dc698880543581d03e29800049af82e6ac48202c200a34a72fa2981c4a90731ca01c01a2754c34c1ca6a46e3744402a1ac4003a8c4074624661e106e160d50a01207a0b98b315c0240086f03411c108b739ebf8370970300140e98700c00049af82e6ac6f50090584014694e5664d52f01b4683380a8180166d03100029c53038946448521132206083752f01b3e8a4c0ab1632e060059832c02d50a2520d20004997329c53038946448aec6981b2944b42d015622ae0f41734bc0603280b1242fc7f8203ae08c0009329ca48a606f1406a8e62740541780c0005febe146a9229a2409514d23c6407e95a5e889c04801,
0x11265cef51930207a8839e9000779451d68be5584b0f234404c0000e064bf00127c3864e41a91508016c1b063138168eb8233540a85181b5049740aa862b0060ab00f3c20dc2c2a85b69f4229c10de02400b2b08e2e4162682bab7d009292e838c0380300c390e21271703484702116e218c7000126be0b9ab1bd402016954162335478360c602d4ba5c2a80e84402a2001d4c48cc3540a40c000126be158e32bd402016a905f4538ab0961e46880980001c0c97e0023864e41a84019a2901b0631385c03ea7c3ae08c0da5b2ac6a81481802a310000935638caf500805aa40a74a828c521102242a802d45a7803006c0a95418800049ab1c657a80402d29c1c6541462908811214c2ac258791a2026000070325f80093e1c32720d4200cd1620d83189c2e03fc05a5e03075c11800126ac7195ea0100b4a7071950518a414c4525508d8840017a80402d5a8b64289390002d1840325f8008e1800c64a296a2e05a64a0281351ba4903123519c0014c94e0e2518a4226440c106986d5eacb05ea2254413822a3b0dc000031b80106c94828c52836c2380700689c030e438849c5c0d20ba238108b708e000ba0932e77a80488500a0753d81a09c0845b9cf2724f8300fc00e00d138062a80242a0460824d4870b61aa0ac4280107c530001741265cef500905811c69a1b16a3a43131532e851290693540a40d04e08e75c118360c67c4cd82116e03d1ba6a0721cc729e106e16153a231182b40c2af4527e8ec81002241c771eb48869c938b858e0140e8530c03881f14c00024d7c173562024160db1fe5500d94a25a1680aa8f0b69780c0650162485f8a407e0d8318ff04075c11800126a40a706f052000799801182b44e8b0034138220d82302c8869725420384e05a1da6581480206a454518400b66a83a923036a092e81550c5600c0005eebf580af856aac7190091b6af5822b35f453c2394404ca64220d82302c91ba6a,
0x12542a0e59b04fa114e086f0120059584721e0b13414315414070806464318611c334a0093e3410a41c4648251966a83085663402d2f0180017a8b9008494518a414a452bd97cafb5f8bf98029055c09cee94e282010be14110e1e4548770004b1452ae5a47e8289a500e5007280020c4108139424a014771fc0000a9c302c8bcabc712fc00403c420a9350a68129253147f96f0711921a87b9aa0c2158059931e0b89800071c4c4192a104bcc68251ad0060193e2ce18697d121b934e0618629b0017a8b90082eebd97cafc600c154802d24050cf6a2659e02cc98f0242000a3148294bd97cb0060a5414602d3baabc818e200e6947e1201c40008328a70e6b47e02b0060190604a35a002f51720105dd7b2f95f8c0182a9005a770d3afc00403d3e0841526a14d02524a628ff13e0e2324350f73541842b31a01664c7812100e00c0320c34ec4192a104bc40c0c30c536002f51720105dd7b2f95f8c0182a9005a771579ad1c2be4e180f001838b924a518abd6aab529c899692d80a06a036ad5418b388d009002cac2390f05850d8d00b3263c0a02680017a8041462905297b2f9600c14a829005a7715790134e6a9039622de1980c0005ecc1557abc29e64cd50610ac93cf1018000be58028c52a534a180b4bcc314db25620158659aa194840332fb030000bbaf9518abe541250da0b1c4b874be02400b2b2b483134000bd4020169dc1fe40d8d21d04487c320bc4a6885800001257a8041712049f1818012860494e999206494810002e97a8b93f310ac0c00a7c15850c0908553a6648192520453000174126550038031c8710938b81a4238108b727e8049497420e14c1f14c1bc33cc98002e824cb988500a0747708502273c3002b0064040060e55e410ee02c20e040839e9000778ee1d68be214039201c400083104204e1c15807006b287e2961c43b80281d3f855808a7c39e018aa10e16c3541588507c53000174,
0x168203c388c904a32c2b00b180644721432e26a8a0a5e1844a93e84521e6a000b2b6343b80281d00c11d4d31064a84090018618a6c005ea2e4020bbaf65f2bed7e2fe600c15481a700e00d650060f0344a881e1fa640338f60161598d0610017a8041462905297cafb2a0a40160298c118837941444a882706d058b500801139e024ad007006b29782fe03c19c7b00b4bc158309aa2869f42290f35000595b1a2020180c2680017a8b9008494518a414a452bd97cafb5f8bf94802c052770770700d60000709f14e384c51c336e1a88611604a32c2b0a83966c005a5e0301211b1415943dcd28021dc558089cf35a00c0327c682148388c9130002f5172010928a31482948a57b2f95f6bf17f28c058a38149020e250c5505004a32c2b00b4bc060000f413e29c7098a0901c8690070062186d9c30a41a80060e2e4928a31482948a57ca8c2080a4810717a92b0282b0282704809e20c06b401a7c00c002f5172010928a31482948a57b2f95f6bf17f3005200b0138471be0400898522273c038031fa63cd38251960791b0481301a87b90c22c6940127c20eb29a08520e2324d511a00c02d2f14308e43c1626863402400b2b282060005ea010518a414a452bd97cafb5f8bf98029005809cee10238261c338f603c1840060e5f2bec1394f0de4683682c39c46962000bd4020160273b84086e94134a0093e3410a41c4649aa0c2078630c26345040c1c10017a8b9008494518a414a452bd97cafb5f8bf98029055c09cee9e2020045c52d500e00cad2ca39e018005ea05809c810dd36e770e71a704a32c350f7218458d506103c31861141030c90291112549f42290f35000595b1a0017a8b9008494518a414a452bd97cafb5f8bf98029055c09c281dd382024379c10dc8ec000e01bca4146005350cb4010003901ac381c301404c0c82e0666dc541cb0ce003192295f6a315814f0e2b556c2da3f4141591a700003996911,
0x15aa1bcf48f024a00d3f1931c2a304e0eb190003071724948a57b30505aabc8112a250135691c124a00cae8701a4638280aa1e07cd270001903ac9000e1220280981905c0cc68052001838a31482948a57b2fc5220b5579020a0ea96a86f7a2b849498a14a4dc3509e0000c805a5e030198e5071000138a31482948a57b2fc522abc283aa0deec5699203941c4640000d619805a5e0301585f00009c518a414a452bd9578505aa1bde8929906eb0690e85405546b917354324388a95f82100c000258a294ca295ecbe58282d0a2174900a826c1a8c51373260c5528bc0c60d826a370946b47812100e3482e943004148128ca1ae45cd50981dc9780c2c600638c47000c1c5c945299494518a414a452be57dafc606c154882d56a398020024341cc928e82aa35c8b8e632a1a89b97e4922a09b07a328788290251946a84c0ee4bc1c8e7003594404e080503a0600060e2e4a652514629052914af95f6bf182a9104c0b0a09370d46440c9413542607725e0300031914629052914afb5f8a455aad50a0788038d20ba00083104204e30e70a713e000071980042a09b00a026c648492b6a41a89b9aa1303b92f018386c900063228c520a52295f6bf1488505aa4a15a94114e27c0000e33002809909256d48e1991632c90a18020a4078a086104a328541361ae45c3518a26e6a84c0ee4bc3bca4018001838b9299494518a414a452be57dafc60aa44149dd3824cc5380a0260b8198d00003d04f0910018c948ab55b0141001293220110b1941d0774ee0e72aa000962995aab85588512860100100f42c5b4dc0be0ac02c731952fc9243d1942403bca4000c1c5c925146290528a8291052775e8ad55aeb856c22629c50448933330008000f413e29c709c301e00307172494a455aad55aeb611314e0a0480058a5090000a314829454148ab57a83b80000e38e8b8860aa0a05443c0e1624458e19a5004388d68032ac0453e1cf,
0x10de3b805a5e618a6c0c3256206c4b89283348402409820a1914e8002eea4d5a8711cca649e8001c0d8c4a0040045f0bd01d3e000c418870f22a43bb410a42518186a5200994c80109c068128cb03c24d138061dc30005a5e030294005ea012920a31482948a57c82c0e2f59ea4ac5a4b696e291136c64411c860a174005ea2e0921692d85b4a44a6224516ac16a85012801515803380aa8091cf0018388202c522ad15b2b1126d489d80f2ea5b028000bd45c1242d25b05311228b0a0b5501ab00ba520981ce0061e0a801002251cb30c6001838821d6522ad013ab10241910f0125da4105e154470174001742e45c0bb05f02426d2a05f1f02f01e154128000ba1722e05d9fb05d024a744da5420417c7c0944702f02e9540005d2f51720102284f0916a470c0000e15414182a903404308b31934a008301ad006505a080f0e2324350f704a32c0f2361dc02d2f0a51306a87315300c9f18029a620c95081b64ae69cb199918259082864250668f299c2ca3e40c30c536048451022a84101e093044000ba5ea2e40204c85d4e4aa4a1a6d32a9b1248a826c868d80f6594add4a25136c95c091a1642408bc3202f2c6c1b15917866cf884d46ea00010520f42f82b061328094aa8d722e1746506a26e29405a5e030468a0806600002f5172010928a31482948a57cafb5f8c0182a910581bc7309e122d48000f4154140708064648d8f11c30a4094005ea2e40212514629052914afb5f8a44164a929cb602805d04a7a49f1fe1cc174010521946a89025e0946b401818001838b928a532928a31482948a57b2f95f6bf181b055220b4a980b14a2603316f000518a414a5ecbf0a829155e1c4900072ba15805a5e030198e50712f6904de1532fe218c70502260e0021220f848005013502ca8a48f1382000071981504d8c504a35a00d7e0023861846b9176481480060e2e4a292514629052914af65f2bed7e3055220b481050,
0x1058a3149ab10bac142ea8604a32c0f000bd45c1242295f2a2ca614f0e2b496c2da0a08015815026030c0801144a73ce70032027b00060e208ad01629304f198a19aa40e9dcb79df0300014c2f660aa2ca693300e00c80806716834005ea20837c161dc1dc6a5581251e000083104576af4168e724a00cd4ab04383c0b12072ca3e4999a020a1909419a04a32854136628944389ca0cc4808d01e0c2304110671ec5901e00b4bcc95882ea3f6849281b64ae840d50e73a6a75138da348098ad94d23c8f9331c23463b80100f00c0618629b0017a8049775ec3749e9f636e148351370907000380334c3f4c812a218d10602433d841d1380503a4e0005ea01292114afc5fca39498500deb54a62d744853c132b1566abd6902c26601c808df0200457f1cf2b43a81315b22001425104006a91138060017a8048dd04cac559aae2405b0389203405901e3091921a87b9050c84308b2925740946581e1f839860171250668d924f3ca670251040060183300b4bc06192b103be5bd080c1044a758629b0017a8b81045305dd7b28b51ca4d4a8500e239c020380681ac0024c6a6008e18521ce002f5170208a61242295f6a2d472950a01c4a62245b0b696e14f55cb54941203fe7b80801128e598631cf27e01c3c15000a8ac019c055a0030710452aad15b2b8058ac47e02b1f80008310470e41015803270b3cc31ef094015522ac3dc8c00501360c6f49987c4141488892a2788bd5a8673962a1010a10009319da6e0017a8b810453092114afb516a394a8500e2531122d85b853d5712824639cd51171ae554739651f24588633a302410a691e47c99841b0c5364a0cd29d030000960092eebd86e8511dc011368e632a1a87b9050c8a74438791521c4649aa1dc0618629b0004b0bbaf651ca4c289282444113921c4a002d2f01864ac40d80f62c80f1082b7528944db2575405546b9172ca3e54eb0c5360009617751c14494122,
0x120c4b0b98092082557ea290a24280485408c1042f0ad11857c05a5e2006587688f1aa20c3d19424410c2005b3c2170441151620fc429aa0740d48702703026dad0301f01611c0694a80e5298001c00a88312c2e6024820955fa8a428ad51e80113597f0004b159128244491d78d5372068270090a811820a0e00204008a7f3fa6ecb712554c014e291c39eb1801a2700c002f5009560ac95d2bc56a26ceb8201340ec1f17a58c2148e0301f00e529800054418b990412a1bca788a06c0fc5304c042000b98950de53d5a08545600cf219a3805143200523a074c39e307835411000c1c5cc820990baa805d05d00403c4195521425c370091dc1a89b8481de30c080111d4440331ca0e251d430251942a09b0d722ebf80f0610ce3d8e78051ce00d13a1c4a06d92b96240e0748d0062c80f005a5e354540d031064a8406082220a1909419a3ca6709e9331b4750b18852ca3e54e8261280618629b0bec0c0088a0005d2f517210427c5380a026064170331a0208000f40d61c04d800bd45c082298490531122d55c27715aa8c5b0140853521762087a10a278002f5170208920a62245aa771462d80a04a04db2a000660e1b01136c0d1380627699c6d1d404c2500085d004d04411310017a804a4829889158ad55aeb8414ad228e000e30fe49a7780004e530a2d70ad20a04a49d8c81d64407513c0004c4cc00227603cba800bd45c082248516531122d55ae0a56905040080c9409b008858ca0833ba770aa8770004b004ab15aab84fd0510ba0100117c10621c3c8a90eed04291476060984a06a0ba300240970dc8f96d00900247ca709b09441001a2700c198b780b4bc060b88981ee1c46490c22ca495d000bd40252414629052914af65f2bf17f3001b8530389506a40946581e3860642910a2a0002f51704908a57ca8b29853c38ad25b0b69462b00a051c0801118451c631eb28601515803380234e7800c1c4115b2b4,
0x11c05291113337c3347a01b02a97005888214060000e0012ad17ea280e2f40a4220294888a8129036055431580300011422044453c850001e6600460ad13a2c0220d819c435031823e28e494a453da4bc5eaa101c270b809a3ae0ec1f035074438138ed1987842e10a004100668a601660c7486246e1350d9fa3b24f02916016a8503b1aa2660d8260214bc520981ce020044c31bb2dc4949b80511a73c251042621611c0694a847001a270603e01ca530300007060e2e60244aab44522280589217e080eb83b07c4c42c2380d29508e0301f00e5298a41620fc45000054418b990412abf4a82900de4cc9b005094410988584701a52a11c0603e01ca53214008d513306c13010a5e0300007002a20d8c8b98092082555a2293ba3689e1aa2669789b3350603e0bd9a60f0428018020a489c1b04c042764fd22948c014469923521a52a1013fc4f80c0001c1838b980912aad11490326e0242a0460824dc006322e60244aab455c09d148503ba3806d07126c01043879064001840021b03391b84d38649c0d06f0124d8200cd14c0d8260215420384e17013402d2f0182001d44405e0545805aa140ec75c1d83e06a0e8870271da330f085c000383191730122555a2ae04e8a4281dd1b41c5469370001f85f09d160000270505a8a356ca9025249c0000e0fc2f8208541ea6b022035074438138d819c8dc2690d40c608f8a39252914f692f422a455c9e03d020093a423742cc57000c645cc0489504e8a4281dd0e253d6c9221be4d8dd0b315c0243781a148908938803d0548870270ac3d00589217e080eb83b07c2c41f88a00a128821310b08e034a542380c07c0394a60007002a20c5cc0490412abf4a81dd1b41bc9987866a01daa31d000418822b0564ae8142af2620242a0460821782701a14802c440b10003800495029cf54a43d01e865d8b9c94e00101c0344281d8d505b08079c4187b0603e0210f40300007002a,
0x1600c141603e5944742e806178148811332a820800174bd408405a5e2c23a4921181b03418d0400b62c41f8853542354c10e04e7842e2140ec8dc2693706c13010af727ac00d68030a69f0180f80b08e034a5407294c0c03e0017a8b98082e02542900a0262ec9d0e01749f85a2ca0a403c0060e532ac95e2b420aa456cae01a0010010844c04b0f997737a1dd428650e822c00632564af15a02d5b2b80942031682ad500023860005a000c64b809404a0a0194458740002d0558e801404c0c8431220b8198d00018c94cab4522b65701290a41d04580a02606417033648000070520fc2f8328d819c4e5650060803345300b4bc060b08e90bc0a8da06206a0e8005ea490020b82f85f4c09822b4452bf482a8d0e22343a08b4fc0005a30800470c07800c1cad082ad45c0b64281280ca4849296e4541940284a2622348e0030018394cb86560ac95d2bc5684109e810022618b71251864c0e700320273c0060e578ad08202c04e770328100228a9801863765b892aa60d29500281d238b28180394a673c251ad00614d3e1b50ca3e0005ea2e60204aab507c38d8d2f628a239652b40a69f01803e0017a8b98087e8ad5f98650360554b865000881142222a24f0452140ec4d81b04c04234c00173532255142b426e461198e9016a28cea794ec9751b84d354330c49e10b80600009544234cd505b51c65cfa018000c097ea231141946980b3063a4920622c02d50a0763542291b84d0304280029912a8a15a2fd4408889b00b52e5847491846a9700c01b02a6f82d8b107e428002996088a15a2fd4408883788a016a5c490bf0409700da8e25a168eb83b07c4c48e00302a6f82d8b107e214d512921c09cf085c4281d81b04c042228008181360c07c0584701a52a0394a62f02ea270a6000495ea2e60249993305460d4996016a7d0cb8001c00257c2fa604ad17ea280e24a40d81552e19494800012ad17ea280e2f40a4220,
0x1256ab958adc4457ac2e8dd1460a04402a21c09d2a9000ea7842e1aa2e4434f8a390920f80c1880e234d1b84d00025569aae562b72f5a290220442c0003be00c0185800041c0e81d0b0000158060840d00200e2ae0580317f14223c0f8081f02f01e0670ba0f835000c1e160050022ea464b39491e20002983215e0100715702c0182f8580185305e03c0ce1a41f324042003078500d45101098c0103e00e25307c7147d16b1020100715702c0182f85800183c280950d22f01e14c0180c83ca530381fd6100229e204031c51f4770000531e65f80f86707c0030785024a16078967014008ba9192ecc90108790180007aa17008038ab85f5c214c2b8580ba5302c8b817804c0b0064700f80060f7ee19c050022ea4640319e3a096410800c1e1409385f008038ab81600c6ac8a0591704883e04301a2dc1f000c1e24c2885d15e3c4a480c2982f009a38008740bb00a0045d48cb2a00014ccc00e2ae4981f01600cc9010800c1efdd6a8500b06dc1095912a190a319a0ae0889303c07c0009409902604c1080040a008010210004b40700e0420002785333e0f80024b0727441f0004920b41683e0018cc10a5e618a6c0c00b64ac40142100be14c560212700e40017407c0f8b1999182088b203c20a1909419a3ca670b28f953a17c2c0ac04219c00174c1c0e41c83003a03c0181219e044e78674a62f02e8de04255000174c1c5cc2c0055625b80002a72a0b236abc060040c31bb000770ef1d68d8048988301f01611c0694a82f08e9540be2b0090280e63c00784a20800c6f0210005d30702d0ce64cb19992ca3e54e80b4bcc314d81864ac4108000298abd5e17702401c909401ca0008210672803c020022f841c438791521dda08711926dc0786a1ee4308b025196078090a839619c88985020044679eb286b287323d39e6a88d14129ea688788101697992b100508400c30c536058005ebc1c5c8bbaf65f2bed7e2fe,
0x121a7c51c84907c060000952e44a96e2025628a40380703a1e0688002083f9c485d454048019cf06001807aca0b0074002995780b02a8dd1641884402a1ac0e8870272001d4f085c3ea338d505d1148503b0360980341f05503034d1b84d00025494a9951ab6180abd0da374518880544003a9e10b83101d10e04e34d1b84d000254a6071448ac43480b5d2735312e60422c41f90a08016c00220252b617ea226025303785d03696d3c8154b81002d8360980341f1f52304911b84d3540a82f10e04e06000095532a356c2bd29a154068431441c8e701d5941301b05d0d20144200630e354478580f601007038068109508530103e00fa380aa0f80005112ab4c9406a1845443c1010b0000162b1052a30818693540fc5201a09c1d4af88c15a024008ee1d44409017d2649f04098c0d28dc268431441c8e701d0ce2290a07626850900011594bc02aafe00a210031871aa23c2c07b0080381c034084a84298081f007d1c03e3c21700c0000a2255699285fa4082e80703a8549f800208401c80115587b8c68bd0babf804b2b08c7e42292e5460b13414226819c452140ec1a51b84d06c130068431448d813094002204b581100a210031871aa23c2c07b0080381c034084a84298081f007d1c03e0001444aad3250a342a862248c00130940020a0d505b0802642a87d042060003045a64ad452d85fa5343480b4bc4003a9e10b8220b00b54281d85182a21c09cd517221a17c699f14721241f01800025495ab1444b70a606701683d329d6278084850004404ad1114c45017c3682c5a8e200381d5944046f81000673c2c00005876af51b200a36cee05d0dc25d3e009002834ad05d2685090013f1148503b036098034218a21de30c0381d5944046f8100063a88817d264014031875fc1ec6a88f39e1604200401c0e01a04254214c040f803e8e01f0000a22556992851aa2c0880b41e994141d6278084850111a60004aad3,
0x104075c118290341bcd501106c18c870b60101083d8fc44e160e11a314410c068b72bc4502c8b82844d024974428948c21c9430ab9141fb0567841b81f11e354071112545348f0090ce1b84b805108018880ea04c250be932018530290830ee2e8bb8e00420f80c0000a24ac048e03baa34350350744a4002fd568b557c0091c0c097d0710224a4f083703e23c6a80e31e698e701d260520418771745dc70021428948c21c9430ab9141fb426014031101d4098ec17d264030a60360c60d41d1aa022240f417321c2d8040420f624d138581085388f8a20860345b95e2281645c03e0a42cc57018000144958091c0775468df0ce0fc530a006c18c000935685314906f0221b84b8c202000d131ff02259863005456074e000639e0240091f29c68ce10fc46c204878935941600002c568ad95c2b100e17c6994a1326b81009c0b475c1d80c3540b06115100e014031871aa23c0fa380f6108040f820e5f165058108010070870f22a43bb410421a85e15907c2080c0000a2248290690bc0a86b03a21c09c00095562a343882c01284d090001c0369b702b3540fc5201a09c02400a133f68a19a2e0430724c225423c5353e0cf2ac00ce78e20561d4af92a3203f42e9072f819c452140ec0d82600d086288391ce03a1e09a142400045650d100a210031871aa23c0fa380b01ec210081f0010070870f22a43bb410421a8411e10b82f0ac83e0300002889271201cd505b0802341690e04e7842e23709a4d8470e31606546985d00eb94e49844a831c388522042290a07606c130069f346215436b002362ec109d23e28e4249345c86345e809002cac231f908a2e4972a30589a00b0830e0108040f81785641f018000144491291048a57ea5f206002f500852e0b47f8073544542f00b4c69893213c0420e8620e10b00e4850071a64381381800025494a8d2e44a9112dc404ac43882a1463842c039188094040f821c09cd5172,
0x155e17d2d0014f833ce796d2f40198e92332c7841b9070b07680e8450862981f8360c628c8a90e16c608e69f1336000a7bf59532adfb86f55e24c2927c1bc89c2c000516414228e3634204b5a275ee239652b40b000157ab5560a2821b24042108001fb05670c108420004ac08af7634ad02c0fe264030a60a322a0d40812d0b44385b00823605841811134080eb8230522440200e0ce6ac8a0591704883e04301a2dc2903e3540ac0c0000a21095a1be19a2901b0633105c03e8fe264030a61d7046bdc2c0c4036e50e90154b802d318884c86bc15021020624661e106e07c479db4fa1145c9a8002cad8d0910300d41d10e16c0208d816106010071ab2281645c1220f810c3380d16e0f8290000a21c41590a5040011422029e0402fb975b0e1005a0f1107584c9af0540841a83a21c2d8040420f68d85104301a2dc421aa02075c1197d264030a605207c9f03502b0300002892b0ce9782f92d2941680c00b1242fc3e8ff134080002f7256ab94506f0209782f92d2941680589217e0a07f89a20e080eb82335419c870b60101083d89321e5788a0591707841b81f11e3540711130a040019eb2868f4409cf00a018391ce03a378808cf0b02105104301a2dc290160ee2e8bb8e00420f80c0000a24aef582b0123b83784e034044d506721c2d8040420f601caf1140b22e0a11340925d0f083703e23c6a80e222614080031864c0e780500c1c8e701d44e404158010b02105104301a2dc290830ee2e8bb8e00420f80c0000a24ac04dea0d4b602f989198028010bb2743805d00b2001d4440993ac0d41d1af0540840012b5aabe17d0710ce17d19a3419c8dd3501c40a865239ef1b4750028062203a8130942fa4c80614c1326bc1502106a0e8870b60101083d8071085788a0591705089a0492e86a8088a20860345b85207c068270090a81182086a0300002892b012380ee82b07e298148360c600049ab45201bc0889a,
0x156012c338090a8118208be1b81380d0b013a0345b80401c04443879064030000f212cb84298420ae5301f0005a802470093406ac4330f10f20100701105c6781080008414c89167000b4c912d63fe17d1694c01a2dc2497407c06421021000fd0048e0126804291ce1c8710f01cc3d05cc4700500c1cc0785208e2981f8360c6608e69f13361808201d08a0011494f5a8a2c048e0126abc3784825e2f40485408c10425ac801c3b0000f212c0280101905c0cc220211b04605904801a2dc249745c214c2b94c07c1081580045253d6a0091c024c37ab157a1480e0d722e9a91b83e0008a44986f60a1212d1cf2da2186d97a00c41c2c1da03a1140028b01238157ab5572ac023a5a0029f0679cf2da2186d97a00c41c2c1da03a1142189a04075c118a607e0d8318a322a608e69f13366a81d03521c2d85e03c24c3b4290f80100f80c000452530a794828c5296a8315ae98416a8613c000298aa0a0028010190840b81982105611c7d8261280040b013072330028063e0b282c0070946b40e81e0cc5bc189691a8664d924f296c891019c0902600a16a12a190601710a2a70a319a0d82f05b10e0740d47c00807c6a8338180008a4a614f290518a52d59561486d1d40024ec299061f2350cc83e0849f00b0130002654581e1b47500093b0a6350cca7c02c1487d8390140080c84205c0cc1081305616c200950c88b0c59061f24682c01737e2a00f06118a364360bc04675c1009a0be3e00403e0008a4a614f290518a52d59561bc3386b0e0c68a08586000e4000420a627c53a3604c250008160946b40e800452520a314a5aaab8b91295b0be57da035f8c14132b1514148a091a2a61607d9de49a0e40b9bf0b61004a8643ee7e0f325745862c830f96340984a00102c3f9590001901c0690530625a46a1990c23146c86c1d6028010190840b81982105604c5e05206a07c540f80100f80022929853ca4146294b565586f,
0x15a8a2c161d70b42701d80c0ee07d1c065042071298bc0261b8679aa05815c0c0160840f80022929853d6a104bd61ece701d1c8710f01cc3d05cc470a607e0d8319070b0268101d7046000a79043b81bc4986e0880840406d01a2dc249745c214ca60bc0441b84083e0840580022929853dfa104bd61c41613d29e4100eaa90b00b0c61230ea7842e1b316a8503b0b20c48dc26a3c000530a790400e1c44a86e0e603c5906246e1349881d0d2a18918753c2170d98b54281d84d0723541684e1d70760300c07703e8e03282103894c1f06e08a2f00f0480021080022929853d6a28b0137a83c00401c04443879064a84298005a8b589404b5a61dceb9701380ec0603e0008a44a87179cb483909b0d2a19422480e4a219ea713f4764c22540140080c82e066084158b20c48dc268a619a6a82d84006c1300689d160068270090a8118208770001082987100207d1c03e0300011494c29eb5082009bd42549486e4846e8771e0572014ed04b0426090310d3e28e424a044de4bd088060e603c0e8b20c48dc269aa570a44f40800b23d4d60b315c0240091e29a76c3906e12e000210530fc2f81f0180008a4a7ad4208026f5095252a343b89b096084918753c2170d98b54281d85906246e134530cd35416c20036098034938530841c03501a0de0240095c15a230c003e0300011494f5a8026f5095252eb83906a0fc3cc002d40123816b12909a1c4f083703e330768f30d41f8001122100280105205c0cc220210da0345b8492e8b84298570840ac0614c07c6a81009a0e275c118180008a4a7ad4516024700930907841b81f1983b47986a0fc000338660140082902e0661101086d01a2dc249745c214c2b94c07c108159aa0900600022929eb51458091c024d5787146e9a80e03e19c360002291261c57086d0125702304117c2b446180000024703ac75c4a4350471161d0068b73e49282497407c001458091c024d57a03,
0x11100a8b00b5000540a614e5f0be9810710a21a01600807c0d405a5e0ce13c169aa0a20601e8004525304a06904415c1f0bc0d2001148940e2b501683505a0011494b5aa13c2a8660140080c85f018b841982b00014c38a7c0f80040b04f4060842b94c01a2dc2497407c1b4210004521c449ad40d27841b81f07c330768004521c449ad709e7841b81f1983b4388000aa1993e06e002058050020320b8198440420203680d16e124ba2e10a62d88702a1105305e0310282602783e0840ac002291281c4a38672244203380c2980f80009351638004a0356012c2a96a12a1903603e0013444c83104675c100434bc0601e8bc04415c1883e0008a4a60940de1440589217e3fc00150298539e78430d8364628610482f0119d704024805a5e0300bc0403e05a0d41e8004525304a06f5aa0c4360d918a184120bc04675c100923540b03403105e0b41a8181f00202a83e0008a4a614f07a5a84a8640282603603e1782d88703a1f0001faca97aa1c41616a12a1900a09809e1b01f0bc16c438150883540b00c0f8000fd65494705e6fc9303c02e3d81e86c07c2f0119d70402fc7c0007eb2a4a386f0581b06c8c50c20bc5e0233ae0807f9aa0582240c0f80100f8002d595252c16a9c28c668289710d80f85e0b621c0e87c0007eb2a5eb871058130068d06340d84682d204438138431341c86a06e03894d7b8581046b40eb0004c250008812d61a5431230ea7842e1b316a8503b0b20c48dc268bc04415c1f07c3541ec160180008a4a614f5a81556301d27a1602a80070ca65582b2574af0820820dc1b4a6000452b51450711261f02189a04075c118a607e0d8318961e46880100c5f8038088000a6b8c108422982f01105707c1e00022929eb514506f0f61684e0d43ae0ec3701c4a60f8002295a8a28378950f0c0013094002204b58e815600029ae30ae4d41080c07c108002d4514b81f986e4f81e03d8450008a4a614f,
0x11280041404e14a0b02286b0482f05b10e0740d4d50140303e00403e0008a56a81700e128d681d1d63206a19914e27c4a86445c71ca319a46092d1019c0a044c3831a04c2500082803c2941604500014c050020321081703304204c5e0b621c0e81a9aa0280607c00802e0f815800452128120e86000f40082808a07d1c0ab00014c3282103894c169aa0280601f0420008a4252d402e158a91e82e6328128f44bc0602427c0fa0041403f06c18c490203ae08c5e0220ae05c000420a616c1f04008a0011486f02819c2a0412a47a0b990e16c0201f0010342901f8360c62f00f27c0500500014d0de25026ad502e1598d0261280041409113c254320130c23146c86c07c2f0119d70401f40014d0de25026ad55140511b0500140088492b1540acc88950c8064210212a61607db000720bc1a8240bc13c628d902e6fc9303c0280c4fb9f83cc95d1618b20c3e43631a04c250008280e004c5e0233ae0803e84e0100f83584b08a100002290de12c2d80401c0443815206c18cf417321c2d800a7c0500e01a0af064030a60bc03c0f80014d12812dfabad5161382b1523d05cc650251e89780c0484f80041403f06c18c491df5c60842114c1780882b83e080114002290de12d6a04b0d017d508530961381e80103e8e00e2534f80a0228780103e01f0004521bc4a84006c16c2004c01a0f8002290de2556c04e3ae1684e03b0180f8002290de2556904b0e21941080008414c000e05a8b59700090940f43527c0020583f0f30001941081c4a61a03c0080be031708531f00eceb8200866a828a5e07a438139e10b88503b01803e8e03483e09c10800229298114dc16d00a018301042103b96301d0961042a0670020685809d4f8058458740140080c8420421dca4912056114002d45aca2d699fe5b212c341aa0b61001b04c01a0f828a5e07a438139e10b88503b0690300011494c5b01380486f09c000700de6d019c05983,
0x120c3e51b0501540280102e0660acc8b1a0e01ac4a864178530060325f80393e01601a0447c0080280f80c8420420240004b04a0c85780401c0441c0340d6030a60bc0263e00401407c000259280121647a981008038088160020e01a06b1702f00f0265b20247c0080280f80004b012034570b33583d42c8b80ce0685809d01a2dc0200e0220e01a06b15e0c80614c178078130941f00200a03e00012c048e00121543327c5c60040b00a0040641080401c04443879064b84298422ce5248900c2982f0110570120f815800096b500a0200fa75c1dae30429f07c03e0846a8311246000a01382c46e1340c000096b504a809354024698250280041402c03000025ad412a024139d704010cd505121c09cf085c4281d80c03b0181dc0fa3802e0401202a1a60f80004b5a8254a602c278091458004405441500b4c698932024042000a71292985400bb9627806d2d8154b80601200a0040642102e066084158004401bc9494d0123b03980f00a31c2eb1d61e658af88c2b87842e0060c04100e80a004c119c0591007a0480b315c19c0d00944e160c40c422a1780b90e04e06ca505a02a970219ae020090698203ae0ec0607703e8e0d50140020609610b0fea800701103894c1f02b00012d6a0950137a89402500ab18458060e603c7600a0045a03a00d0980d81f8a407c4b08582b0c04100e8000962548206f92053557ab0520024238261286200d94a0b40552e08b3e49284b0dc0f4110108494727c4e6a7525e2f404846084028011680e80342603607e2900d0670a8104219ae020090698203ae0ec0607703e8e0d50140020609610b0fea800701103894c1f02b00012d6a0950137a89428c02e0242a046082178150ad11857c3a8512787d0cb81004834c870273c21710a076000254048e00e2050048010a81182085e054438138ad11857c3a9e10b8c00141240c48dc2682d02e6a80a01808a001148240261c18d026,
0x52980102e000001aa04010c0a02800e75c1186201a53c408020328dd350bc00005c0c000128004098160002640000b2c23a4da06246e9a80b9aa04010c0a003002000081d70462f00981603001c00094bd4008290b621c0e86200a004678211d0042010070165ac75404ac60227384700801e89c2c01d3ea3391ba6a02e6f8668a403c0d8319aa03806d2da7902a9700c024056000703f3126024a68033727f40287302400ce785806001800395578a415a82c0100e86201b4b69e40aa5c0484385b0080cc0f8d501c0300007009301253501ab10125e8031081e221c0200e022058bf0f33b41980400a0041482f80c5c214c210b621c5481b0633d05cc20854506acc0f8373c21d4af88c2b80f80482b6268193a92f42219c0d1f13361cc07a270b0074fa8ce46e9a80b9aa03806d2da7902a9700c024000381f98930125354881e1662b83381a05201d3a1cc3d05cc000e0126024a686f0380700c83e0010000b8ab02e024002e0032a800701102c001dc01772a0240da5b4f20552e018048028010190840b81982105605c038140004a40b28a054000a88140289f180000bd424c040101d02ac048650420401284200024d452990280a89685a0861f4038203ae08cd506201a8dd3501c07c06000093514a6570810016bacb08e92486d003800532b85ee00d0200912e80029e01c280070946b40e8eb1903505389f45c71ca319a46092d1019c2261c18d0261280040f09113c254320570440f80480a0040642102e066084098bc2980ac00094bd4fc80000008414c12800098024ae98e1ce07543b3c3cc95cf9a4e]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW2_sound F_5 c_K_5 11 c_Sw_5 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 3 → Bool => f_4 (insertBit ⟨3, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨2, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨2, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_3_eq]; exact lower_3)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 3 f_5 t → 6 ≤ t :=
  LinkN.size_of_unsat2 3 5 f_5 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨3, by omega⟩ true
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), (fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_5_eq]; exact lower_5)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 9 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨2, by omega⟩
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (1 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    7
    (by rw [f_2_eq]; intro t ht; have := lower_2 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 10 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ false
    ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (1 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    9 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126180__k10.Helpers

theorem PEqualNP.Outside.V_meta_126180__k10 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1089804946106155795 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1089804946106155795 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126180__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_126180__k10.Helpers.lower_0⟩
