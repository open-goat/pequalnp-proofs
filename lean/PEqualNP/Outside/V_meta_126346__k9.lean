import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126346__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (16493559404386582698 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (3722269962 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (21842 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (86 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (65362 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 3 → Bool) : Bool := (246 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [0, 11]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [12, 13]⟩], 14⟩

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

theorem upperHalf : HasCircuitSize 6 f_0 9 :=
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

def F_3 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_3) (List.range (2 ^ 3))

def c_Kw_3 : List Nat := [
0x100000000000000018e000031a000000000000063316000000000000062b1200c400000000061ccd8600614000000610000014002180000003078200074cb81002ec0180bfdf8010b13df6f97b85426117a0009a0e00000000179bc5dc01060c5da0a00005d400000014a080000000000081c08005106dd20200803fee6ba002e40f727f002e370b7db8000c7edb4016c003f1f6fa002e00000005aed400000000000000000000003e40000005a40000000000000b459ecc00005940000000000000003e2c800003ddec000058ec4000022ac20000225eaf4005816e000057c015eaed7000f37956c0000003c4015a00000000000001e000005640000ac0000000abbbc00000000110877700000ed5b55aaa0000552a75200000000000000000000002a2000000000000054000000053c0000003b29d4d00002981ca5bac0000000000000000029400a480000000000000200000000ea0000000b500218c800a4000000000000003d00000000074ba000e70018c78e672800014700214008405d19c945a200000007185876b43105c2a1b002cc0061712c8c08300209c20058d0e8400003800141002c000810037c0000000ea80de003740000000015edc004fd5cdb002b4a039002b27c8055aa89e38003689c7f6c9f8fa37004f4007c3d9e8013c00134f27800000004c002a40000001de76d80000000d7541d800000029c6c5f00002744b250d67200530c05e34004e26f3600295ac00000014800004d40134004cc0000004ca62d500001a85e984bd46d35104820490080c142e010180a5d,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f97142759734800000d0949047120000000004b65800f080000a0000000000f077c00000000000000000009deeef73b7daec80001d8eb80001d6ea803a9d300748000000000000000347a3d095ca85a2c11f3da0744fb3d9dce0000000000073799cb949cce45b66a793a000000001cae4f225127e3c99992538c901dc60048c57224e715969be270f84000070781bfdf00001bd2d1c1340000484b2994c000006fde6ef7400000000000006e40000000037000db8000000006d80000000000120000036a000000368000000001b3d96c40000006c35fae0000001ad006b00000371608c0000000000000000000022c7c000000001944436800006c000035600000003c6b0000354004b95d2c000010c00008f0000000078ccac0000324000000020120008800001409a5400004a6a7500000108d400d39563a00000000000003223800000034c938d8000041000034ba4d180345a18d0000000d0248000000150a6008ca463000cfb1c81170045b3cc600314659d0c8022ac4348022890000000000478fd8600000c40000ce0022712cda380000cd003322acc0000197000022200610000196004400000000fb2a00003061f94870011a00002318193002fc008b002f85200116497b0d000000021c8800d000006431e000019c00000000000000000000bc,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f40000000000000000000000000f3f9bca000000000000079000000000000000000000000000001e3f10000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 9 c_Kw_3

def c_Sw_3 : List Nat := [
0x10d01f8638b000080404a0c4a29107b8b3002664090b304e4d4d611e290198521c9090160e41c705a260068e42666c40006e2322882e09730834cc194e090160939261c6020d680133215c7512e01a09c510d23640003711915e3907590b0b825cc08a209016093989260390191ae002664090b3358498068000dc46457a011a4004cc81216609c691ac01038c3285d26c6b40006e2322b4998480b053cc39503184cca386a23e1704b9861a8390191ae0026642b8ea25c6c8e300d0001b88c8ad0104d82e06731e638a20582a2260004a80108389702d25c28869000164aac9a82d26e4d89a800164ae0a88482a6548a88002b8d88a200133210c749b0010510d68000dc45ca1801332158741af01050cd68000dc454a3001332158739af064518d70000dc44cae0bf0682700486f2501684e800994894bc95b01e578ae95c2b6000c020f7085f4028ca3440e44787d0009142624c1ea5bc028ca22e13c4787c000914262481e6598028ca18a0dc47836000914262461e257c010cb2527384f0cd39a5b80004c33644c028ca3465988995f0009142624c33e494028ca1203d4898b60009142624833a284509a93ba770ed9da3b27a0ef96e000718921bf2dc000d292337c5b8000fb1966f4b70000963280b010358000d38cb0e0034230230026643698a36401cb78a135249492123134328bf17d35a0027696e028040d600034e32ceb9d53a67a01197d0026644b10235e01cb71ad0013b4df97e020068001a7196758ea1d23a27a0d6001332258809af01c2e4d70009da6f4be9231426a4929242fe5f8be89a19400276bc83146e8c50004ea6c8dc18a0009c8d89b7314001389b036a6280026e23e47cc50004da6bcd998a0009a8d71b0314001341ad35a6280026735870cf40003926a4e11e800047cd39c13d0000369993767a00040a3146d0c506e1346b0d891f352700dc9a73786d8cc920194710d79ae364002879e8,
0x11684944486b23e0340b014034040d60013323888a82a0003e25499f0983382f8692d4070369b2248014650f600432c6796e100338b40001f03d8cf84c0d6388b603a1f84900c80034e3880b014034040d6000230910378891882240300735a490028ca23c0007c0f633e13034915234094649b0248014650f60003e07b3a3098be4358ce1041a4b481c0da6c8028ca1ec008658ce22a02c099ac2481ccb70001f01ac7b19d2400086587c06c060000f84883d87a04d22a0d80c11300432c4f0cd2dc0007c2441ec66c7f011246740e792a2525b8001a21f22e47f8e5048000d386222a108d70471fc050081ac0462e4001a21f01bc8e3bf1ea5ac308fc048000d38e22282d81b0103581888a84235c11c7f0462ee0944908000432c398ce0462e4280901ea004cc8f603a05c718222545b89211f000124261a233a460ef120326064800003443e1df86f44c454010cb15e248128c93602b86d8910a2258d79240003d8358f80923d8010cb19e5b827115112018039ad0704607b00c01c6b8920000983e07b06909267c8f13525e001558f326a260910271e60449188818602c4a01535844c8f00a010018039ad018038d701703a47c920000d246c048493386791192600432c5592d0721002785306e0fc0022548e9252680909a478001a703c06450016028040d6023000024269bc3881bc7514923c6c40099900069c019e8248288a19462b80011706a0dc390010cb1bc18c3503908005c0e91f2821501b0181c86349a03a166198520260886c4058943584900011b40202458869622348010cb19e5b827115112018039ad0704607b011246220798c31c605c0e91f1b21a08980c01c6b892005194348002014101a511a441ec130720dd348594010cb0e6338b700049a3d8260491f0674718d02dc0449196734205c0e91f1125806211300432c5484e062018039ad0703180600e35c490002080d23d8260471a4014968ca,
0x12b82d8008fc332310004a91f03d41c0090de26c6b10f078254288911b66bc1a8c00760c84f95b014020d6804132238be8590e019c3701b08a0702088200a338650c6070030071ae364000d38033d04900694328c5705b0011f8664620009523e0788ed01e164908861da2f4ad870014020d680034e00cf412401a50ca315c1f80025486904a2d82703116c318000f61f091d248471b2030cf16323a0ec6c8ac00a3287b0cf2400a8898ce00069c019e801a50ca315c1f86b8920009523e0358c400c310b08c80146b4920002361ac239a34482b00792110c3b45e8041586440a812358238be8590ce1b80d85736456c3800034e00cf412401a50ca315c1f80025486b44e8946c80927026c1782e04227c004a94445e0158ac00432c560380003d87c0f25e62d85082a09a0540900034e00cf400d286518ae01801604cd60011f86645b1240012a4268ce00432c5580a010000d38033d0034a19462b83f01503908005c0e91f09e14c0600e35c0dc1f80600e6b492000952134348b62582d8440ce00432c6c83a00069c0f016028068081ac338224150ac0701486680d1ea0025486f1f80086596f1681ac8f95f108154d680034e398150d02dc338b308919a0340b014034040d60009521bc260f500432cb79052082143591f2be2e07e8830aa6b40c9240003d837a450983e07911b1cc40031050248064001a71cc108d7016028068081ac00046037a4919a0086587d0f80d8000f61f0bbc508f5172398211ae0a02844480d19e44c669240012a4379a219c458270021962e43996e19e4ac6702a1703f44185535a064001a703c0340b014034040d61240012a4379a209a3347a81e0026640980b1fc6b00380607e0dcd68500a40e0010cb1722786696e226490001a21ec66c670f503c004cc8130160603e9ac0880982a142362140290ac00432c1512c2563385c811246488920003452a4ce19a19e41042905248064001a7,
0x114c010380990121cc4c07412e268068001f28bc2817028a154d68b822c4f414049048000d381e0325f02390808c41c118f90026640980b0301341002e0081d03808e35811013054102140069243620007c8d112e000d381e0325ec121091e403c3795a2221e06609d0b011c7d8461f408cbc90a238380720130160602682005c0103a07011c034921ac0003e468a2e0a03fc7284235c140120cd0a42b44585e1c82343b813016060268200660103a07012e034921ac0003e46789a01e1bce61cb3944a02c0000543544c04303e6c000819130190498b207c1ec838260a82048904c2ea5d88311b1be0a4259743320740b8401bc3043b00d24847c000f904e34c4c8980c824c5903e0f45c880903232370840260a8204890780b20f45380e35c5cc0605327c2301a80d2480007c8271a2238001a70067a0920a2286518ae08e000f20df1c4378134e011a1302e89702a1d4090001a703c11c23023000135e41be3886f0e011a0de2385d12e0543a8320931640f83c82400069c0f0472f04188d8df0522a0231022064646e0232da004cc88e0b20f43a97100e0181f8ab1140d00692435a0007c82719e25c001a70067a0920a2020048d60e90866c0740e70ac6bc002462341ac470560786bc008193320011486838846c2c8590b0000c086f0de160000d70e62642c0000521c0a884e000ae03709a054002658580b00a80015d0ce260150001661384b82a00001c1c00d19c1cc004a9054340b70b90001307c80d0121bc4d8d621e0f04a8511222b8d78351800ec191ae13e56c050080082644717d0b21c03386e0361140e0410be014670ca062138010cb0540e07680600e6b4d900034e00cf412401a50ca315c16c0047e199188002548f80e60243789b0ec6583186a23e0d46003b0646b84f95b0140200209911c5f42c9c519e1cc4f16e0ce1b80d8450381045880519c328188a900c01cd69b200069c019e8248034a1946,
0x102c0500d0103581c02900009a1bc0f00303c7a09200009a4740c00034e034238fb08c3e8118f90720d8108a50160601c03f1a22609200009a3548e04000069c5114328c5700011a2381b81c8010b66640989402a6b00002b446eec8d83600432c268d80fa1f01b000400bbc1c05c07042c799820720000420107e120338eb29a530003550720101082f02a048d607005212c0f843360164001a70067a0920a2286518ae052000134370d306e1fc438be0940280400034e00cf40a2286518ae0040e01480786f0e40c0260e40e21682c0021961341c84002e0748f84f0a6030071ae06e0fc0300735a004cc924000134370d30d41643f88701e1bc430be092028040040e0330180781c82742c0021961341c84002e0748f84f0a6030071ae06e0fc0300735a004cc8240a4000d38033d0288a19462b84900004d0dc3442a0040420b80a8123581c01e8a7078158d780004846c6886b048084198150246b0009990081c01e8750b2090ec00034e00cf412414450ca315c0a40002686e19e140ab0da00432c2683908005c0e84f0a60300703707e0180392401e1bc7710d0bc0ec191ae1de4406b8630d447c020bf0681c02915b0b0028041ad0001348d8cf0d2090048731300c025049050028041ad002664001a70067a0920a2286518ae07711a39028024000134128520121cc9e07b0f41e46117d0de384d401c0da2842681801604cd601b0ae6c8001a70067a0920a2286518ae0240001341286b0a0024398980b60bc170330400e8001a703c0340b014034040d600009a0943782400432c2686016217c410930c82e89702a1400909200009a1bc8c80d0a8034000f909a334121091e44442600f0de1c83885a0b04288e0e01c81400980b0301341002f2486b0290ad11629802070132024398980e825c4d00009a3e42a0cd0485e87899a01e1bc390710b41600099902602c0c04d0400bcd604404c150409243621485688b,
0x10067a0920a2286518ae03209a000370d1046014650680fc02c099ac2482b008923058078158222dc0340011b0d6891008f70301a45b86025c0a8138f31d84301182e10e03c3788617c3304e85800a328cf96402248c1601e056088b701800c01c0600e35c0702281b07c1e8d900d0a22541e03d14e010180781c81c014049014020d680034e00cf40a2286518ae1af002664920000dc3443503200432c5885f1041040281e1943642680048e925252521ec06036025030018039ad018038d70b30cc3541304436202c4a1ac24807ccc0f017628c1684e1a40542e86507e2d45e1b000046d6606904e5fd2520344608c0099902405410833358020050bf06808c001a70067a0920a2286518ae1ad0001b86781d00a078650680fc09c7980b0266b0188aa0300308e83b116178d705112c094648061900285e8870ca1741684e26462cac0a31763c09702a2fa3083c81b0ae6c80786f2b265c5401f0866c0ab9941381600207007a1d41e05635e000d38033d0288a19462b86b40e9240001b86782a046014650410d22dc08923058078158222dc0343012e05409c798ec2180541180f0de3b88685e0760c8779101ae18c3511f1381600c00600e6b40600e35c1444a83c07a1d4d78250d807c148a83600702281b07c1e40207011a1dc7200034e00cf40a2286518ae1b2002664920000dc33c1506a03a008658af15c2444009200a078650d909a00123a494949387b01824c38c0b81d23e014650d900c01cd680c01c6b88a84d0301942e82d09c3486a8661e266c1f8b501e1bcaa9541780cc0207011a1dc7209c0b0078009990246b01d00034e00cf41241440580a01a0001b86782a62208c0281e1944981102b2dc0c45500600e6b49200023688c348094043dc0c11303c000cd80d01a0600004d03c0243984006e1502801e0001348e00d0121cc200761822143591f06a2303104235c0d0450830aa6b40205b00069c0c00d,
0x11a86206d11719a280030000923dc8d009024224308012280e003000092e61000100121cc4c02e0660801d00100816c030700200006911b00e024398980b60181a88c0c401c1a08a10600c000d223609c080160020008b80e028004001150180680080022602cd59b200c0018f00a0d647c03000632020211ae00c0018a8070aa6b40300062600c081ac00c001880010067a0920010001b8030112460b0b71e73c0008659e63ca790268582302206180b06c0845283f1a22600487303008c0e8392480140f0ca0100340011c0dc0045813b060390638260886c46c84d00c01cd680c01c6b800999024054108a507e3444c0090e60601181d00069c019e814450ca315c3584900006e08e0201684e148198580c704c110d88a31765008d0f804a1b00f829360174328aa0620180392e054180348b70381140d83e0f60101804c1c81c01400a0106b4d900133204c001a70067a05114328c5701784a0960449182c056088b700d2480140f0ca04805c0006e1a60600202102a048d607005207c219b00502b00011b598b396b9a308e1ac0992e05409c7987e0d002c099ac0c01040e06d364060920170001b869849048094d28f802248c1601e056088b701701a1b00f8290960101804c1c81c01404a014020d680034e00cf40a2286518ae1b0002664920000dc34c2486a030008658af0be1040e0450360f83d9b21002481286c03e0a425804060130720700501280500835a000d38033d0288a19462b86c0009991ec1349200503c3280c0000dc34c7b0171b21340300735a030071ae0026640b80034e00cf40a2286518ae1240001b8698f608e060010cb3c6044918e203c4800680f0de1c83885a3c4784560280940101082f02a048d607005212c0f8433601342c00023634c7b0470d605c010cb1520c4030c80146b49f8dd34005cd506332a4e88f80503c3287b018050124138f325c0a8be86f1841e80d857364090001a7,
0x98000400c00000000528050010008c001019002018001c4000000d38040040380600b0004680094b0020280011d00819000924000f24019a600a0100025300238400803000bf4029900dc0140020f0020fc008000100146c0050060010000111e004020005dc0140281e19401c000460080100180009201c038020003d801889004018002440020fc500060c2004001190040086596f168020af884006000d38e609a5984481e19a0180700c0160007b11800e0407a0112460b00f02b0445b80683f0240e8048010001247b804024214608760100fc5a8bc0081c01002f01e1bc390070e21682c0130001247ba230123343083f02416c008061203dc870a60260449182c03c0ac1116e01a000248f705601c048732721fc62849324178870141e80407b89019a018b119d10800c001a70c20fc090070020380600b02248c1601e056088b700d0001247b8d20260103808c06a080170090e6260098001a488d13224054050020701140d01003300088d1202a19e04c1684e26234cc287f18a2100180034e0380600b]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_5 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_5) (List.range (2 ^ 3))

def c_Kw_5 : List Nat := [
0x10000000000000000fd00001f8000000000c4c9644ee009994800000030d262f7d801f4004964184f948e3c00900011b1c0006902640000002638d000026000000000000000000000c60000000000000000000025e0000000000000000012e47803160000000000000010012d006280000c4e2001870be198200964ac018500238132a7c0011af7948000005c24a24f260060f040000000000000607017f000000000000000000000000000000000000000000000000000000000a980bf005f9ecbe001144a001c231ea8b002f4c2003b2f11400000dd12757a5f6f97b00000017abcde00000000000000000000000000000000000000000001d2ee00bb5d400f339c964974002ede523913c400f090c823f1e005cee571005c0016f00000000000001de0000002dd6d000d8016c00145dc0000476d76a002e800ed4400000000000000b9000000000b48000000002e000000000000000000001680059e3800438000000000016e155b182371ab359400ec0014036863946401180021400b5082109e247580000007508d684e74accbee80000000e700592c76200000016100002c000000000000afb980117000000000592c560af00001caae72458e28300456bc82268fdc681004500070568ed58e200000bc5d220f87a2e00000015dae56c0000000000000000000000000000000005680159000000113402ac0158ab9bd54e1001fc00a9702a2ad556fb79badc00002251100002a8000000001530036e207e00548dcdaa8b64b85b0043d4e4ca81f5b07c870b452220300c2208008082c0f,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6d7a57acdb4900000970d6b7abd2006aa98b46c35803d0000079c0000f3523cb475280000000000000000e9abc9e3f17846a59f077fbc0000777b9dbed76401d80000000000000000302c291a8d3ebf5bab46693454600ea74c00000000000573d1a4d0d0a2d13a5d1e800000000028942a0a1d099fcf6773895cd1a33618671410d3fcc8588797cae480001c8e3f1b8a00007104e1924800009e0a0305800e187b8400e080000000070000000000001bf000000000006f80000000000141006f778000000376000000001badcee00000006df6db5da00001b33300000000000001404eb300000000000000d96c59600000000000004fc013e00003600000000ca79001235e00058388400000cc0000130000000100e88200000680000000c814000980000070c42800009e8000000d74f00000006b400000000358000000356000000001090000355a9840000000d400000cad3a7000000f9920fa64d95b4a0015cef49a31c954c6000011e75a2d09886200096833e3c2a67b3ac94d000000083000000000000000000000000000000000000000000000000019c00000000000000019b9ce68a7994c9e20a00004e331376431e6c004c25d8d358240d2d02004058b970e4012aff000032c940000000009a001fc00000000000000000195ca0032600,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029f4ea680000000000001f1a652fe1ef000000000000000000007bbda000000000000000000000000000000000000000000001ec]

noncomputable def c_K_5 : List Nat := unpack 9 c_Kw_5

def c_Sw_5 : List Nat := [
0x16ac2bca380e28e3e82d00000c814ab3580042b49905b18401c058a028e5c0070762645b4228ed0012a101a0540c564b58c109601c0589f2820383b1322d8244b580095080d02a062ae5c0109722e25c00015c6c467c0a8770fe3106f8000508951402a1a25e40a8771542587000005089d1402a19e5e0080cf1be408700c72480540d97403014880122050098211732ee278004ca44a89d112289525d4080dd1b836c000d61a8b34ba0dc0360400c1443cc054290982ea40090800994895112281a85e0bd97303636c080182867400a8521305d04b97300132913a22450350bc9770505e4bc177000600bf3842fc004668630e00c05580049491c260f32ca0046686310415040000494924260f1216008850d13102ac2308005422c008112fe334308bb058610660662fc42c138202ca0012224a49291e65980004428858270400f41e02d00132d7797f0780440110a1a06203500119a0787a8611120012224a48e3e07b19a33a5f80882d0044288594514474cc400119a0785e8381140012224a49332ccd96505861066066040600bf97e00132dd31640006b80696536e024751b40001b88a9170006b80696436e0e48b9b60001b88998738c620001a5308714c40001f6428e218800012c66805364334248333b47c47501922e094951b6000048c39b535c0c47b10d366738e69cc040428c219f36800276988066014d90cd0922c82f0e7040428004ed62261c2f01236a014d90cd3bc770ec9f13d067c001ae014620db8312506d0004ed37e610090e700a6c8669dd3b6760eb9f136a000d700a30e6dc0f98436c002769bd33e700cf8004e86e8df99f0009c8dc9be33e001381b837a67c0026e280500cf8004da6dcdd19f0009a8db1b733e001341b436867c0026736a728f88003926cce49f100047cd91c83e2000369ae3827c40040a33e6ec3b01d0406c8dc14035c71cd999f3866f02909d21472cdb1b5372002879f1,
0x10008888c4a81ec7091422544e6806180e0184f41f8510da30c8780701609c6b98e15a2c4002f75e88007b87b01c0303d8760a23646187d00080104a0615a638108131420303e0a013e0741f8004002c46b80e01835c170f90b630c87800400825020af3140380607b12023c258c30fa001002094042b4b38070f835c3d800164aac9e80536459c9e9402183542f01236a5200024d3807088d06f2cc598c504a27a500001ae00c424111b5000f0ddda232364600110a0780b46400119a4608a82f34c62000245496939281a31ecbd4af80221457cd5916210001272501ec3d07c049230000090b236a6b81291803e6d8003be22e61cf49170006f88a8e702439cda98700044ca402804c158a40790d019c004ca012354700100dc1fc9c0e032e0549b0932e8060004ca446899148261a8630679340500985d12318c3c04a8100301f85493514e404004ca406899120272ae5b07c10e04204c5009f2ae00100a079508110117100e02c530f80b42488680040281e542044042c0ab8070165c8b617112000100ca84088085800821a434d98693c6788f09e03e2790c400038c5048c0250006b80f9b600a6c80e1f104445cc381236a0011191838eef9881020181f0778fe14201c059472640ac1a8450a00840996b2e01c86386e0e62607890202a31054010030158101792f03fc0d9410012a0bfa284448951395504204c5009f00e02cb916c2ae4dcb882b1bc5203f0c50ac080ba1550012a0bfa2544eb34a0821026508a0800950020ad0af2e40384784b3181ec00006402021010ad2e201c058a11ae1ec9880e05c4c08e0009508040420240856cb602804c1583c8680ce5b0290182ea0008c4ca3843d912a274448a0d002a2da0303e0ef1fc2840380b28e4c81583508a140108132d65c0390c70dc1cc4c0f1204054620a80205e4bc0a4000460140d63843d912a274448a2541a0054350b600e3ca6385304500001901958,
0x12c6588b093b0008152424649c9487c0492a2008850ac074118b28820c600c0500119a1840401900011cdb9ae012284da1410001307c11a404e698b0ea038100da1f1282014d904e0463a8a40002348098b313142640a88a100e02ca39320ec0d42285004204cb59700012a102a064066cc0203b06c460aa842028104078093680001904f36c6b8051b7282000d197f44ef0424bc32366ac2a91405e620001a349289c7c99b0586102b8a31a6348c419b00034cbf8279946887b1aa058610a594a3de7b8a280099434cbf8273443d87c19b0aa2043f80040a924d10f72b2000d701704406c6e9b50f046ccd9592800006991b0dc0ac9b9371525e40002844e895140d131e008851ed3d8000d10f89943d07b0d328a0088514d298000d10f89943d07b0d518e314539780000a113a2545033c4c02c308758ea9d428a620001a20983dc3f84a28c2747f9260006b8030040226d49f12e354504dc000444689772f91f01342909106a5c8070510da01ccb83f0e431c3989802a258370100fe63c6b80c27a02c921552f01480d974030080210004448a11397f1a8800d309106a5c8070510da01c0584232e240390970e64100a8770000a1142272fe0a858008404b4cc780e11e12cc785a0000180420240a2b4cb82804c1580d8de0f21a03382013c001002221aa5109903508a01c058d728e140108132d65c00e83f0e425c399040fe040370962f00544a8ba19e5dc0d9740302748180040080d1122844e8906a12412e490140263a20543b87f020060b99780a40026522844e350bc02a2fc33c1402619e510004ca2f00a8bf0d32e60406782804c554b99772f25e02901b2e8060a70200044282b9881862bc57000950bdc7b222230708d122844e894c713206a1140380b28e140108132d65c03a83717c30c0e8290c01181d0240540f80110a05e620578ae0008882484c5ee46124a4773c018580f638468c879e7148554b6820,
0x12b2250901740306302b00099480015223452898bf9530500983c8680ce080520009503d8e11a02305f886805364070f894109c08c049b40006b8a40002288088d06a0dc3d8b31071626282500035c018020110866d4d898b358580ca16f2e454c0702e1f216c0380b1ae27c7b08c11a3002203714a618d204c24e1b0378622826e4004a840868c26a471ee280b310716259c2500035c018020110866d49f92f2783987e99f0264400706c07e23c259413740025404d3803dd011c23888005689f04204cb60a013e434004a84080210120124e33cbb81b2e8060661a60520781202a2880d81d85c0a60046685409849c004a84084612224a48e924e11a30984b0618360760a40f06008c0901b82a07c004668300740088502f310594858009508108c24449491d249c23461307b1270044282b9881862c0c707f24e4ac960c01ee5881016521656402003010058a080095046902118774f01debbf344454b884302238c378022143508a89b1c4154708620012a10224449491d249a209a5640110a1a85640b18700a6c88b94807a0f016811008018b1808032000091280d27c4b102036a6b8049b4282464001a2950469892052c2014d90b20bc5200011a238461889281220d4b900e0a21b4038d732e0ac0613d0161340b9b510617c069b70000c8429b635c024da000950c49029192320088505731030c5818e3126ccb087f23249c031b52583007b96521600c051b70003547b1ae02c61c029b20d27c4b10201ce4a046948282000d14a82341a10284c48e460b18ea0ae6203a8c31180025411a0983d9dea25230c5913a22450808b09611d60c8db07a1d22105b0b71946e05c0cb3722e4329ba2c41a4f88053644688c85e0246d4001ae01a6dc049b4290001894ca40a8188d31728c0b0c205714634c6918828c0026511a388688b10e32be268008cd2a20bcc400040a8192404c48a91925a4e4a0948d1961004428409a3,
0x10006887c901004428f58003453287b0f21a23d07c0ff004428a714d298000d14ca1ec3e06a8f80044286a03d0780b4088003449107b04d13a008850a304e344c402c3083d45e81e0023344e8662ca0200c90b006028db8000d26b8049b4282000d1312952924260f0058610458890c22281c00034491cd024908e274b9943001328bf02a1a6080c00042b600c051b702c4087f89d2500200c80035c02411805364070f883304045c34948368504b10003447108d0a90021e8669ad2c82e4329ba1905fc548f81d2048da9011683c0201b4000688378692fc098a985620a3b0329ba1742cc091b509e0c8db0d616a11cdb9010d27c45489d206000d106f4483c0b88f023411cdb83310a0c8db0830806d09401236a000d106f2384688088c1064a486128168100da0693e2048da8000de894e28f80d27c4b102003a0fc940e80246d4001a20de469000f02c4128004ca3441bce20a90044282e84307a0f016800400889778a702a250ca8000500a9663764462540380b21c2987c05a12449c004a8404811008792e25d8cc11203a240791730200606f92318c3c04a8a926a29c809571740026522344c80415229448158140260ac1e4004ca0545e8bc0d51be0a0130560f21a03398c00132911a260548a4130ba174254ad026128054240932e85586f95c0302f0d006f2e209c409a2088002651a31ee80423a2349091914a0744e4d0b98f0174254080180fc2a45390102a40c4b00099489d01a24054b406f8102a8658540df2682a89c0001ac80511a2944e8901595c00a6c80e1f1282088848230126d0001ae00c6d48b948000eed119180dc56c008cd0a66740004c732bbd2211f00a6c80e1f12820681c9b6046024da00035c45ca400044c4603506e23c0b0c202f3d415c518d31a46200002b1f24741411f23c474001802fcddcad0102b856cad0001ac3516d1360500988f91e23a2500a9361260026517e5980a913223,
0x10080442187f36a504001a24003dc2b8fd22201c6b89f3be1bc310080626d02c1f101c4cccf8e62784bc9f9ba0001a4d7006008044218490561b09e80b05004c139b52821fc4b0a9000688e205201c4c49800000c021553544021241091c2d45a40015c6aa0a01b9b30cc1cc820f10ae098e790002a1dc5502a0023342a01604a068bc01018e5e42406e0740f80a00d36e06cba0181f0124db1410586106885204405cda8000d26b81403d1ca404680a231028c001a22363d84b0160540dcd986617c0780180a04a068920740760100307508c00466830010064079b404405cda81401a6dcdb14100046c6a2f05e41ac261a14481b8d984206e0a81f01604a0684b06e36c2f80f0030146dc3a8460740200c80f1882a00a8483546d0001ae0505040085919a7c0161842944041004926e1a4680a231028c001a22363d8698c72960544997431c17c2c1f1040040bc80f0125e02401a0720502080303c2f8d986606e0a81f01603e6d83a846058610688d0144620009a81602383214019a0c01d0a30100c4da14136e2649b0181f0124808871386e8001a22363d834828020514bc80f0125e02401a072050208032ca020189b40aa3880b01f36c34ca09b71324d80c0c72021244389c374000349ae050000d111b1ec3d0518150ee2a8cd158020514bc84801e064041653680500681b2e8060639010920880b91b35e238648af0022740200636a334318701a600c051b7282500001a22363d87a06b05042c0180a36e0581280035c0e40d1780900506906903628cba01003031ca28ff0926d8a08280044288080034446c7b0f41e434c858030820580f9b60006b8069b7282000370f1098c5c6904100642c0b01f0505040a0980901240d03936c03c049b436e000349ae02e088da80034446d660f119e88c5191825a41c570040225042902d22c350001a22363c426828050488908003005f8bc3790ae0b0c205714634c69188,
0x149491d008260ac1142e9140aa4747209b2261880110a07a0f01681104c0008c24948892923a015987087b0461860d82902903c180230240540f83a03b0023341803a004428179880585948580059846124a4449491d009c21ec1301317508a180230240540f81b03b052078008cd0600e80110a05e620139652160981600059846124a4449491ce14a90a42542811d2b40602105d0044281383d0780b408800598925224a909a098130450006040c01808a0006b848090114000290a0330160009961140209d04e3c00b18700c6d4001ae01208c029b20380d0f88520661408b8692906d0a08003440b06084b00e1142d8c209c014d901c28208cb08343e2148371170d25202482b27a02c14013058000d14a80a04540300a36e064119b430e014d901c2820d0f885209a0b00b9b50006b8281170d2520001a295081037005364070a08343e21483883936c08c049b422e1a4a4000344810348500006b80b84d36a1e0430fc1b4014d901c28208cb08343e2148490d80920ac3e02802635c8b869290500001a29502c4228210260d4990710726d8770fb0fa2183c14000a6c80e141046024da00035c5200703f08a338038d70ae0309e80b1ec45c1a1f10a4140348003452a10002c22a584031b5014064119b430e014d901c2820d0f88520be1446c8071ae15c1600e0184f40583f08a034db9170d2520001a29508003585028e0aca10502e4002540084062bc2b8071ae16c7c9611420d0349f10a412c4780e0184f40589008a000d14a8400c590102c00442851165006028040191426d0e91880586103a8bb1123a84e8040dc02c6b9410ae404069b71ec45c398343e2148348003452a10000308a338608210261407684500e02c6b8a631a0025420000680c3996e3265a0d81b90006b8ad92604204ce10501da1147b0e73020d0f885200c6d4348003442c8580037761b8040620de3d88b8343e2148189b40001a4d7006,
0x10de5040000940891c7b0f14881e4679770365d0240e008a5540e82e20412ca081736a03c2301a04a0002f1ae03e6d8378000128107b22877c1c80110a2261645d86b1122f0160e10c400112a471ec134370150a03f87780c0d225c390cf2ee050069b70365d0240e008a4082581736a068128160dc504db0000bc6b8049b40de00004a046241185012c03a0b816046096010031b5006028db8080320002f1ae0126d0a080c0d25d0240e008a160f886f000025023124921b82b045166048da84f0646d8060691ac2d4239b7168100da06f0000243785e2103940110a05e620380820023344d15f0ea2dc651b817032cdc82c0fe1e40e82e0181a4c886d00e5406c05a1241e8420403682d8239b725012c3701236a178000092341bc008cd3421bc4d0e300080d0304c48c92c7b87f1404b00e82e0581180b00400c6d40180a36e0200c80035c024119b40181a4ba0481c01149598700a6c80e1f128212c3707c2900000491a0dc1780b84d0181a4da8002926b81c87136c00004a0423212c7e0da00e02c1985b18412c6084e0ee2183c140000524d701709a030349b50bc0000491a40a1b80e0403687c4a080536408c3707c2900008d00940a4602f0120bc6d48b80022a1f08c833000815891190ee3c86315a030250ba0483184d0af8b81966e44d00c0d2220ce1832825185f9a516c11cdb80119a5447583236c2105b8ca3702e4329ba05e1e8029b21aa608a400035c0183b9b50126d0c402c1c011400009234815891142301b83718700a6c80e1f12900200c8000241d4021b535c024da1410000248d2056244508c3ba0ee014d90e9164178a4000234461223110ea0280182602c0303494136e0006a92a00a6c84214835c024da00001246902b12228461dd3bf48e1b89e94f000aac348cf2ee06caa82920c2b4d98521580c01b11f0c0184120380021b0668530b8118ba0481c0114928042820b00000940a46124bba,
0x10520780182e0960b0078093680002f1ae08c1bca08000129247b227074080d582c0c85004c93610e270dd0100903802298f13014007809368050209b70de0000484944e1a5e082e0044281d0ab0602002a0004923d87c24708e0540110a3360b01d03015e2b86488e0c85000086e01e024378080626d00005e35c1180a82e282334000094923d82404b01e5b42c1f10280343a08805806cba0481c0114110190100983c84d02e018da8030146dc060692826d0378000129247b2270d6118020110023341c024058018da91e10a1e40d06f0bc50400009492bb82422602a318790792b266c1601523a140499740903802285d0044281e83c05a00004a491ecbbc1705d04405c0880400c6d40110a0b22ec358890d42f45f81401a6dc008cd2722f0078460de0e01204b000178d7031010188171b40580583f941000025020790021b0668790b8030348540980583f941000025020f705c1c87004503a0b80784604405cda81401a6dc378000128111386b0961c87004503a0b80784620412ca081736a0681281401a6dc0005e35c07cdb06f000025023be0fe00c0f0290581040a0721c01140e82e01e118ad91e0961bcdb8000bc6b8030040a66d4a0800012811778490f206cba04819e5dc229550003525422544489d140722580741700400c6d40180a36e0581281a36c4783c84b0bc5042c1f10581b8078460de00004a0448e3d83115b0084b08793a03c00cd58a403a0dc220e008a4b4d38b0282004668300740088502f0dc03c231880c41c8170d8124160f886f05812c2f000012811238f644e1e45201d05c160f88370886ac1611e002334180ab0c85000005e35c028019650dc03c2314136e1bc258e008a00004a0448e3d87986233c220ad80428212c2f02c002188708cd1900b43c800012811238f61e21c86183601e1188f00a0064b00e82e096160f882c36e1d00606907600466854100058390141a41780882d,
0x104c1a41401304e1d42581236a000d700d05c0e8db81f36c158003be04a5f80c1530920ac1306905004c1385620a3b0329ba1741145981236a3585a84736e000d70250341180f9b6000ef88d83a0741182000077c3d82b1081ca0088502f3101c0410010f43344d15f0ea048da8b71946e05c0cb3720b05b00536412c001ae01a0b8db81f36c61c3e148000ef87b11a08049c8c83304c20c201b41d0048da8000de4642597e03054c2b12901012ca084a20a3b0329ba1741145981236a3585a84736e000d702503407cdb00077c3d91311b0742d07b88d282128201b40006b81281a08c07cdb03a000ef92384b01807cdb185000ef88da2708c2304188d282430029b2108100da1870f8520001ae01a0b8db81f36c001df2472340e8271b306617c3b87104a000d701f36c014d901c08e6dcf894130e1f0a400077c4698b02e0360880b9b5028034db8000946b80006844e7108d80c05004c2482b13c0983494401800113a2245006c140130920ac210260d26986797708a06cba04800089d112281a80302e8110080180110a14a1d0060691101644586b1ea2fc3508a0023349d0440c21801600803203caa84219e5dc0d9740903802281401a6dc1101736a0681286f3680002f1ae03e058259b6282000048260320201307909a0180180a0181a4a080f0e43802282708c0880b9b5074050069b70de6d00005e35c0b80000949212c0380b04e3687e0b1192238321400b63083c952324578d492e27c6e0a08010d8334258460000252486905c0a4390e008a09c078093680888486f03c00c1703a000178d700600814c2e00c0d2118da94105800004a4909212c020530b8030348010d8118668380480b0031b523c2143c81a0de178a08000129251303a0c61c00110a2ba0f84002a0480b00180a36e478428790340e83785e28212c000094923d8230040760d88c064280554210200205e4bc0501324d8240e008a21c4e1ba,
0x10006b80482300a6c80e0163e20383e1483685041600023411c0812012a1401681b040114cc912020120002274008a0680ce1a808404015098150cd81f00202c1b84405833403828032138098330be034db9b40006b81c87105e12cdb1410004688c80e004428cd8a50b222c7105503e1a845044058001139a009a02c0d836076010031b50520780180a36e5041600044e1ac248071b2144070760e601c058d703a15c13000950819018131f63b81081306a3e82d0ce0fa01c058d70ae2183c1400006b80685f3666dc070260561cc0e83309c1dc0006e232814178210260d47d05a0e20e4db0ee1f61f443078280000d700e0561cc6700701635c0e857066478130f60f80f80b0002348981404e36617c069190661301500102210c668380480b00f82f0080180180a36e5041684d02e6d4140002348983583e0201206f0dd1b836c0020059a0b4a98e41365642291d0044281e86b1e80b453811002334170380480b00f80044c911252005983d8178022140bc4d98807c0a81202c03e1c041063000899250f60920b8ba04813c1480f804006028db80824a018da81d074064118053640700b1f12821f0a41b40004691306b2300a0140130920ac130690008065401d0a6170008a519a000232444026807b8121220d4b900e0a21b40380b1ae65c131b303a0fc260ad0c60088502f3100f81500119a0e0b280821600c051b703e0445383605c0900902c008018da9410008983591877a8001d0e413600c051b7004428528f30b25f03597b0d45e8008cd076010031b52820e00f8007381ad002287320b8461570dc0205d10d03a0fc798362a61148e80221410c2c97d0d63d0168a7022010031b50023340f029006028db9410700901601f0008983591877a801148121d607c191b625012c091b50004683781602c094a080049007c0380b1ae444880fd01c4cccf8e62762e4329ba0021e8029b230e1f0a40cd19010c2482b,
0x45e0000020b00000001e00c098004480009c802000001cd801032004da009000c480188d002504002470040340000077a0040080519a030000480000480607414e00c0110a0ba0281e8110001ac0386a0080002680505e02c1d0090b814c0004c0540200f82e00a018003bd0920345e80d00066c020bf0080b00039f01a2200502c000e640180301a5040024b00c050030130008a40200401c504002450000880001300088c0500a36e024003c101a034db809000c5c0300636a024003bb01c05cda809000c44000000166b8070000d40241c80936c0003480e0700200f80008e0307a0080006740384a00e04c0006f01606802813000c540482400a0b00039d010300028250007140380303c0a40080b0cc3340a8273360b00f8080626d0208140362542809926c21c4e1ba2e81204f15a0301080e81036e0301a03209e6d8f88132820011380510201c2a81f0dc03c048080626d0008cd03c0a4160030820001904f36c6b80681400a04cdb94101c00113a000201ec6488e0c8500830290061040a99b05807c040313680001904f36c6b80681400a04cdb94100089d0004701c0542605433607c040313680301a03209e6d8f8813282004058370880b06680044e1210200718a1f85603002a66c0f808062004058f319a0ec1b02c00856c741411be1a03384504263c4c05001e024da00006413cdb1ae02e0880d9b502600113a004500140110a3362041b80b0aa07c2c88b0780440200636a1a84504405800466807050000d7009046014d901c02c7c4a080e0f8520da010000468098df18a1f83406708a0840e98f130140300610524185681304e2b01801533607c1400803200c051b7]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW2_sound F_5 c_K_5 11 c_Sw_5 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨1, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 3 → Bool => f_4 (insertBit ⟨1, by omega⟩ false x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨1, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨1, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨1, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 3 f_5 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_5 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨1, by omega⟩ false
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_5_eq]; exact lower_5)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨1, by omega⟩
    ⟨(fun k : Fin 4 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [f_2_eq]; intro t ht; have := lower_2 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 5 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126346__k9.Helpers

theorem PEqualNP.Outside.V_meta_126346__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493559404386582698 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493559404386582698 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126346__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_126346__k9.Helpers.lower_0⟩
