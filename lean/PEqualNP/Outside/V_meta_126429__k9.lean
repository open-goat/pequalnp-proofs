import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126429__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (9006206328916439280 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (1852591180 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (27724 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (98 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (28236 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 3 → Bool) : Bool := (100 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.not, [8]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [2, 12]⟩, ⟨.and, [11, 13]⟩], 14⟩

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
0x1000000000000000000c380000000000000f20061b0a00c260c0000000030400000000000006040180005fc017e00128000010df4c00000000003900062f8000000000f1783bc000008000000000000017b00000400000000000000000007f0000000000000000000007ddd7a000000000bcbb400ec00000000000002f000003ac16004f8000177bb000000d755d40174003a5d0e700398017300396e400005c53c00b8002de00005bada00b65ac0000005a80000000000000001fad200000000000000000000000000000000e13ae4718dc6c4900389c2e0005a2ce0000598007d6fb7801654e000016400001ba000000001630058800000026c009a4cb70016100002c0000057ebcdbae800015cad80000000056ab358abd5aab5400000000000000000000002a75200000000000369b20000546a14f00001b02a000d4000000000007c005383d4d2f80000d7001ec014c3d000f200000000000001e000000052c00000000294346b35401490035000000034c00000000290000017800770e51c90763aa6000004b8ccbad26889448230000000964ab40e8730051a8acf672505247005100000669700000000028600a150400000000280930000124720000000009f8027c00002467a4648114b63200331965a38b28e08f0000000c96423800c7004f0de5900000008d004ec00009d31800009c8000058460a00000000018a000031270442b95800009bb0cdc6d004da6b3400154a933004c8013100002608b004be5d2d004b000c200305812b004aa53284505c1431038100c16008080a0f,
0x100494000000000000000003d3e80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079c0000f3000000021f97c9e32178800005f8017c6c298017abc9248d76005d78401e0000000000efc8a420000000000000000a488ef777b9db0076801d9ec00001d7eb003abd40074c0000000000000000c0d6b95c4816eb65aa1fa5d1e873e3fce000000000000bc82512847b9bcc8ec7168000000001cb0072801c9e446d671a04c642a860071c5c6ae37156440e270f84000070781bfdf00001bd0603836000046028030e80000b1de6ef7400000000000006e400000000001b8000000000db80000000045c0000db0036bb4006cc0000d96c40000006c35fae0000001ad004580000581a444000013c00005780000000d04cd000004540000000b49c000000001145744c0000002175800422b458000000000000044a23ab000003200004400000000202400088000027131340000d56a75000560fe1e00870f800000043618005593106000000217a70042a12008400001a6d2800000083e900000550f60da30000344000000342000000057050041152a80019ccc001e00206a732e82043b0000202003267d04000029b3d9dce002019b52a91fe000000000fe003f40000cd00001997e66000007da0474005192df4f97c000019700659ef9500000c6a2ca64c0192c8bd8c40030803218f0000000807a80142000063b1a0000283198b0062b12f4c4001e600,
0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eb00000000000000000000000000000000000000000000093fa91200000000000000000000000000000000000000000000000930000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 9 c_Kw_3

def c_Sw_3 : List Nat := [
0x129e0588c1e83ce014f5125248002650d43346807c0f12fe688a50031641a8ba94a054028039ad0881682304b01e064d89190001a47b2f108e5380a802392720e3800950020ab929060540a794e000571aa928060554aa0002b8559b012702a4a4941270002c95592a02a150299882545f4000b24188080295105e5d40b11806c0d43300a00e6b4808031641102d04609603c0c9b12320007b2f109811cd0069294000cb0ad2944580887535a0003711728e000cb11028e6b80887435a0003711526a000cb0ac1a66bc090d63620003711325a0c0ab0d91b0124a99870002c905a0341a00c961ca06004ca91513060540112d258608004a80108180293401c280c698c2ca04cab8020012a00420e2660549a934266000592b82ae0c0ac9582ae000ae3622ca024b287c1bc3740018041ee10bb0011626982d83a1920012284c49c3d4b700116242c1403a0de0012284c4a03ccb500116229c1883a11c0012284c48c3c4b392107e7183517502c460001c4234670cf19a344598018b223e218e791e39a5d40004c336404008b12145a8809670009142624e33e468008b12185b8809660009142625033a224449ab10e774ee1db3b47acef1750007188c9bf2ea000d291837c5d4000fb1646f4ba8000962c412010358018d38b2010050358520006585798436401cbb0893564688c91807e2c4bd1b335a00276975046040d600634e2c8ec1d63a87ac291b30006588897735c01cba9ad0013b4df97a020088031a716475cea9d33a47acd600032c20c761af0325e8d88009da6f4d99181126ac8d1191e03bc7703f16200276bc83086e8c20004ea6c8dc1840009c8d89b7308001381b036c6100026f22c458c20004da6bcd99840009acd71b0308001341ad35a6100026735870cf58003926ace11eb00047cd39c13d6000369963767ac0040a3086d4c20b007e6b0d8916356700dc9a73786c8cb117162710d79ae368002879eb,
0x1400e6c260d60062c81797519e1cc3903e1b20d41b1520bc048d888502e0841a1b203c0ac6a13401c5f02494f0264a4238a835e558998202540080a1190008948ca00736130d18d0266080950020285589807612e044d68d6000895890a801c78c0e151298138d89460306b41c12a004050680103580008c86f12e0387a1571284346b915364004588a803817c940130704a80102d0e05541b8031640bcba96610e7ac4491a2025b83d0673605a83d84e36259c4b0420ba018d3824046040d61540ec25c002256244606b0010842c45405d3445a0a488435e018d3824046040d61540ec5589983825425c6b15306a0d87104929e0dcb49992723c445015004150298f301c628c49270264a4170090161002804f07e000041a39508946aa28418560000101a06b0cb0680686c80020f4001a08c9560022c45405d074258031a704808c081ac2a825c0039b6244697704c230554031a70a27ac8c94726a0008911a2301b8aa07715a4580019600c69c289eb23211c3a87425a060d68004048ac343131ac1944780a00e0045d8d91626943f1120ee018d38510307ac238750e8044d68d60246c48b119000894ce19e40468115ba10d254c170621860242005009e54cb610903e0b0d807d20a5400d09d15403c0c9b113819831976016394870950020a82280a00e6b48c8b1078248000694068366520f40e949251a31ee5482b88000a034ef8040723d46d0090162684c0db2a40026520744a8b5140261a0350a98d104a6b00019600c69c289eb23251c9a92d0008043411a0dc4c00a8540a627c980f20002c905a0d012538018b212048c910011621940500735a464188d80008943499c33c1207b0d9054028039ad2320045894e0001a4240f65e2360180d91b0000ae1566ae53c308430087804c80501a53c1c8009943511422504c341be952008294370610ac0001422f44a098689500081882a8f904e0001422844a099be8cf,
0x10984084702b03c0f0388d80626bc0019604c0308c9ac28e4d4968cb0003d87c2451e2324020600d80682502706628c2c00501a220929241c00c80401d0003e078b1d620e658b11b17c5e46a88435e3b4830712322f8031a70843244b824046088081ac0003d87c2451e21bc658be13c2a00c1ad1d459c8c80634e2588089704808c110103580007b0f848a3c43784c19200c5916e0f419cd816a0f6138d896707e25c2105d0306b40019a1ec3e03791d12c00c590c90de238000f61f0bbc331740b83a48c8be00c69c4b024046088081ac00046037a4407e00c591403481f88991627a6807591135c1c41e01e1066bc8c8001ec3e03584906c528901d93d62201f80316432c2e1540443402c8640181302205a2060046b01f0586c0078193621207192216219805007000060541ad32c094d611906e37c002254020265431106a164cf801162364531230b8550110d006a0d8808d1018130000181506b4cb0253584640022540202588b9b1be0588c0e11be00100a23338678cd3982460ec320d906a0d82080c0980000c0a835a658129ac23200112809622e6c268d10062c85e03708216c4101f0586c01403d01e064d88ba090004588d10b8550110d00302a00604c3581980500735a464002254021a404ca8404c45cd122294120901731d24646f8a61a02201f80316432c2c8640881688183700089500a4795080911a447341246894e0f0134d805e0246c40009732c094689ac01c0702f9280260e095002028488002252323400b1181c85c4558170420d0d90011ac07c161b001e064d88371c611c540b10cc028039ad2ac4cc1012a0040508c8481a000112919400488018b21782ec4982807a2e80024f4a2668d11a009a358018b2120114238a82460d8910350620a80500735a558998202540080a1191ac00112919400e6c680171565c86c8b62ea0588c0d006c0d4808210686c8ab1330404a80101423200112919,
0x102c4605b04116a2d043175000911172510128047b85a002104588640b20809500c04c12c6685a01443c0d8610ac6b4078ae03a2904d89f0a60540112b182604b01942662c05017601202c3e08118e0a4341b223846c020600da0c8129ac0340207b0c41a4440d71b12320008d86b1a21b0018b21940ec060263584644982807a0c41504419600035a2244891d288f60b4198a11070fc44c1d80c04c1106580a21e06c3084335a03c5701d14826c4f8543621b00f08335e6149701f2281e47e0dc1e44c40a80225e228c316232e4cc34976102320148683640240591d39872c020601840c8129ac0340207d8c50ee2b48b1b02320008d86b1a60d80b11805e1a85c0b72ea0d8008b1202000358f608c130220031644f02205a0ca1182580044891d288f608e32c008411620f0491081980012500940e829278f70d80146106d0d80006b0d459a210028571001b436060000359112281a80ac3b00e3c20702f9280260e09500238a4d83002e01202c2005009e002652221aa1700480b05c1002804f1a6354421af29619cd814d09c6c46581a0107902e0103581d80c1ad00046c378d100a2307e86e1fe010ce0d101a0026502a4468a51622e19c350698050ae3dc3687f00035911a2919c350128d10086442a87f0d80001402a446890678cb02a3005f97f08a29c9918b19c42c008b121a2507a1570040b4002464a094c7b84c012324018b2192001228f21e83d87c0be208110b700048a919270f50de018d384212e2f47406b2f01487600032c098061ac03203c1e8280022c41e09103c2f81d06f2326c4000f61f09147991a11c018d389623c5d44b9480d639c290e6018000cb02b11c20c0b83e0e6004830911da2c41d06f2326bc000f61f09147991a7822f8a70020f0134d805e0246c499814068084d900032c5506988435e0003511a792c584714e0041e0269b00bc4cc0a03404205c1f072364018d38513d62f8091b1,
0x135e464320001a26582202508c1680d00806c0008d8f61f01a4018b219e1cc000f61f03c17e0680ca3600500735a464008b10001a47b04c0901907f08c00a0340408b04e3e83c84d360000689960880008da291a80ac308351720101c8310101841b0002363d87c2280940140684023a2000480b13036c5108b04e128004ca4505f8138312ba124a78132520380e1340d21644d0a232410c0280d05c0204582709406c089ad000344cb0440080c41c83600046c7b0f84505fc30803164498f49580b21a40d81135a3185281d0246c4000d132c1100403508c1680011b1ec3e11417f0560c47085c14c2f84403500806831976016020998690c21801982b03c0f0389af0520840b83e0e43601880316424c14119364000689960880d80011b1ec3e17d05a06a2e4021000c61680580806c0008da284605f830835172010800630b402c0405906c0008da28460024300090f83786e8003005f9c205a00a4e02b950072074091b10942002a862036044d68001a2658220002368a06a02b06a0103b00d0b80201c98e2b60c81a81b0226b4000d132c1101012a0041a41b0002368a00497f0b20b831009016368ae0f52c62900280d01010c2b061036044d6858146074091b1000344cb04400046c128360062c84801b02216c4101f0586c01403d01e064d8831054028039ad000344cb0442320008d8f609a09440976016250d401715e1986503b0180988c86411a0a4341b20081d80d04a04e0140685c0100c8129ac06c1b0198ac35e0008d86b0884500f9092d61e47e0dc29c5bc0b11813a2a82c81715e180231440961102d00c04c03c5701d146160d89190404a8011012662c05017601202c3e08111a0a4341b21303e4598040ec0682502700a0342e008064094d60360d80cc561af3600008d86b098190018b23a0738ba8001ec130780f833a1803990e1c800c591d12ea001290f609811c780f833e1644e8aa0022c432059,
0x10000001480710a030004cb0004cc1012a004050ab13000e27890917326020289eb232028d695425a06c000003440300b1180d42e05b91f2ea000d10f9014598439eb1121ec271b12340fc3d067360018d381b12e090118220206b08081d0006883780000c69c2109717a3a0358e70a43980019604c030d602c03e2082d8be11c0ec3301b0142f08c9b00006882681d00c69cab0bd1e01ac778521dc5ecd4895266000cb0260180ec3805f2504a80100e038124a78132520b42088f2083a88c9ac00e278040873d65980d8b416a218ba9ad000688268f70144b40c1ad00c69c0d8d00ea1d0540002388940409b3361600e81201202cb09982be6545980501a3147d8772241f8839411e22288b0c41ec348d50eb3424f8c00c102a150298f324e04c949ae0081182e0320980301d8700704a8070410385440102d19c0f4078193621141500a00e6b45b0162300945a8b410c5d41e119358000689960880680403600046c0d8451c40dc0d8111760a80500735a000689960884641483c00046cd18250141944784a0780045882500e6b4000d132c1108c80023668c2602903c2a43e82b0660d4d78001a26582211900046cd184904a05c558e50420a430025364000689960884640011b3461251403518c5600d81135a2940e812362118020390c65d8058850520840b83e12a4cc1683c2326c8000d132c1101b00023668c24a280100942494f0264a40701c2680b41e0591342881888506a0940011b3461310184a01c0709a14e1244149600205a3308401f0586c06684b01e064d88011622a43e81e0560ccd78001a2658221190780008d9a309880d148350c20d40011b1a80ac2300501a30c460fe0f2134d815003a048d88550c406c089ad000344cb0440080680403600046d0182604a0588c02f0d42e05b9750d2404128002363d81e00501a3206388d33c0a41081707c1a0d90040c24983e8a90062c84883c03c0ac1984a,
0x1012028b201a3341b8070991f00188e003236000000251a2044a281102e0011780e2860480b80045a0309f81302e001140063c405c0700005600c018b200c0540b00c0003e00b828022000798160b6048000f502a0f40d80e000bec08882022038002f902468c0900e000bd0098ba032038000f10181c83402f2ea0301f01d0c804c03000098038a901301a0680000e02c0740900c0003dc0301503005c030001580700f01c23200125812180048000b102e2fc0900015e0180b8062320012981d056074d7813000f040e17e038034080005580481081236404c003c900c3500b006000c580e94f00403c003570380d007006000c78091340020480800040c05894801024000ab80f2660040900041c0380701202c03c000040205380c010034000048122580600800d0340000180f01e0488c8004a006c2f01b00c0010601a03e0688c80049c0443c01100c0010501008e040030004040342400d00066c0c81936204c003c6024048d8813000c700d82c36004c003c4034134d8013000c680881135a04c003120202700a00c000e6c0680d020000340130260040015d004008008001660600e00100001c0b0d000c0011281412e0180006f02005003000952004aa12d0360040011800c038648d722a6c80e05f25004c1c12a0040b44b0481380bcba80c03a0fc5405d0306b43d0673601ec271b1084018d381b04808c110103580008c06f0020142185614209c7d01a00801c0596d2145c08607f1080200b04514e380810011620e8380031640bcba86f2d459c0600048a8912324e4a01310001d00a0209d86e1fe4e87e8004588b86a027016568c78840100c40000b0008910022e4463511401a05c2849b8090141002804f000001122021aa058028430ac2842c19d00801c3f8840100011222e4468a0130d401602caa12d26006c000680dc0341012a0044cc0a1560001a08ca0001602c000003020280680000035c0401a,
0x40480a00c01402002000000170030000040017f00c100000010005f4028500000040017b00813c000010005e401012012028af00d3201540a0991f02cc0000501015c7b80602201001807016030070001a8004180023cc7940081003803c000d42fc33cbd812]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_5 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_5) (List.range (2 ^ 3))

def c_Kw_5 : List Nat := [
0x19700000410067e5b2c6833c012b0000000ce0067b3a00000000000002633800000019a00004ab37299400001270066b32003d0024c00000000037000440000000000198cbe5800003c8000000000000000003301600ca803280065800004bc98000000006480000003280000000000000c88000190060024a000063c018e0025c000000000000000634004a000000000000000000000d8018c00491920000002478b000000000001e2440090c831589006212c000061c0000006180000000000000001023e00000023c0000000ee00000000000003230b84c1e0b02000047400762cb1c00000000000008e31892c5c046eff1abf4652b18005f400008b800011662455297c0045000c389800017b005e98579005e2ef7600000000000002ea0000448000000000000000000000000002e80000446e600000018220000b2e400000000171000000000b80000000001d401101fdbcce008780000006016000bf00198000000000007400000000032800003e000d4916e11c380093000021a64002f8016db61cc000023a48e4bd860703e160000000914823d786300000016bb5002d30b0023a144646aecae8c0000213083141ed167000000000000020c000022e0a34001c574b900002cd655c00001640000209632b40e056200000008a2a984000000002c360afd780054228cc00000022602b7ae800015c38220df00ad8ac882a00000015a5b182b2ff7f21dfafc00561f6fa00001f2f80017d6a1a003dd686e0055c000000558a6f6aabd566b2002190a2958820323203840040a00814080f,
0x1007e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dd6000000000000000000000000000000002bc0000000000000002b801f6aa000000018d4fea6d7a5480000fa003e6f3a880000adf9003e200a83cbe0ac000000000f7d3e9c0000000000000000874df77b7d9eb0053001eaf480001e8f3803cde5007900000000000000000887a42290f06021130efc600f1003c3e0000000000003c556f05577ddeee2f3b696000000001deeef71d8eb42529d5491d5205ee954aa03ca77476dce18ed767b0000075fadd5ea00001d30e8182fd2e8a982a0912800006ce873f9c000000000000073400000000001cc000000000e580000000051c0000e572401c8e38000000e30038a00e200387c20000001c100294000052090280000700000000000000041efca200002080000000485c007300000e51ca040000000037c00a31768a000004c00007200000000703400a300001c65071000000001800008027b840000006f778003593a8800706ec0000000037400dcb7c51b8006ddbcdd6e2887000350000143a16db6adb000000000da50400000006e80000017142009f96f66da006c801b1004fb6000500035ed9d7001b04d000027a004f89e7800006b40000000000000006b0ff3b9d35dac699ca793bab00001aa9c9c6ab53a8000000000001a26e00001fa6c9b6a1f5a600d396b4c00d2cd4009a9a4cf48d299265a3a300002627cd1000f600260034200004c25e00000000000000005ba0,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fe7eff4000000000000000000000000000000000000000000001f9000000000000000000000000000000000000000000000]

noncomputable def c_K_5 : List Nat := unpack 9 c_Kw_5

def c_Sw_5 : List Nat := [
0x133849c1582338c0000206b404464d00090105507d0f93406540a06b01c0000200641c020ce00f1d2240470bb0c40007c20f5f865c078e91202385d8622860107306a0001307c06941e949d3996062050ee9dc3b6002540081625500702c03249c931291ea024aa0f416400101205416ab4bb8003480e032946018434e10000dc45cb6000348170321c305a438e20000dc454b58041cc16c1e8123844f4860063765b0b58150047000039d734131899182341bcbb0041cc6c4d7800734131782472ea0c4bb9762ea000ae36232a0047e0fb000358690d459a5e4018f10d014c3d8860000a0be22345834c9802a26a004028aa3de2ac0189a1aa3109817900132911a2c2f0898bd17d2f06942f80100a2a4768ec0064e46a91a2605e0004ca446895161793200608e0750b03180018041ee10c70041cc3705d04c2040012284c49c3d4c60041cc2805c84c2020012284c4903ccb08041cc3704584c2c20012284c49c3c4c094e02e29c1e18d00e51c001c4234670cf19a344600078e90760e8f09e03be6340004c336540020e61ba47c6b9810009142624e33e524020e60b64746b9800009142624833a2c0581bd2987b4f61eb3d47f0f718d000718a41d531a000d29473a8634000fb1d274cc68000963980d802380018dd8e90720b8791500006905199c38c034c70b037a524a414702e398c61953840027698d03c008e00063763a4f49e73ca7f0a8195000690a2990386044651c40013b4df98c004054031bb1d27a0f31e43c67f0e0000348388c61c101a634e10009da6f4ca9471606f4a494832e658ca8171cc00276bc8338738ce0004ea718e619c0009c8e29cb338001381c43946700026f28c518ce0004da70ce319c0009a8e11c4338001349c138267000267380764fe0003926f4ec1fc00047cdd9d73f8000369a439e7f00040a338724ce06b02e700e394637a758e69bb3a470cd20a51cc768e29c8384002879fc,
0x10781042883b31a0008c8f96fe34c7416f00a0880608a03402c069c211a09c05011388000d89a40460ac909c629000c3602131a59c0b0e80004646a1a3498348121020066b0b01223701e0411c524a05813054002014740322cc0d4cb10202004c001b134808c1592138c520001191a868d260d20483e0b39a00966540a02e17a13ce09a5000465071210061f8908a1014044e212502c278c701c1d00d4cb0100260ace3148000464d18241f01316b86941e5980d0330440300580d384000d203817c184078e91fe6c4b39660d2518a40002329307c04d204000d207f09227c811c0022028138ba2907100006e09a3d47f8f00fa3fc0c01c1543bc54800994815138d52e40047f8530863481906800035902a2645809cb784d32e084c68041cc00107a523461182612510a1e45e1100120201705212e0008ca0515802485809010178160f825e5bcdf1c52dc5b41710b0cc0b4e2000362690271c00004658891024a440188141d63a80702406c210048082a800254201158020b7031028440b912501c0901b0281060b00c800950805058ad2da038200192dc140e203605002404154360090171f42da048e110b004700001190de6c4070cc0a40d84200000c02100a0415e6c0020301cc16c1e8123846d05f8e528c018dd81b03c054011c02e2001ceba00d44688c1af124030e1000348018dd8423f8520b616b0001a88d1180dc5c4048080bc1484b8220187080c82c0cc0b4e20001485c4e31a433812cca81405c1e80006a41c464d29950280b82582b046718d00bd00c6ec210023f85204884e3801941c1460c8170e187209e704002230d6688050a12422041f1c4290000d186b23611d161630164f88f0e308e708a40003461ac8d84744c514078e920e418a084a1c851882940192514e1963360258711c12900007c06b412124bd0182f46883a85818c278001804488891820104e49c0480805c214420280f22f0271c0,
0x12fd2a08c20a0d489d18a2a340440020ac1cc1a81a80728e0801283a31a0400981f38c0dc4614d2967f00501138800009034384690a40001a85fa541184141a913a3134046c5391004c1800095c1ce56c218991a000c2c917114074538ef05c000150286ecdedbeb85598b3d682d39525243887b0061f0011c000069006047384000150286f6b303511b44c45c9218f27e4101080728e1042883b31a520f980034803023917384000d006a2363e49480d0163d4a40000240d0e11a40006803511b1f289c8b82131a01ca3949160540078e93185841e812384604230300e8140e200637606c0f015004700b88001ec6808c06a234228078e903a3fcb41ba0f0208e288b04e028089c41140400981f38c3d45380b01a708000020e2700d21480012a43523144a89d1111b22001ca383514e48c641960f41aca80009528c434a521f013045021034228039470821441d98d00068113a491f23d4018990c64d8398063761080104e3807f0a40650705183205c3861c8279c10000a81437d59eb4c8c06b1de1fc2489f206340609793806bc1f87c1262546a09416c00c0b09d2fe424db8cb3262f0a414b3f8534560a9002014778ee0ba1b01080728e0f0208510766340b8001f25f8bdca81e00381215333c5d01881415a20c16019012020578ae000350bf17b19f2a1058bc01c090a98310282b4418790502f0881291ea024040af15c088061c20006c4d2023056484e30001a85f8bd8cf9504645486c294004028a91da3b05402100e51c1e0410a20ecc68001f25e4550180383c0550ef1520026502a1aa3a00c01c1e02a8008e82002d8d389422e6a00186c02c5bc028a80440304501a016034e108d04e028089c40006c4d2023056484e314804201ca383c0821441d98d0004647ca2b2c000c0b07c22a0880608a03402c069c22703143302d0305f8ef06c1502508b85311a09c05011388000d89a40460ac909c629008403947,
0x111a0007b11a11403c7498c2c20f4091c2302118180740a0710031bb0360780a8023805c4450b60003d88d06a11a03c748700b41581b90a1bc1e0411c50081b00580d384028089c41cc134cb8100260ac909c60006c4d21480003d8350f8232228078e91fe2e40d08b04e0007b0f80dc9252784d0d84e062818038308891321540c8008e82b22d4d19651b2258548b115c198168be100128349082c05180186c02c5bc028a80440307a80b01a70846827014044e2000362228d214804201ca383c0821441d98d0003d88d06a1f22d895111062050758ea01c338960b4012020aa02e2160008ca05416820560ae078634948000d446c7c8ad01c3302903303402c069c219a2cc048082a82b8120f32c86c8308690942002b89b2300608d84808a09c05011388518568631c2258e081002607ce314800091c8d8692f05e813a317032a07b8af01c498588cd0da00003008404824568ae0083983503527a1d80394705e0801298d2a000123a244629487b84c15a5dc5e8e1044030e106605a710001b1348388e080077aab48c8a9002014768ec294000150d49945e4419750ec4c88903016e6685888a3144b87b883062050569f5012020578ae2446acaf8030f852c7810c144704031bb0360780a8023805c48b8ef29c2a4a481618224c8b0582f217c148870020147705d0000a86a4ca2fc5ec4a00f1d22382b1b60c41340801303e7180214d31047c0580d38453056840032024040af15c25870863132704730a1014044e20000041c46814b1e01dc340322404405e0260c03504a0b6006164e01a41de2a4a481618224c8b0582f217c148870020147705d290000150d49945f8bda2729c03c749f1172068f80001f0668cf2491ec134a69733322dc6c80e0480c40a0831e60bcc68009502b4ad0043429187b94c00c6eca61fc29c06c0f015004700b88009944607c06a344468a59af07e254039470400941d18d11429c000d4,
0x10d60941d809010214420280f2588d68490fe700ce04b32a0501201d120134080a338c520288000d61241582131a01ca39831b01243f9c030c5086406a2a003c7490628212872146176188268101460101d8e60560284083e13a1201605e38802c718470b20a80086f26c5f0ce9560e6170e185f26644c940f40301d42c0831d000c4c1270c613ce087910a024040b30da33cce04b32a050358ce0826380e08b03e08ce309e00a0e4d108a3845200006b1ec144078e92081c02b037170168000f649e899248470564a0590090103d8958190581204e91326617c008883521104e0a805618c279c10062604d9190ae0e0a30180ea160418e833812cca8140d61e8c701c11607c119c613c0141c88a344000358f6412104f118d00e51c9002c032024040f62561484b8c334c670259950281ac3d18e312284a800f1d2158fb9632120dc0203b0142041f09c088710730510023a0150290b200c4f00513026c8c8180381d42c0c612c0e4d101f046718238e3016520e1057070518450000d63d904a480560ac819a220227c2487f380520138000d63d92784d07601ca382127e2801e04123a16c1d98d2f400035a094901242883c31a2a8548510142041f1c42900003591b4128b1248f615003c748700ac0dc5c05a15000104a4f4921ac7b0f80a201ca38410a20ecc68003446807c8aa0d24202b838094390a302131a2a00508107c710a41630001ac8da094589247b1a31521b00104e3800107317a0001ad04a4f4923d8230f8150038120400325b41b0282dc39ca88fd2f2218988001ac8881589e002014740890a81809d803278278004ca460e141508b0023a0150542760a42c8031160149e09e0013291123070a89c4b00e0481000c96d06c0a0b70e72a23f4bc8862620006b22244e0ac4580f1d22e8458001ec3e0792f80560ac9080063c4644682b24208ce30063761080104e3807f0a40650705183205c3861c8279c1,
0x1042018dd8423f81cca20c9366614e188d0260403503538c5b0b5892018708000210b60fc650cb1ba1dc0394705e0801298d2a0010731483480ac002274528c5168f708c130188063760f41a0123846c40d8f202a008e000044e924df06f0420845600728e0f010025074634000f71f208c2283103820c5a85d1ac1101783031a36c3b94b0e8140e20063760d0091c236206c0f015004700001a405608c3386f04c1500086e1d00a8148030fa0580b81d096000122275a28b47b8471f00e08100728e0bc0d05a016034100250746342508017c5c415814024030e1146290000120d21a88a5188f708e8247c0690460240405e1f04bcb48de0f0208e28190582301b80a0227102081d32c0400981f38c0d40394705e0682d00b01a708a402004a0e8c68004528c47b8471f01a48d81403e04c0814306a240209c6000690b882b028644c904c0aa5b4048082a80e0118ca19636c3b845062070418b50ba0982a0d608800437029006058810e802e0743e80728e0bc3482004a0e8c68da0c20a8a400004889d68a2d1ee11d0404b00c6ec23034024708f90f202a008e000044e7008c24437c1bc0a04b32a050ce07a0012a00420e082288bb1c1000e69ce9180981bc8d03b2ec0fc3b134184060511c12e229c2402b00089c6a1802f009d6717a462e065404c34068c8c20a0625d81f8762683080c0a23825c4538482582d0070ce254444188141d63a81580044e350c017804eb38bd2317032a10404c34068c8c00815e0e02402c0bc7d8048081661b4678001a8345c0ca8410024118011d02209b8570de19c3985f13218c031bb084008271c03f85204682338c1941c1460c8170e187209e7040189e00a05c0e8511306881d8000d60ac008e80541104e163052164a280728e0bc10025074634021bc11e6380e08b03e018dd842004138e01fc11a08c3283828c1902e1c30e413ce089e00a05c0e9a20a2040519c629039815800,
0x100e51c1782004a634a804a10015c9b88828c1041c02302004c0f826112004028e80a800c1701602e298b884f086144e300004269015948000091138f72fe1300a0310d00c80a06710e0983002300089c7b869236130138cf0a80dc4615d00214c1907e07c0b405011388010730d818e01ca382f040094c69500923804889e00a0e4e014800089c680f70d246c2602b05c004029721e24505597b22a22c0b82e07008c0801311a7180d0330440300580d3845208e12100089c680f72fe1a48c84f01c090200192da0d81416e084020308da17e394a308f1be300521c60aa130230040603982d83f29605c530230560f4031bb068048e11b10360780a802380000122271ee5fc3782109e4002303d180290e303000c6ec1a0123846c40d81e02a008e004b18a0600e0c41aa084270670de0982a00302c1740082a05220c7407d3a01b80002444eb442880e25a1000c8360505b82100814c5f46a09535e0ac478df0aa130020e60b60fc0394705e080c68b02a0001138275a83dcbfa0a23046922a484a6130278092ae3e87c9a10002c904a0f012108031bb0847f0a403e0cc0b4e216c2d6248061c2000690158004588283704b008398268621bc428078e90780400981f38c12c649440e670c360ad016034050113881e0411c50000481a08a3846901594800089d14a311ec138020e62804141b85600093d2504c1e612c020e609a2382d0700009252904c1ea0f00394706a62c918c832c540002311f01a52904c41e0e0031bb0600d0091c236206c0f015004700001a40560f00e0830ba358220310ce1bc130540021b87402a05200c3e81602e0741c02300009113ad145a3dc108cd0da1843484a10015c4d918030120a300e080064048082a8084120f316e36457806376108091fc0440cc0d00b01a4348702d124030e101d08a09c05011388520001802f009cbd2317023dc26869078038660523302c800006010811018af,
0x105822805007000090078002a4028d202b01811c161c20000908d80727c478929a502004c469c6300490128200746340d033044030b880b01a7080001102e074d202b2900011322d1ee4680183804c08411810026234e301a0660880608a016034e1000348520d2971056044038830d003c028e814a10c690031340b0000240540280504617e394a30740a0710600a438c0c0031bb0360780a8023801dca59b1046228158009944691686f022004298320003586a0d05ac03c07024080064228db06c0a0b7042010074308da11e37c2a84c0083986e8001ee91526a4e4a6131d180a0020149809a2f00e44987c0e2008e00431a40c83410f0a0710001a4056030239c20008986a0272f046c039f806a1a8078e90780400981f38c060008870ce1381302100a3a0018140861440206c15a3980380b01a028089c40000481a1c23480aca40160722281380004889c16001112180000d01ac3516d0210020141c8890c00980f8130201343114838c0006811b0d21246a0271e2060078e93f67e8fc8c71b01247009113c700a40ad056004028390a60c83f018114000680f60d21241581401e3a45682b1141c02b037170168000f649293c238070ec6404f0ab00253c441aa0580ec1f83000c6ec0d81e02a008e01712960b89d0230560600a0430a20140b81d00e0840002444e3dc13966300650128200746341182708a12c05011388520001b13480ac908000483dd162d7234464171af07e254a582b00089c7c4ca2348a88c02c000548d202b05a0f8e20000568b08d81822834c2880302c0600e09400e20c7401703a000122271ee0a81080129e14c1907e0003406b17e45a0ac0a09f0aa3f8688011e23105591a0901141380a022710248e01222780280302c05c530d31860cc0d00b01a708b884f086144e000004269015948028000122271ee5fc038090101781608c06e028089c40a425c618d30da33c839b5008398a1187,
0x1006004010000080000008a0080007b000000140878023886901580c08e004e10002360102c80501e0011380100201c0302a0080a4002d100a3a002808000354031d100c002658050fc01401000056020af00500035c0384400a000688042360100018100c2700100f000b580289d00403c00380008010529391140140022c0040083887b0140e4079c00006901582d07c7100022c2360141c08b31c070038050460400988d38c0681982201802c069c2000690a41a52e20ac070009943dc8d004012020aa99b0662801e8123842d0cf8f725c5a8dc97037e7140881d08a3703a050388154d70040603986b9840f60280794b0460ac230063766c40d81e02a008e00009943dc8d06f01c038968400320d81416e0012a10520101004474007002560430fc1f6002652cd0143443d80f13c0006b02b00e0105618218e52c5289a046398500332b40f4091c20981547f0d113c0043702a0880a49a84600c6ec0d81e02a008e01710560b89d003]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_5 : ¬ FormulaSat F_5 :=
  checkW2_sound F_5 c_K_5 11 c_Sw_5 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_5_eq : (fun x : Fin 3 → Bool => f_4 (insertBit ⟨2, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨3, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨3, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_2 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_5 : ∀ t : ℕ, HasCircuitSize 3 f_5 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_5 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_5
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 6 ≤ t := by
  exact size_ge_add_one_of_restrict f_4 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 3 => (3 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_5_eq]; exact lower_5)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_two_of_restrict f_1 ⟨3, by omega⟩
    ⟨(fun k : Fin 4 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    6
    (by rw [f_2_eq]; intro t ht; have := lower_2 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (7 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126429__k9.Helpers

theorem PEqualNP.Outside.V_meta_126429__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9006206328916439280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9006206328916439280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126429__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_126429__k9.Helpers.lower_0⟩
