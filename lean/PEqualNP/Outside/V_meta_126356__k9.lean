import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126356__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (17601305833088771686 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (4100342886 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (63046 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (70 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (246 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 13]⟩], 14⟩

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
0x100000001a7001a6001a56900000000000000010c42da3300000010a001a2001a1424000000068000001080d99f2fd9e0019d0000041c000d59c1100000000000560001a66d9a000000019966197001060900041400000000000000043000000000000000000000008a65995000000000000000000192f8bd0000000000651930010408c0040c000000000192000061550240400001003fd91000122f0bb000000005414c000006a6418f000006380000000000000018d00000000ba6318b0018a62400001880000000000000000006961c000000000000001863f8000000061400000fd224006118300000000886080000181600000017f0017e3f17d0017c5ed7a5e4000017800000000005dc00000b900000000fb5d9752e0fa0017400173001725c5703e46821cf8000f73d96f5b8f50016d5b16b000863d000000005a800000000000000169000005a1675996500164000000008521067000003cc2258cb70000000000000b6000f2198f12d400000000000058852001610000000000000005805157c000015e0000000000574212d0b3000005715b000b2000f00d00020c00000ef000ee000b13b4002c0af2b8ec0000019420208eb2044210480000000003356959560ad00157000ac558ea554ab00000000e93a15454caa00000549512a550000000000053d4e2a14d5306400000000500000052ce7000e60004f1fc400c84e0014a0007e0c4a7298e5001495207d1f06351ce4518a538ce20000000145510a400000000a3000000000050c7b1887a289425040018479000605005f0c02f4fc000b84d0fca10013e4f53c0007838400000001dce04ed3a001390013837cde00137374a00000027c1f001364d5342780f038140140a0100b0040202413,
0x1000000000000000834000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000027400000000000000000000000000000000000dc0000000000000000020c82e0a00209000002709b36e081d87500000078000f82d07000000000000000207002068145e000008113180d3000000000000000000000174da80a01801ff000007f92f7f400001fc7ec007e9f9001f80000000000000000009a1d0731c85c06c2c0ac3d000007dc007d9f500000000000003c1c45b1c1f47cdf24b92d4b000000000012b264d94a8d82612935d28131270ec00000d6034d512df1350087c1ef7b800001ed7b1eb7a800001e9044070552634c3a0300307400001e879de6794000000000000001e4000000000078c00788000000078400000000012500000780000000077c0000000001de775dc00000001db769d900000001d8000d20000025cd10a8000005a0000000000000000a439001d700000340cf258000000049000001d6254ce0000000094754001644a0a0000009300000750000000009c181bc0000123000000004912000040000001711c6e0000074c00748000006d161d17409273c00001ce48800000cd00121000007352033000731cb32c00001ca001c9001c871cca000003246c47dc6478c8000000011d244004711b099c500000468900006b119c423c0070cc7319c246438705187000045c574580000115001bf6f9bd6f1bb001ba001b945000000c56e00000000000000011331000000006dcc344800444456d9b56d08e6cc006c80000000000c20dd1043d0e001b16c08d0940005800435af000006b8006b4006b000001ab6a8000008c00000000c1001a9000006a08b,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008420f4cc00000000000000000000000000000000000000000000000000008380000000000000000000000000000000000000000000000000132]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x1318040348570644d4031341fa46cbe0880d40046986b29a0389301a18e13c1582a078648004ca41e91d02a494a482d03a4e4943dc9e0030bc0bc120781820006b22744a35012935076234a080d0201c02d000994815139781aa4d0091ab3546a4ad80b2ba008004a80108389980a26a4d099800164aac9d80a27a4f09d800164ae0ae8132d85acb50002b8d88ad8003a8250ae92408e2b8ec0000dc45cad0003a8124ad9dc08e2b4ec0000dc454770003a8124ad1dc02e3b8ed8000dc44cc88043ae1710801f0da2d8148190d8004698373be2b8568473b03b80b9db0007500b01124e76800223098bb83720f5fa914bf0011a623c7686e3b00dc320043ae268400410801fc079da0000ad0004c5e2bb83797d06c0b89580300c1bcf892c001329129792f8034bf17d1f65f00018041ee10c60011a64847483714c0012284c4a03d4a50011a6240a503714a0012284c4903ccc20011a623c268371c80012284c48c3c4c012f00e3543999201c498001c4234670cf19a3445fc048d60b60f0fb1f53e86480004c336460008d339a6308c1800009142625033e4a0008d32386108c17f0009142624833a2744e9d91b2805001ff3fc84101192000718939eb324000d29263d4648000fb1ac7a4c900009634c2080f3b4010eb8d60960e81601b0007504b1d13be1207f89d3b24a09392600e34cc89963b00027699208003ced0043ae358971fb3f28400d9960007502c1933b81207f1d80013b4df99101e1fc021d71ac7f0fd1f83ee840ed0003a8160c91dc04c644ed8009da6f4cb12613a7649412733065ccb0071a600276bc83a2794e88004ea77cf19d10009c8ef1e23a2001389dd3c07440026f248490e88004da770ef1d10009a8ed9db3a2001341d83b0744002673b47bd08000392764f721000047ceb9ed420000369d43cc8400040a3a277c5f9e700e75cee1243a87b0f21d13d0784898391a67c0ed1d93ba00287a10,
0x102602c428f31803c02c9de0cc10c090da0381549d802074200079da1d43e4000f90b6028010771c022c5a0383bc0781a90910405ced8e21ca0942a04824e264071260e61c83885b3240e8578473b0000ea07f1f20007c86e1d404c0592a130360050021e83a85f80095080d02a06010424091091bc4184f00000c80d0300815e3d0091091ba41c4f80000c8150300815a3a8068f52dc5b47a000300801bb8e30684ec010ea08c7689983a16c340ef8002321ac3f9510a0250021d70b8840ad0ee32238c650893aa4903f927132038930730e41c42d9920003e48c0f904a394a0854090760000e33a849c4c80e24c1cc390710b6648000f92301a83f8bb3865245d08103a010eb89b132038930730e41c42d9920821003f80f3b449c000f92301bc7180300c1bc9600d02001cbd978374384ad97425e1e8d994e1920601380840e4387c8b407055848823050778001d40922c8ee1270008907c84d9501b88ca0340e3884b83503c04c05a0b4120340812b0140084e0db2de6bc1700300c01c718e2000890154a8406834be0251a4b60ad80300c0e4df0e3148388dd82e3600011220d45c09c7c979378020da00d0200e47d0b71f20001402a40e8b914b7c25e5fc388720b664897800235328e21a229a00c2f02f21e174ad8001ac8906a02b238000078801ec3d0ed1d40922c8ba8f93b805c411732e25348e00340c81433a0410c5f0929701ee76c000d40565e4ad93d0684ec1a81e12e04c05a0a4100280109c1b60e8000d42f233c8c97e29a07c0a8a008c768a08043ae171081272b43b8c894d0000ac67a24230470008d3238614d907838a618db0792fe3650809d162248ed9280c82d42c9de23026cae0933b8010eb89a0821003f80f3b4000158cf2301bca68ec08e760001d400875c2e21024e568771910008908c06a0dc504000da3a8118751da08e2bcec0000128050111927a00c3d0c20d04783008d0ba0200a116,
0x12f812c100493b81404a1240001b8581d83a8098ed800236ef86802a44a3a41d80d0202e0890b722000c030a21861e422000994340151784508a8138e50106e0a18b90281103086826216c1202f1b43485086000013123a4a1e2e79d10d11c41a8441310b60046986b0c6002650d14489292384c1e2368008d318a1f42287e00091123a010988087b8b60d215c008d30d80c8998342760086a0f635c07c07126034094270f821a0ac1503c3242c82a0483b0088131db0460a0ef01804e064148210ac1ecef80001e768ea049040110308080480bcee1270000a06882a2fe46d882251680246b05b07e0c44c83a10000123a494a2929290f61640202e9b10f0000142272f0091bd0cf15e0289d1380002c0572b315a010eb84707a3fc160fe15a3b42a1271d6208003bd2342b8021d708e568771910004688e06e15a010eb85c42049c238ae15a644371d8000469898820123582d875298324a912009a094000094949392384d0fe0246b05b0ea53ce514b0c67185e8bc16624cee07100a4005d8ba10203ced1032043bc491db32a650af123248414820f10b27780e92700081404a082368903787200234c4804f38e2a0048d60b6528c21800008150424648a92126a500981c4008d30d618c8d0e600013124a4a1e20e8050771162d01c1de1b8680410173b60006d1d40fe0781a93d0684ec0103a1c40008c84700234c8f8a91982a8048d60b60fc188991004f003854090088130190522d8999df084254b01a61be0480e10713e028010730e47740c0271644241d0af08e760410173b6770118283bc000389d40fe49c00119010388048d60b6560ab86c00234c2284d00091d290f6098bc04c8091ac16c749541221341280048e925288f609a2000980b2542606c0009500205887333a58c0980b25235c0901c20c278004a801080c5787202602c428f31803c02c9de0cc10c0901c0aa4ec0103a10003ced00023202037871,
0x114a238088163b4000768053a81cc9384d04a0012384d100200110263b608c141de24e3240024709a1a43980300c0b42603e02a07c2e97c00e1a85a06d0a0334448ca15042c5692419e0cc0b8650701444a84224039cd29690265a0d08d512e028548ab12208c141de0242203984f18e088131db3ba000769d402c044470300fe1d42702503802c9d8020187685700524e0012384d1ee324068100761680180614430c5f8b822428c620082f80e48986a00091d8822a0488b0150b401a0405a01415c0149392d2f8348508600d400123b100545f0688bf0100541f01f0da044470300fe02c9d9da02801c220611b4140668891942a0858ad1520485f88809c094010730181d4278c70440989202004e33c198173b61941c0ae156244118283bc000768053a81600c0c914e7709380048e1347ba061aa00c030392225083d0c205c0d8350d500091d1502440c8a0680da1ca5f01c86a01044400247454091140d00543549a9460d4514dc80048e89d17a0c04a33c429a81c004c059291ae0025400841800c578a9014370cf81e338001010b216081002888026210418660860482a8000108080315c5548043f813016210418660860483f8180b0770210cf3ba0702a93b004030180091ac16c530a511c0440b1da28211c7680524e134128f400091d1206a138830018062648346d03921c0602c1dc1d44cc6a98e01c4984406a3123c0c68571580046991f1520246b05b07e0c44c81912c77c7984219e774a08471da0149391800091d1204c1e84cc1a13b0040303e8c5022058ed0320d80644b1df28211c7680524e0046986a1100389301a0560a8c911800091d1204c1ee3cc0d19201c498c585119c2b8029820d46208c0091ac16ca983108a2a4658011a6730210cf3ba49c002470d6131d18f02002c0371d803a2b8003bd0de3b4050021aa1d84518a03c0d4c1800012e6c583a23423a89a1401824d4030333a60200a0e5,
0x124e001238f709a00c030070180e81287309a238002471ee340210ad0ee22caa8cc0460a0ef0761143a0658b9084254288c4288774d19503904cc190570d2064148210ac1f0ef8011a6724c380e24c0684002b0540f0c908919a140618a20100940a0070180902f06a15c490000ed00a7502c12700091c7b8d30e6028010771165e8de8e10ca0e0ef0761143a0658b9084254288c41467740f0350fc114998320ae1a40c829042158311df00234c6406801c4980d0800560a81e19203009c100440f20201281400e3506087806605ced8ae3b8000768053a81609380048e3dcbf8cf09a0340807304a134be0070181a8002471ee340bf08e15e050198173b6000769d40b02b8029271ee2303386a2e400c0303a3e6494bb0b800091c150d02fa1cc1a81e0140084e0db0060181d1f20fc114998320ae1a40c8290424587d9df00234c6406801c4980d0800560a81e19203009c1011016e0201281400e030460860d42b8ee0001da014ea05824e001238f71a05f8bd84d01a0401d8700b45f00384a0d40012382a1aa0e86308701c4980d02b0540f0c917e02a0b41807f03802c9d8020644cc3a00110034c2287e0be00c030070182908a0650707783008d06605ced8001da7502c0ae00a49c170360d4001238f70560940180600e030168b6022058400250741301f01503e118ed0ae00a49c170360d4134002470d61603e8342760089998c22a1880185e042340ef8c5022058008d32363f49a8060760340806710c230be0070180389301a0560a8c91181000887482f0482d0231da0a02509205119c774570050d449c1d00048e1ac1504d0be0d83500327c1301f0a002a00123a224060ac128091ac16c1f8311320644b1df24e2001280048e1ac7b03a0fe1d05f05f06c02c9d8020940b4018060980540f8463b4174be04b1d22b8028220743888f0011a61ac318180b0770938f01001a8002470d63c4128091ac16c648a6,
0x108e0f42982c0a406c0c0003a8058089273b4064002451ee131240022ac5641188809c23c0b89802659cb316409e240008d306e0c0090342760080619b0009147b84c490009aca0004443c9f84e2fa0c0128fc23205c0089b1a6740c79c02904cc1a13b0043c8689df29a365080043ae2682384108003ced01b0300880a82d0460ec068100e0168378070940006a8260123582d94a16a164ef184162248ed9800c8010eb89a08e1042000f3b406c0c02202a0b41183b01a0403805a0de01c250170003547b04c04a04c05884106198218120e80ec068100e0168378070381549d8020940006aa01046010eb86401e7680e8ba17649c2383d05806c0c022000910e01be44607c0f8463b4000ea01900875c2e21024e11cad0ee3220011186e044120029d80001a40c99000a000de8180a805c9380077a014660aa0123582d84d07e0c422823050778000ed00a7502c1270022006981800091c0b8091ac13507a0e10e3180886d03e0541687f0e82f82f80b276008251da0b600c0304b148450328383bc000769d40b02b80292704a0b81b06a04405c002470920606308726416cbf01505a1fc3a0be0be02c9d8020942007214722e0841481905677c018060961e86102004e060358633b8000769d40b02b80292704a0b81b06a0442b0002470923c40b8080280a8108290320acef93500c12c198173b6000769d40b02b8029270d40e800247054088008d30d82b08d0e60123582d83f06226426880044098ed8001da014ea05824e00123a5205600c0303937e0e88b87c04a1882b00048e09d1802a164088130230507780c027040110309dc0320a4108560f60204683302e76c0a0d21421801202f0d42b8ef8001da014ea05824e134002471a2094e08870fa3d48603e1020340812d2f8044368bf0ce434ed0011a63203400e24c0684002b0540f0c901804e080220610100940a007018090178420d42b8ee0001da014ea058,
0x10127680006f0000200a83e0200300582405e000002250021300a8100060441305d2f80100400c016048002251a00000500226e6887d1b50f2080249dc0ec228bb9b714600c088260bc090288ce3ba000078093b47500c81e06a3e0998d401a19c4308c2f8010c600622a0380090100a01c002251a0094090030220983e07b0c40016d00e0060441307c0f61882b0012020140380044a09c0588102001c0031101207c0700b012001118100200100018100c018020001ae0440a0040000a4061fd42001c001c10164b9080070006fc0484b00e0026580400875c3200e08e1042000f3b4000ea12200a7600c8eb1040008d007000074ea0d004277c0c8003888c48d8010123582d80b294004c200702249cc000c02e0012280e1547380081124e0246b05b0160fc189c402e0012284d018668e90322660303a9992c4344ef81d00875c4d81200e0042383d0a60b02901b030000ea0160227680c9270009147b80b2043bc8192703a010eb8b112476c2383d0a60b02901b030000ea0163b4064003bb49201c820f120a49c0e8043ae2d42c9de08e0f42982c0a406c0c0003a8058ed019000eed288010061301f0a02180208e0061f84640b8260286b47181000e604e10011a60dc18055276008060250160449380e24c068c912813a460002451ee131242500242f0598933b82f48e8a72143749381d00875cb09cb1ce69c6f8011a62402790813e25c050021b035c061d63ba11c1e8530581480d8180007500b1da032001dd8f7098920ab80b00234c908ab1802141b8300862100980b276048110020460700600048a3dc262484a0008ab0250e42c0371d800875caf8712104d8d213901480c980172464902383d0a60b02901b030000ea01602249ced0190009145904c490940ab1580120885e0b31267705e91d14e4286f01d00875c791cf2b26b0ae8011a623c2719e13c0284c13002407021883276008060222ca05c689df,
0x92200a008ec003000000a080108e0000006a0063b000807000c4c0100f]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_4 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_4) (List.range (2 ^ 3))

def c_Kw_4 : List Nat := [
0x10000000000000000fd00001f8000000000c4c9644ee009994800000030d262f7d801f4004964184f948e3c00900011b1c0006902640000002638d000026000000000000000000000c60000000000000000000025e0000000000000000012e47803160000000000000010012d006280000c4e2001870be198200964ac018500238132a7c0011af7948000005c24a24f260060f040000000000000607017f000000000000000000000000000000000000000000000000000000000a980bf005f9ecbe001144a001c231ea8b002f4c2003b2f11400000dd12757a5f6f97b00000017abcde00000000000000000000000000000000000000000001d2ee00bb5d400f339c964974002ede523913c400f090c823f1e005cee571005c0016f00000000000001de0000002dd6d000d8016c00145dc0000476d76a002e800ed4400000000000000b9000000000b48000000002e000000000000000000001680059e3800438000000000016e155b182371ab359400ec0014036863946401180021400b5082109e247580000007508d684e74accbee80000000e700592c76200000016100002c000000000000afb980117000000000592c560af00001caae72458e28300456bc82268fdc681004500070568ed58e200000bc5d220f87a2e00000015dae56c0000000000000000000000000000000005680159000000113402ac0158ab9bd54e1001fc00a9702a2ad556fb79badc00002251100002a8000000001530036e207e00548dcdaa8b64b85b0043d4e4ca81f5b07c870b452220300c2208008082c0f,
0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f6d7a57acdb4900000970d6b7abd2006aa98b46c35803d0000079c0000f3523cb475280000000000000000e9abc9e3f17846a59f077fbc0000777b9dbed76401d80000000000000000302c291a8d3ebf5bab46693454600ea74c00000000000573d1a4d0d0a2d13a5d1e800000000028942a0a1d099fcf6773895cd1a33618671410d3fcc8588797cae480001c8e3f1b8a00007104e1924800009e0a0305800e187b8400e080000000070000000000001bf000000000006f80000000000141006f778000000376000000001badcee00000006df6db5da00001b33300000000000001404eb300000000000000d96c59600000000000004fc013e00003600000000ca79001235e00058388400000cc0000130000000100e88200000680000000c814000980000070c42800009e8000000d74f00000006b400000000358000000356000000001090000355a9840000000d400000cad3a7000000f9920fa64d95b4a0015cef49a31c954c6000011e75a2d09886200096833e3c2a67b3ac94d000000083000000000000000000000000000000000000000000000000019c00000000000000019b9ce68a7994c9e20a00004e331376431e6c004c25d8d358240d2d02004058b970e4012aff000032c940000000009a001fc00000000000000000195ca0032600,
0x8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029f4ea680000000000001f1a652fe1ef000000000000000000007bbda000000000000000000000000000000000000000000001ec]

noncomputable def c_K_4 : List Nat := unpack 9 c_Kw_4

def c_Sw_4 : List Nat := [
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
theorem unsat_4 : ¬ FormulaSat F_4 :=
  checkW2_sound F_4 c_K_4 11 c_Sw_4 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨3, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨2, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨2, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 3 f_4 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_4 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_4
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_2 ⟨3, by omega⟩
    ⟨(fun k : Fin 3 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [f_3_eq]; intro t ht; have := lower_3 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 4 => (12 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (1 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨2, by omega⟩ true
    ⟨(fun k : Fin 5 => (28 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (1 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126356__k9.Helpers

theorem PEqualNP.Outside.V_meta_126356__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17601305833088771686 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17601305833088771686 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126356__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_126356__k9.Helpers.lower_0⟩
