import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126205__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (12297830496301220100 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (2864578580 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (48660 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (20 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (190 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [6, 13]⟩], 14⟩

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
0x100000599ed00000000e37b1177ad6500000000c6001ea45800001e9001e800115450745916379c00000ac799e579000001e300000000000b0e244c00000005888a0002b0000000000001e2785e000012000000000000000000000002a000000000000000000000000004000000000000077c000003400000000000000077800001dd03c00001dc76dda001d9000c5000000000000000001d80001f38512001d7001615815f000ab579d60015d755d400089445d37495c00000001107455b001d000000000c42a9cf43d5a43800000e0565ce73400731cb0007315158729575595500000551c900000001c80004030d533090d37d0c001c700152719c5001c4000c1000000010b001c300000000de001c21c8a90015100000541c1000c02a071700dd0014f00000001bf000706f8bf22087001bd6f1bb001ba6e4000014e000000014d6e000001b7000000014c52c000000000000000dc36c00000006d8be000490000000000000002f42500033528000000000000524bc000a76d5b400000000a6001b3071480c800429b2000000003151c6f001b16c0000006e0006d04d090ed086bd07000006b8da6b5466b000001ab0000014c240e8272186c1ac6a00000000855154441943000006a8bb364a5290a300000415046a4ba6a1420010300084504a211ca10000069da66940028102000d80002920c3f118690000000101500000013f00000400b927cb83fc680013e0013d4f13b0013a4e4d72088100000000d64e137000fe6905c3f4d5001a3689a1201364d4b74d0391203e00133001a0000fc67d9e4c87f350d300000348d16759c27867000004c59b668d02753000199660000019733c52001960012f000fb4b8fa3e40e0443d0340601c0c0040201015,
0x100000000000000000000000008f000000008ec000023a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000650000000000000000000000000000000000012b000000000000000002398e0008de36000001985164d2a2d87e00000000f78d5924a4006447d3d8ce19400002348ccb5000008c9908c4cd8c00000000000000000006c5b63e2f8b98e0022d0022c634008ad8c62c008aa2900228000000000000000000500b8f53d2270841e0802389a258918a88e2200000000000009b4a1274989a1f064884993cc00000000022062525621243318748d8602d850504f0003c099223ca1f4843087a1d870000021b86a198600000217024030e00000028058050dc000005a85a1585000000000000061000000000000084c00000000000000212000000000000211000008420f0020e83400000008300082c0082800826080000000207002060000026059138000000025e05000631141d000000018300000134622580000061000001ec00000000680a00182000002d05815c00000440000010c00000000640800120000003c4cb604000000006000000600884c000000018081000000952517f000002cc005f8f012cb25f51f000ca000004785f80e020007a0000024cb13be01324420017c00000474560000000036800002c0793b97b1e02d001ff00000000ed001fe7f5fc1540032077471fb248c75e8000000046cec5e4000011a1d9fa000eb24578001f97e000000007dcea5dc005d8753a575240e85d0007d8355cdf55c8005c4af5c0007d05e2b91939ce65bdf323c415b9f25b4004616c00000001f10bc172388d000003945d001f05ac00129ef230000016a2b5690008b7b8e40016800167,
0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000271958fc0000000000000023e8f40000000000000000000000000000012d4b000000000000000000000000000000000000000000000000000f8]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x19945f111a2a1a8898bc1ce1f83a0030b4000359150d21a85e0159bb0200204d1c6004170438861c800c1b80099488cbe0d204c0a8cd80616c11cb70fb2d60006b22640a8906902731e004900ed08a3187f00048a131240f32d244c288cb016010921233780ec608c70ce744be9570f0738580012404785100048a1312424c4a268478961016010cd96946263c0a1162c8530b08db078054dd80095080506a04410558de00b0086204e96931e050399622945846d00095080506a042ac564dd9e525c32c0580424848c004a840655cdd03c3786ecdd0002b8d88ee8061a6348000d61a4351669c60068ccb985b0b81f8000284468a8be0d33820e05680600449d190b40065d0739c11c82f8004ca446899151782f45f4df87f2e4018011260f62d0019181ca6fc7208700132911a264525e0bd9c52da3ec790060044943189800132912979388040e315138a7100018041ee10ec8cc05e0ec169d801a610001c4234670cf19a34475c0292244c08911a224427600004c336750009201605644890c0009142624c33e74c009200f0554488de0009142624833a6180698409c0ec1795c3a874c004cb74c3e07c2080b46391722d31a8fd181d8000718c2a193b0000d2984430760000fb24485cec000096480358174120310312201404cc89280008104ba03306060ec8f8410618c298405e480eb9df414002769d80d405d0480c40c4891598b4528fc941df000810599dd416064ef20c0013b4df9d702e1a406206244630c522844e8fd048004083c0eba07030761050009da6f4ef9841f0820c31853c2780ef82f24000276bc8406851018004ea60cc1a030009cd0721240600138a0d42280c0026e418841018004da82d062030009a90520a40600134a0740e80c002674128751f8003928210e23f00047d0321b47e00036a0442a8fc0040a40683c8a85905e8190698340886909a0342c824b602724087905a0e41000287a3f,
0x1444808268f41e03c8358f800a488820bb0c23241484c41a1f0e416b19a554321c72a63e0298c41e081c198b34160382100002e825020070241001c0032d845ca7010010264f899f0f618c0520a30a000d191b62034d122032120149104f3b04001f0af13e1549f0ec0024803b80034680dce246494924260f80060b83f0372347640416a1541001c17a1f078c2c8880463646520703614c3b9de0188180d23f30a04cd5017412424d880d3080ecae000334bccce3100d611dd23a6632352549d13a20b8e30e4004002650d44068b911224456348bd0120e45e82100e30a828002f30d611cd191b490778002040be0782a0b741206407879142615060000dc1347a96b01a6100e81f3b08bc001c21a8460bf4a8344668d00fb00c0089905b1022407d96b0067e41a00099480d1222e0548ad6a1d100c1f43f0d31a40b8000091ac888159970006490202104c0ac96a0900e0e88a0ce414000048af2324b80a1e225c2ac2880b0084902c92300001902a09404818041880780550f98839c002540081624900a1e832e3144e00000c8250300815e48c0580424848c65800950020ab9ce1960ac7c83c02a8dd1a80b00864c950591c2018011250c6260004ca4005f8bc9bd0206f45f08710c000c02006ee7040292209e7605c1fa07c1182080f0328303402c01c061051850024803b000346e6522069402130d9800408184d9a0d00e41d050000dc45cd5000408328d520700e419050000dc44cd780040815cd7a0b012425060000dc454df00c40c0691f985046098259072120250610600e828002040be824002234021b9dd9bb00a488279d80505e85b8c62d21485111e178259070010ca4803c0720da0310306c21010d0506b0d41a40ba09000815139a30de460030fc1a80006b0d21a8b54720ad07a018011c113000c8c11737c7107208639c00102cca2f888d150d444c66c0800817e3944388d38c66cdd80238246000205,
0x11a4700080082b2100380713ea3704700306e138bb8002361b91584c5e468d1382a26a0049011d21e0a44a82c01c061050004081845d8e91aa6c42713515c5c50698500046c3704c5e468c150272ee0049011c1be0cc2b02c01c0610500040815c1820b30a0008d86e098bc8d1a292e2014911020f21f0b58cd0c80003719a456934ce1a009a4d0601771020181e824088838780300ae82c00017072170e32094080240d8341c84d01c09a014830001a3054b44bf91b04a564029222085d49b8c9052131068d8164044310f52b2334e5864394560e38a92a05bc3f80f0f4614e19771020181204441c000c09464168100481b0683909a09a41800cb89b10140f4001a31a40a96897f2f846d140f0016010908fa0562e08d81e0be82498166206198561882d029c47012380500800ec1883c10380524413cec0b90bc0a42620d30a1185009200248064000346b44bf91b04ae810306b49a830261c71042fcf90af0a61b007042414614001a35a25fc8d8250d61247bb143800049005513e0cc59a0b0821180787a0008100481b0683900109a0200203814f1b8238018373620c0cf8430d882906185001328260f3236348150ce44e5c00300224c880004ca1a40a86717b29e0400409a24e0180107f15c53ce01700013286902a19c8a0139b10024802a89f0661582084601e0650600040815d059850001307986e62e67c4d0100101c0a79701b83980300208e4d4570032e2100004ca1a489d1402a5a05e80e01109428c0092008211807819418614120901ac00c0b04002401d0520e00005d04a042b80e06a82e0fc08c001a30983cc8db101a65b0298400060dc050e9176185068773bc114009200aa27c198b3416614001a30983cc8dad05ae0a83595c05029c73003080014910d702401c1a80e030828002041f008cc296b02e82400028236c416802a2fe808268f01e4554029221fe1500f05f4124fcff0c41e081cc2800,
0x12344703504d0dc49c1182e2de00805021412000282042b049c0002b342350d111b2e40183f0d31a40006b0d459a5bcde09e1b02c80881c0481d44000608e1740900741c0a01a80e0308284187901e064e703b16a014911292d6498280670a80782582305c7180100a0b61d00d809418824c28000566846a11b09a1a4ac000408130148c934e8340c00e06a114c2a0a0001b8268f324c0903a88000c11c2e81200e8280e01109428c0092008211807819418615070004080841182e38c0089600a00a488168203b070c28126412000159a11a86888d84c24e6f4a907603c12c6e90e124280078194180049002c0d00380c20a000141020210460b8e320930a2a05a0060044ac7b82d3b00280002b342350d111b0983c4930052446511f12505a760004ca1e80acd08f61aa268e61a22e437c4d0003420ac6a9a324a684e69583e8000159a11aa68d1409a0200204d12724c494004ca054354b31350360250603e2a004803a0a00046c3704c1ea0a83493000c20448024038044250a441c4d8748bb12a0a42f0b90024801603e01c0610518541a00c1b8341c80080d8094180010213038070c4d82d01a61112a243b0750050002361b8260f5344540288ab14e050249dd02a7544994305425cc180b24848c1b1502de1fc080080e0238a789800c71c0203b3a42c4520110c4838ad20221c3200787a0360d0720020060dcd883d2f40280904201c0b01f20a06015d05a0c0024802f0b90521310698500046c260f53423486a02a0d64c0058cf1c44c0b30661580005920c414824049c7000810260290bc2e40092047a615068070241001c00306e8f00800813270c4d82d3b01ec3180a4140008d86e0983d4d09a21a67000020404208c1707e4120240d8740b6701060000dc1307a91b1a80ace18240ea200030470ba0480381c022128520012400b01f00e030828c2a0e0008101082305c7180100a4120008d86e0983d46a02b,
0x10000ac8d06f1ee420030d61024648817c26c7dce82010000acd18d649e9446a0471365b49913f3f854cfe8010f84804d80d30849c0e81f0447600002b1ee91d240d51822b4998281da1c83c00d30849c0e81f0447600002b1ee9206a84913655cc518b4548fc062060d61a8348174120008d06f9504704d1bc10a5244b20e21010d051470c0830062060d61a8348174124a04d09b0b48fc6602f24a304169d839c0ec3e95f0000acd09270a827813021018818d51be35e0782fa0924e614101d80006847b91a2381b89404b03c1504f02013426c9282d3b0028c28000a08101082305c4c4ac15f412000159a12363042100e06a0a01009a136494169d80146140905d16c6f09c0750481110712839c0ec3e95f41400028204182000159a1236804ac07910603c3d01b0e83f5061850402684d92505a7600515f0000acd091b0d68249401c0222c86c02013426c9282d3b0028c28240ea4e0de0b60ba04803a0a1fa1d00d8094187381d87d2be8380002b34246d008691826cc0f1bb30a3041f958000141020210465781716f0040bc1d928412000159a11a857c1302141249c062060348fcd51be35e644701fb1703040292205a7607a90c19a3783210b07e684c280034288cd191a2bc004900ee1423185b8052440b4101d82d2584368434142943020c17825907157076578af9601c0644b90c107e614001a144668c8d04c3420310305203c6147b1d60d61a8348174120010091a0deee8c882104c0310301a47e6a8df1af412001021b307e078dd98500088cd1a012341303717200a488100b71fc19c6380124e17d04920122304dd9570b48fcaf15f2c03808882e2de0086602f0765c8169d830a000159a11a8688941bc10a05d0494912c8388404341451c3020c3746ac8fa070188191a1912500025411a2386f0df1c00de55c0292205a7601403501c060c296b24c190aa15707401d05000408031031aa37c6bc001a1,
0x149a9492820b49cc5c2611100a4885204a28425000920058380002494a4940260f21ec3e07e8052440f8340001e43d87c2f31c00049005e2063184f00040082d2704c48a3dc698751000187e831012830002040880c90705b0e82a4640470ba14c3b8881622e80292209e7601f02c140104009200ec0fc691d42220b88c80205e04c130f90188180d23f3546f8d78ad1c06140002b23483502a4949a940260f2488330eb8f31e876066000235328cd1c4344348979ea36e02c0212430e0025400800a824ac87e00c4c43f0d31a40006b20059a4641e0151b63688901406c22488004248738cb80205e04c840850188180d23f0d61a8348c103c12c000ad408085049850000ac8d3111f202c968f90002c8582ab22075c798f43b0330178130188180d23f30a6a8df1af222750b90002341b900bba09888c840052444a43e1272d6498338540000ac3724409a3040580419e3889706615830409800232805048044183a07c88902802c0212424a5a0004a84028240220c010304062060262687406b0d41a40ba090000ac8d06f15a004900780e42b4998ab0a25f8ae97927a22cee8d00160109209d1c64c80a9ce2700503e8361e24d884169182520c120d178259071d70b48fcc306d086828e985202e82452860418750329b540a60c0002b2341bc8e8e81d068c6289c016670920f10fa198b38c31600049017c2204649c8000561312625134635401a0d2700149104f3b0284770a22fa4408c9391144c8e707d002480bf15d2f24f4249dd02a3c40002b1ec131262514a63c8d18d500a4d81e1b9370000ae1566c04c80a1ed13a3144e00001001904a0c15e4940a1ec3342ac2880001001902a0a15a26c1c0ad0e41e0720e81862c000920136008270000561312424c49e944d18d41820e0568720f0390740c31602943020c0021f09009b0040bca418241a2f04b20e1826b48fa070da10d0509a04a034c212703a07c111d8,
0x140808411a0919800015a230fa2488680d308558579d4140014910d702401c3e9271565401f87608a03c0ca0c0023040f04b2400b0070184140002820404208c6620930a00015a235e42d03b03f01a6100e81f3b075000920058208001a04469252204c4083dc3e8bf1b86f43e8b400c008050b60b61d00d80941811c2e81200e8280005040808411a0919800015a2340a2acd983f1f68b11f8f90de2185a0251560380c1c31e603c0c8110380903a88000c0080519d3e016c3a01b0128302385d02401d0520e15a7509380040808411a09182078dd8501986140002b4468043e83c02a36c6d1120280d844910008490428230fa330e70131e8000159191f20988c99e05c0e4660000564651107d3660fc0698403a07cec0ab01c061051c30fa3cc07819022070190ac0cc02c020cf1c40c404a0c25c838569273a8001020214123040f1bb10a08ccb80205e04c6619230a000159190123d00092009428c20846000934262501e63cc0698409e3d0799d83a8000d004c1f22b40698407e1d8ad8ef21a248500052440049002c1c0750001a044691124a4d0983d1280f61e43e05591000804c7d02b04c3e4062060348fcc29aa37c6bc568ab0000ac8d0cc000810220321c64c80a9ce13a8380483118a2700580424804c888141c20987c8cc0188180d23f30a6a8df1af15a8300002b2340205585809022cee815026340c180040801c1d0ab0a28280006e23200c569110160109212506c04c188094180c80e0511560e803a0a0008103120e0001b88c808006f1c698052444a43e1272d6498510b22220380c00f0320a8268110380c84513241c0a44a8a62ca5350686e246384130f9016010920512c652c1e07e062025061ce07401d05000408160240493ba054099830188180d23f30a6a8df1af15a0001591a0100146600d30813c938f41e67607e8d304c3e4062060348fcc29b037c6bc6619f15a7500002b23483502a49,
0x10921a58e31e2320ec2e99f0c28342220e0b060c3d00c40c0691f9852b814000204032830d51be35e0003704c3463cd682d7950f08170530d80b83b9de0188180d23f0ba67c30a0d088160e89d431276010a0916228c4990505425cc187a01e3cc0886241c830b304e0a06a8df1af0024802a89f0662cd058004080ecc2800050bcc3704c3463cc69074222050249dd02a120059242460d8371c70080c8530310001b98b31a638c798cca82321746981438e0101901c41c428080083847d88785d0e22a047803068390011660a02a449031012454370493ba0540984809a0a84a105002480208463060310301a47e0b82719f00e828d51be35e0447980f032830c28000501b8261a31e63483483b0164909186e13671c0203203804479a0e0620241b03b0740310301a47e0b8cf8074146a8df1af2b417400920082118078194180010207d2580149102d3b00f8341850e809c000281ecbcc3704c3441d4059242461b88881438e0101904414c185068310f403c798110c4839060360927740a83b090160c180c40c0691f9850ea67cd51be35e0001406e098684798d20d61f40198f0d87243b80e0840b9050012401544f83316682c6c8ca40e0d0720022cc0282801b0f403c798110c4838c2a0c0000a0261a11e6c586906b2361d4002040c40445895b1468380c80f082118009200ba4b0e780d308624ec0e015a750c2a0c0013287b2f30dc130d11a00e802c9212313671c020130640700884a146838188094184543703a14c254062060348fc1719f00e828002040980a48e98541a6a8df1af0013283704c1e6349d18490ba0f4bd0302e01400900099413079b161a4c548d82e0780546d8da2240501b0892200109211939c3c4b782e32e008050cc0fa0001585000c008ca03f0ec0049004108c0282d8740360242385d02401d050800ea0900e0111e603c0ca0c00a48856927182078258821560f8340b430a83800050,
0x10d40007b0f20989243586b00a488a80f71e00400414f1301c0470033621a8030022cc0f4bd00a07c0902220e0241081805741600102018414140000281ec3c83704c236ef8348012401a42286a0580382e9850003d97906e0980208c82d05a760568000983e4350e313a02c021241360e8210a60c28340a0361144c80a9ce0260c82220e0008100c20a0001b88c80877c1741908a264054e701406c04c6981c0221285220e000810260290bc2e4029220ba615068001ec3c8371190103e0248693100d80983a00e82818809418514c00c41d84f90386e0ac0cc2a9014160010204c052178a098541a000371190101247885d2203e8000b255613c0698409e5585790d1242800292215a5483b01e0961744284501e065060012400b02300e0308280002e408085049853a8001110f6098465888680927740a8130901341509428660c740310128301901c0221285218541c0008ca010d21247a85d0200203788c1803a8388a811e00c1a0e40040f80b05315e0380c20a1103bc0881c0ba0b82b0330aa40505895052178a0a0d09a0a84a14200a4885084508c60c0481341c5982705015224807819418614002221ec465008690923e0d1af609e00c280901ac1001c00005089d170d307c0149104f3b0284770a50c0830228460ce31c009201223086902702c7503285a47e1481d83902e824002221ec1bc1704f3b0348138163a81691f8052440f8b48520ca1b421a0a0760e40ba0905c1a0002221ecbcc2300c40c04c4d06b0d41a40ba090001bc8d11c0760782a0ff00a4881f1260d017d04800408060070350f4828c28001ec8897986e05c5b01c80c40c0691f83b33e0702682a12841400920082118c1800408188088f301e0b81c0d5242040040990a01ec3182730a838d51be35e1d00292209e7603a81607c1a0002221ecbcc3704c0f400c280e92ec428da10f23a0a44a85d01283009a0d30a0001406e346c596b97f,
0x10ac0c05707f416480250ba1c64c8e709d02207012090102018018341c8008b30500360250620e0580380c20a000810348163b20200508b3ba054128d10281ccf30ce05016cc2800444bc8690ce0dc46c040af0d65e09d8060045985e85830600cd880a0a00c02ba0b0000a0690ce236e14358690164906888b2220501584f00809810a090e6124ee815090160c18000181b102007074828004a840889c8c85131c8fc7b03b0012a08c91a0de0300b8854124440617a11e1c46a09e11213c2d81446c0f00aa38020020380f219644c2880b00864c950a71cc00c2003d2cc09c0b0500b21cc00222408349138cf05a31c610d204e5d0111d80b48fc0086524031829017412268231ae0d80b41285b00088913a29454bb88c00c0188180d23f30a6a8d78002304508d06e08c0010205706082c0481b0188180d23f30a41cdf043414419060004528a88c31505a0400423b4748e4790060045982812b1ee1c8aa06404e014910d702401d0500c40c0691f87a02c12c002040be0782a02d30a824d51be35e5ac1706908a118002221ec16c019730b64083c80f0327ccd0006004598138500ec4106482912a298b294d41a1d06b9a934c5ec198560dc48c058512c652c1e0150fc7381d0074140501b06b062025061244160149116b24c288590110d00ac27804026098c28000503d97906e09a1a5881190f400c2816e08e5d49b800050899168d10ec3945f92a16c0f4018503f0200000289508151322f15e33c3a00b332270629110001b88ca0916000c3588a264054e70320388380a03602634c0006e0d2464043c70d0014910ff16e3f8338004443d97782d05613c0201304c1a01680c40c0691f9850c4058231aa37c6bc170004443d8260690605e81e806004598958f726a06c04a0c02401d0500a0ac0cc2a90100a488351300a00049002c4160010206b01c1a4229850000a07b2f20dc1308d8621fa0a84b98302218907185,
0x1018004900ed074034c202003a07cec05b3a8001112480986f08c02d000810ef04637c0600718541400179a4808e68c8c06e0180b01c0a7050040040990a01ec3182702c1ac1705b01c030c282d0008897903a2146a0648290985d86a8bb0c28340191729c5541c864044760228d919481c0020400e0481603814e8289407c0348fcc284705016c288100102642807b0c609c0b06b0008897904d05a00c280e611c000142d06f489c1603e02c0482102408883800204030828231be08e0b01405b0d6001112f2098ef80603902e824060130008102103a03082800222408ef88c82c07205d0480c04a0010204201c0b81685130a01c1d0280b60b105000444bc86906b28a3e07a81d0c8088ec04519481c000f63b4770ff98540801c1d0280b6828002225e4464268510061408d1783b2020138162885fc150972741b85a82e01c108c28bd0b060c0020400e04816a0a08c6f8238280b6001112f21a44601605315e0049002c01a6101001d03e760ea0001eebc9132490980b84513202a6f0e701407820c770a50c08304484f008278638010ca480488c21a409c0b0223b01691f8521340e40ba090b21cc170004448108c06f08e02ccb1131384bcf580016481104009078004329200f01c836843414244610d204e058111d80b48fc2909a07205d0483c04a16c002225e43491382d020020ac8470e02380197701a610100b50dc1182882537c0740f8223b053c4c006004598138160a00b41405b000889790d244e1b81e0140e60a02488b3ba0546800b0084901285b0d67640400a0d205800204078001112f21a43383711b0101b8069842e22b83f8200dc0a03300b0084901286b01e0640881c048240408060060581a0e4004598050500360250620e30a0740f8223b016c002225e43486706e2360203483c078054a61641061e4a51620281ccb38d8164738128001ee810042b649a9402686e0025ecd21e736c0f0c3833,
0x11e424c5502a09a2f47593a006058201830024808e0df01a610100350740b40e81f044760198560605e80501200e8282803d05282cc285b0008888d8691a40184200c08424c5502a09a2f47593b3060049011c1be034c202006a0e81681d03e088ec0330ac0c05707f00c008b30030a00580580a02401d0501b012831059850b60011111b0d23486702900c008b30500701007e0d406800265227456094058100101bc1584f1183007507115023c018341c80081f01602401d0502901a6101001d03e088ec0ba1581980580404a33c7114008203c0c9850022d49003619c4504103a0b6598050500360250600044446c34a52012108088b11100701220e30a000d191b0d211d7da2f0520400406f056440460c01d41c45408f0060d07200207c058090074140900e0110942e8560660160101282919c4504103a0b6615071660141400d8094180011111b0d29480484906c6c41e97a02401d050300ac0cc2a9a53d26610580302c0d072002212034c202016a0740f8223b00e46c9801883b08005b30a81cf21952cc0282801b012830002222361a4048491620a4058042483446808b028124ee8150b25a80022241c020060d1116050249dd02a2104a02a12e60c059241360ac2780417046c0f05f4120d8128822061781484c41a614009200ee14c0600d3080801a83a03a07c111d805a16c002222361ac17010010564069840400d41d02d03a07c111d80b600cd89510d253c4c0060045981e97a0140f80b02408883818057416140002222361ad1380c0d20f4bd03e048111070120840c02ba0b0a04a03e01a47e7640402702c510bf82a12e60c2d8000181150201801c615050004449201683902e8241d8650008882686f018268c600c0024807680d3080800e81f3b0750c6a3f05a0b82780404a76c4103a0b6038c28004449202604504c0ac2e8214120007b204030828002aa77c7088c82e1340e4128521223080ba09,
0x103c12c11a093820204680306e170b78022cc1382813421603c0c9851bc0fc0310e18606c23031012830020010001a4d1a0800e6f80080022a010059c111a484cd8dd1ce00c1b85c2de008b3050020020df9b20c0830e28060d810d0514630282ce200a35847d038040001bc008052441a8418a14005a45111e178259070012402c0618e71ba02ce08590e601c0800817c21c4308d0060dc2e16f0045982705000c75c2d23f30c1b421a0a3a61480ba093a8194528604180ec0006f2340104513202a6f0e70140784584484f00800100ca8408820058100102fc7291817c21c4308d0060dc2e16f0045982705000c000379a340a01c4d03902e8241285b0da0b421a0a018001110061c80080316602200c2800b04e05829877152320078194180041a83a05a4800900d3084a00d23f30a0740f8223b016c0020400e118df0290008883700c05613c0201304c0850480c090160c1800444464358071262a88d1d90100bc09884054134240071501c4478a919003c0ca0c01a6101001d03e088ec05b306614008350740b4900120008888c8275a81a4088b11103a8600100100bc3788c01a6101001d03e088ec0ba022070190e805613c02013062025061ee3de838c280116a16c061200240011111904e1a4bc17a41c01c0f11b17012c1302b09e0100980c00e16d049850008888c869092048150941081342418330a0007b9190d2125078070020d41d02d2403bc440901ac044340931543ac9e00d3084a00d23f03a07c111d81080a8268004081602400c05613c020250b61bc460100102642807b0c609c0b04637c0a4c1985000888370271a6018498aa1080301584f0080943788c0200204c87b0c60281504d17a3ac9e0030a01001c1830024807788801a610100350740b40e81f0447602d8110380901f01602401d0500641c0010202e30a0011106e2360a44200c05613c020250de230080080e00b03888f1a806c04a0c,
0x84600601001001000000130070000008c8030460180000023600810a0900600188800000005020020001a8018280161648b00a00e0d40701841461402922320024b592600219c2a0030100003480201a6101001d03e760060092100040380200c750000690980200f00230a0012280337601803801000eec010030a00dc469c10101708c80205e164708060008000380d3080800e81f3b0030049083a801c0f1bb00c004c28000d28250080a0c41d41b80a002000d104c2363d8060830f203c0ca0c30a014911900125ac930010ce150000694129102680700a488810e71ba0405f08710c20c0387901e065060f52183346f0642166cc1f81e376004c29c1010234018370b85bc0116609c140030000d268c049b3]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_4 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_4) (List.range (2 ^ 3))

def c_Kw_4 : List Nat := [
0x1000000000000000000a03a9c33a5c2000007042a000000000000000000000009f2f4003a00070000001652f1bf00128001640009e58c00041be1a8000000049c84000001a4000000000000000000000f0000000126001bd6f000001bb4940000000000006e9b9001b8025b7000006d9b500000000006d000000000000000000001b30356200000001b2585b1000320700039c00491b06bc00000085815f00123001ae6b5ac0015e6ac00000682ece600041394670006620daa000006a4000000000000000561955d275a82715c0000000000000000000000064489a73909b56d2100120208002e855205a60004d2e4e30008018ce20015a47ce14795900040001586951d000000000000000690542691c188e00000000000001a3000b855cb746d56000991847f1f87d00060468531f05f001a2685a00015567d9e00000000000019d2d99c0000000000000df0000000098464000015454d52001510019b2d59a0000000000000002d01800031000171ec000000000000000000000000000000de000dd0c00025c005401f00199001186600000000000000009600117148004594f00025001972cd150a5964519565000000002c8223705164c501784c0000064913538db2c51200000000b02bc5d1e9110000000000001910014d000da00079170780fc160019000000000000000000110000d91dd0f63c3e0010e0018e1d8280e4ae00000530950f4ad360d7000000018d6318b000000007552d8a00000000006240000188000d64350c000000000000000000000010b4289400000000ac52874000004244b13c2400187354ab00149420d400000000000009341d060000000000001481cc4a0018634c72001856118351c130381e0180400c05030020040b,
0x1000000000000000840000000083e0e0020d8320b0020a000000000000000000000000000000000000000000000000000000000000000000000000000000000020941400000000000000000000000000000000000920000000000000000000033c00000ce000002a946410a9335810000033180514cb328005fe08324711240000144244480000081d7e818a85f40000000000000000006d438160480e02000000020180000001ff7f8007f5fc001fb7e8000000000000000270bc5b1c1421bcc831d41318c540d404fd3e0000000000000471b85a085024f4384f0230f000000000013b4e9014e4c430df94e1f8401f70b8a75f090068591b5f65eca67d5f47cc00001f27c5f07bc00001ee1181d4dc00000ff23c58294000017a7b4007b000000005e4007ac0000000001ea0000000000001e90000000000000007a000000000000079c0000000001e6795e400000001e3789e17800077dde3f8000013600000000c23f400305dd0001101c8e00000000000000000000001780008d0000005400000001148c3f0000000000000001dc76c570000009800000000dc4e3000000036000000003b11000050000000a04935000005dd76000004d1da5d4005d000000000002d0d48b5ccfb5c80000000001d9001d80008a0000010d715c0a43e83a75c000000000000000000013375800754f9000f8224343dcbf00088750f60003310800065d3748873d56f4c8864c400000005b8f47456d001d073dce0002c28d6c0000000000000000000000000734f34c16b3c8f15a8003c02b00000000007300000000001694bd2e72d2d728004b0ef3b800725c85a12b00085288000812a284be000001b06b3b40071c003b0004a400001673ac0000166719c57100000000,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084982348000000000000000000000000000000000000000000000000021134400000000000000000000000000000000000000000000000000d0]

noncomputable def c_K_4 : List Nat := unpack 10 c_Kw_4

def c_Sw_4 : List Nat := [
0x1208244bc9c609e174258133ba0002617e1f0914378d419e469cea0e2e83b43997d0760080e02006e088d00b823c498d50551461e0cf8631ee3605e04900815c800c3014290e199d3420f0428eb3c8238de9a92e41883f91215c00cbd0da1605d0880fa14e6f0ee1310024dc998003889142611a49093128a5274e4b476873004070100370445f40012d3966883585e340002652234545f9142262cc430978020381649e0470004b49611a0d61ec06845236598004ca4468a8bf2262f06809709300407010037044000e41670f81ac2f00099488d132242f25f48512e0040703689008e000968f00d6148069a30c237c004ca4468a8bf2266fe5980101c30050c480470005a87805301a1147011d2b05b0004ca46282404a2a708498020572905990317d0142909315303a238d0000950805068042ac6840205727241cb317d014290931520012a100a0d008558ac9a01d24140205720030c051c224c544004a84020110415733e074d09a033e000ae3623c8048d782605c6b83f8621c2000263991f2770131ae0246bc478032f40640004c1e03c87a19a33867a549bd0065e8bd81914a368581112e80049b93328c0012284c4a532cde01235e298478a50ce2e872800996e98a31463b8509022034048050920535c000e31bb3e06b8001a535e7bcd70001f65e8f71ae00012c9b84f026774029d226e3fc168ca19202ce681037878c1d1af28c770fc1f73ec294bd1e437a778004ed35c174099dd00a7489ba003fc7f1090c937a02ce681037678c1d1ae3bc002769bf3c804c259dd3f2014e91373fe7f4fd9fa424002769bd37a7acde8004e85e0bc1bd0009ccf19e937a001381e23d06f40026e3c279cde8004d8780f31bd0009a8ef9e337a001341de3c06f4002673ba7d109000392770f9a1200047ce91f2424000369cd3d88480040a37a778de97914a774f21783b87c4ef9d23da7a8e68fe2f47d4f11e13ca00287a12,
0x109c07c010470004a4788612be0709e0009948886a22b0485e0bd90c004430858001ac350692d52be0343f07d1085549580030089cbf22504a5380209213e258459e10e42788a84d3be1c45d9130867780597f24457cdd9cd022140ee94e0142903498411c20cc98570008047b1a009868d112441e32a0b00053a432cb0944368328b00c9370490eb9a8398620ba008072054009371f018cd91991425243202a218008850931dc688ce83d0005480e05e0f6148a880a1481a4c208e10664c2b92917a17cc10a524457cdd8004023d8d004c346889220f1950460a70053a40bc0a1e129c5f4120250167341b1df0004708c22a77cf083717400a7481781600c78cbe81e02802cba1b03726e8ec14c362398188f515a73422008084054009370660f4061bb3c20002611c1e20248c224454e81df9992a648406199376000261a34444717911844c688098b13ba069091bb0009108e99d00a7486d84f194580258133ba60000222230899df11c332014e905129c5f4120250167341b1df000461133be2381b8c000126e75044000098bc9ce2492a6008a189008e0006b1782f45f06a02b2a4118c0000994024bf8d52a2074a99522a2000ae355308048d78262826b80019c33c130d00f93060342286d0b2080be00023132a541c23403d8bf182008610c19820002c9559930167340307a3c610cc99de0001b88a97d12a158ef8053a432c81944194324001bc37c700e20094921bcba0002da740000285b60a9c2a3025c0347011d0005f8c0178708440610bc0923607b8032f4074470ce19a0102b9041226f4880fa166300f18d710a1dc5185525e42c6e88c3c20049b8f812a158ef8053a4664ba02635c5143192e1263f4bc04f0ba12c099dd1c21883f84c03e08c1d8020380801b82214c0002617e346914379792f200cbd0d81781247b8ac1ae214880fa166300f180126e3e04a8563be014e91030143ac941e411c2a802057,
0x1346518004a9456091172222521280f802038240238002520acab80d08a160861a30d800254a2b0488b91117828c02ce681001c0b0329e307406c4385407000cbd05a032314d703d3441303f80128c4dc4400c3000b43189a2c2069091900ce68cdd9de0012a4cf9993323fc004a999668c0197a0b4064629ae07021c2a01b0747781e9531340301b1df016640339cd020038160650025189b9a33c66ec004a933e68a651610c23c4af9740100e40a80026c5381403501a1142c20d07607c11821022774539613000b4ce9310fe0304409a004070360d019e00cbd05a032314a31ae0f22283280e02078c059900ce7341d01b064150ef1bb0012a4cf9a299411cd19661b604cee8dc1187842c1171f67808b0563be65016800952e9e6506f3200049b9d110a001cc04c5dc9146b8032f435c6b0001ec3e07a2ef2f63988a0bf3bc0c45f02719665016867016734048070302b0ee9772485c4c80032f4168d70190e05684d04834a150dd9e20012a4cf84d28c00cbd0771121c02400126e0b032888134048d78a611e5b4070100100500f1e1278064bd80701277406025048014e901a424058031e32fa77c059cd310650169463760025491a9966646b8180065e8621ae0904f0009370582087c89b0003d87c2444a0934ce96d0303589e8032f44089f1ae0003d87c2443364f0ae96d1c0000358520246bc47867174394ca02d3324f0004a9446468150281fc0342293b0440080e06c3503f8d18580012a51182a0505f09e00d08a4f01b8002fd328be0d33501ec500000d408c068450763f80017e4460a81417c19e68c0101c0d84047f04e0462800006b0a400254a232340a81406e2fa664de81507c0e4870330024dc004a9492934cd19e3381202612d25a509090b11522542b1df1ba230f08b318078ca80fd2f0014e904f0ba12c099dd000461d391a0de650029d2034848dd994086778be82409a77c001182341b834988,
0x12f6064bf0fe1906640386c3760025484d05a0842c1343100b40599014c68ce68093ba00254bbb0d800cbd17e1fc0646419931c4c8060363be2b47b01b0747780599014c68ce680900e4a4ee9bb11e00254a220b002cc80a639a0400702c10478c2200808426c0a80126e828068450b08301d81f0460080e06c1a033c7f1a30065e8378191884fcd70b1376784004a9444130478032f460c0c90227c4f4d701235e3f8479990012a42619c162048d78fe11e19c5d0e50012a5d30a61585ec0c9831746405319911e35c5c0a9162014e90db1f00b42785d09604cee9610012a4d18fe2f6064ee04c0ee28c428b10022a49b9700aa3fc6e88c3c2014e912d05a13c2e84b026774b080095268d118f80024dc7c0633405e4548581622542b1df2e4390e78742be0705306c25e3f8b50b318078c029d225a0b42785d09604cee9610012a4d1a234543fcb30ff1b8230f085822e3ecf01160ac77c004a90de88c8d92d0065e8540fe26c2980c8c80e01209680c04a090ef808028078029d2034848c782d02c018f197d3c2384cc86210c130cb807012774059cd34a6ec004a93461b8b08420c85842002c02a6f43c85c0684b40602504877c9e1992da064131ae01c0400401403c014e901a42463c1681600c78cbe9e125201c049dd016734d29bb0012a4d186e44465cde81507c1082e03401c040009371f21900401405e584f093c032098948210226b8038093ba6ec410e402e018f19990012a4d186b23663cbd8192962b00c0009529111104d2526a02c1011e457c0e1a30d80a8948009528891722b2c200cbd18f32e768eb1b33b67800c8c80e01209680c06c020221e13764803185109a77ccc88023e0a0219de2c26201680095268c3706934a0381604011a05c9482f116784a70451fe144269df0b00a0219de28c78cdd80095268c3491b092584038860984d0109dd376000d18692361251194603e08c1d8020381b01b822,
0x1456801011782ca2647780014a2883a1a820207c2506c2a80011122e456820bc2241a85845114a0002408606c0044e85282a2be2980022245c8acbc2241a8348aa00008e294950730005e11202419e4e8668600f8064010a60400dc1106c0002b4aca022f24e40205825a30c61019000020ab92f008160968c31840640e8572724bc3c1290981003201235e1b8d706513656c0502d1fe2bc0788e12800026247092bb9cc3a45f4e847b90719c1803e00214c0801b8220d855c408870ea2744b8040b04e80c9073880280788e05a594aa00048e1247ba00418820d1a2245c8acad93919a1803e00214c0801b8220d855c408870ea2748c0040b04e49c00f11c064002470923dd002083468891722b0065649780214c4202504e03e11c978004008211122e456809129782ae0340e046290164361570008211122e456809129780544bc9b12f2900010422245c8ad012252f00a86a157000294159571081f80022e44a0a8be94805457c531a82181b00681c000889159781a85f8be1362be298559c71e2264000a51081800020845c8ad01225054350bf92f03a15c9d139200064000081624b49d01903a15c5a99b3800102c10620a0a42d80a05a3fc5780f11c2500197a3061142e03e02a000262ee5f4670cf2f72523080c81d0ae550cf165008160a410738a0010600800a3fc0205828e418148492c800104a050063f88401f2a4298002004445e8be1780563e0770930042989d86c000294159a40008b91382a1a4350bd8b10065e81706e35c1703c800098be8781a108a114360003020700e06c00035c531360d8000148a530815c003551487902b8006c423cc9858000aac470a50320026586c11c0640015d0ae15c0c8001661605201900001c168210227740599014c734478a73465782c06c1fc1bcd70b105a0025481908426c0a8032f41bc0c8c427e6b8040443c20049b8321002c41681b074778dd8009521a447818,
0x10701040d80126e4f0dd8000981b835bbd344684829482541cc000a505442c0681c16205c031e30a20ec0f823042044ee8a736c1b00006b3443e0690d419ef08bf3154562087f90801403c4702d184084088171c4048d78550ca364178053a40690909620a218038093ba208161a70f20d0070100ee5c00b0063c65f40f0140106ecf096f20e0002606e0d6ef42493c2806b89e0004883e0cd8650246bc330651044f057800488e917d1a21f08348400a05a3fc180053a40690902f0aa058031e329e0781495725a03c471060246bc9e007012774dd8032f460cae0780001303706b730670cf0f21e8bd9d03194124141495725a2700502d1fe1980788e1c4218091af20a56c211291e801c049dd0682083282c01c040f19bb00013035bbd0929348381f0460ec010a60400dc1106c272190841b7098100830032f4098d7107036218211291e801c049dd1041941605c0f20d0070103c66ec0004c0d6ef424a4d3464143a16b2a82103000014a0ac1f8461f0184298b616e6fc390040b01c4b1982060018f186c03248c828661fe028168292ae4b40788e0001addeba41ec8891722b412800bc1392c038826019000131223981ec68c78a0120c1989c8ff0140b41495725a03c470000d6e907b22245c8ad04978406800828040b041882800160accab8742d657c530460540007c07d0fc2605282b07e608180060d8064928103c6000358f64448b915a092f080d001a041a4e43e8982ca3e08d91c0002941583f1de264c10301fe0280788e05a308b00d7170358031e30d8064da89c0c80002606b786e847b1a34448b878a082102443007c0320085302006e088361652c43480205825a03c471390008891722b410800018c219c1803e00214c0801b8220d85944e89703a15c840c201e2380c8004448b915a0840000c569392725944e9180008891722b410800018ad2b24202301f2100340e06d0b21b0b09570008211122e,
0x177abdd1111b1c0000a90a62b0474701510d82945e85f2d847800222402025072312fe420000f80fa1f84c0df0a62941583f2565588408106405cd101a4241d8738de0920102c0d224e25c0e85716a3a0ab92d0b64bc3a8032f4098d702708206cdd83e02a0c07f9071b8414009372782080788e00c78c0004c0dc1addeaf744446d0013919c064010a60403581106c26c00112a2b4448b8ad8ad2fc4206680214c0806b0220d84d8408320364e4b1871008160969380320742b99c382420518550d2290470210227747201700a7480d2120603fc0b0063c65f40f10720a0049b93c104050041bb3c24bc858000981b835bbd340930778902342d8010a60da1b06b0472903bc002254568891717e2f04d82c86c01a0709b0004565f9111782f83bc7c07d0fc2608e00014a0ac1f8ef13200115a0041a889172084065fc9c8531be4e4c103000c1b00c92502078c3c0000d6ef5159a05ec80106a2245ce91049080065e8131ae0f04185185520a09c1c0410360049b93c21001c048b8042014e901a4241400788e0227740b0063c65f40f0140106ecf08820001303706b77a9300490b0005485305e0f6148a886c14a2f42f80f11c3bc4c9012ae3a40022b012889041061ac410002221625f88080d0381b42c8200d8404000b12fc3488200214c820820190002c4bf0d21a84048081f0946a0360004445f8698d612835883000098910d1a017303c4840c2042044ee81700a7480d2123762580b0063c653c0f0292ae4b44188e0140b40006e0d68ad8c80401041c1495725a2580502d1fe0c00788e0a0044ee8053a40690902f02c018f197d03c050040f90c86ecf08000dc1ac239a345441432807012774c181235e4142a08006406cdd80126e4f00004c0dc1adde9a2104028168ff060018f18bb0e22e4191640920102c1041220648a9740348484120f004298688d019e1b0129df0180cc1e8080720540197a05c1b8d7027,
0x148e9247b19f0983100a8421360049b83210000cbd13f0305ec378c419a6b80024749a3d8cd19d192450730cb17e7780011b77a1bc5e8e62282fcef0cb00a748548bd0622f81c14435a328d60c935602ce680900e774608682ec2c00197a09035c3117b0de310d71bb2f00007b19a33a914669952465fc5f9de000ef43791917a40cca0e528a0ec9781d0ae3386680d03882d048040b041048a0e032008530d11a033c3600b39a024038373ba5dc921712984f40197a2824089f1ae376788001a21ec66c4114135c194002443360dc1b86c23a0011117904405c720661de014e901a4240c07f90720a2088581600c78cbe81e0280201c8220024dc9e1bb3c20002606e0d6ef4408040b0348938970ea124738de03a15c5a8e825e1d81980c04a090029d2034848108110602b8948620fe058031e32fa77c0502d05255c9680f11c250b704c27201c049dd0b600cbd02635c208138410366ec009372780f80a8000981b835bbd5ee0889483c0be2f4450401441d00014314a2845590120a1f84c0750065e8131ae04e1041f0150442044100e02078c4005406406cdd80126e4f00004c0dc1addeaf74444e41583f15c100451290780005282a2be298230f81c01842985b23a1b00004c4a011cce19e3468ad7b8f74445fcbe0d2202000a90a517a17c1515f14c5443600a05a1a45208311c00115a222fe5e0bd17c1a48047009e0e40102c0d31d42bc3b033018094120053a4069090e00a0044ee81600c5f4ef80a05a1a45208e0784a44504026c2048291d1ac038081e3100150190292ae4042d8032f4098d708204e1040d9bb0024dc9e03e02a0002606e0d6ef57ba222fc0880f823076008530200441b0002221a45e48e891032008530201ac088361361020c80b8063c64205a1350d05cca68ec1a85e00205812427c831050e22ec3a8032f4098d708204e1040d9bb0024dc9e03e02a0281686914820c471390001303706b,
0x13443c03b8032f40e02081b0747781e8330180d8ef9bb0001a47c0f61e811c1000d0381b42c8200d8000bf0d508a0102c104122064010a61a23406782e35c1b0228341a63a869066058000d11a10985f9028020929401d80d2902c41d8ed0e61b0010a6132334a701c00089513a2b2fc3511706039424c0121019a05c4680e068114f18002a42986f8610a61f84c0b910e0e000937110604360032f435c1e9531940b8d70821581a0609782b438c62008088784060363762949595619c144269df00046d23869344824bf832000548531550c214c5b0b71a21b00197a1ae0e0438a50560fc0b88d01c0b0330d2002328171ae1581a0609782406984d95c26e0c85c8c40180d8ef808088784dd9e3108180658040b0124738de03a15c5a8e82ae4b49780a0ee0b47f0280867780011b48e1a4d12092fe8146700710c0046502e35c2b0340c11c2188711370642e45d8711880301b1df010110f09340424200788e1d82a80205812427c3909e1683f0bc1dd3760008da470d26890497f40a0243b8040b02484f87213c34c750d21fc3387195321c3100603607e0ac000a501a070a40b10763b43980219a144269df05457c5321121a1b04c8280867780b88d01c0d02e0011121dc0404426e104139bb3c60bc459e100046d238693443d46b80a05a3fc00002418020690001e4354528a20e82845580044a8ad170d31322647880014a0340e14816211c010cd05457c5300044a89d158d445c820bc0d219c000b410914a288a500044e8b8120d119a49c4b81d0ae4e00c92f0140b4b10d200080c040af1961dc448032f41c02400049a3e07b19a338134650040b04b46a0aa2500286602d1d623c891760dc6b8002533423dc5601235e31c6314035c2b00024949a91cd11a018800cbd05a35c1dc44870090310091af19220800247492934d11a01ec2b0bd8ac0003d87c2ef1340e04380126e0c82a0032f4168629ae07a54c4d000,
0x10009412684c1e615cc186f0b4060a582e35c001112441f21507a09401e238008cc03a4dcb994d00091129a0e1ee144010a60941381186a0002947980a08c514b306c1b604cee8dc1187848b8fb3c04582b1df3343f4bc0002361bc2200214c630c598a0003516d00a0065e81383817c0f4ea80126e2144d1910140012323048a921290481ec0c8c186f0b45d4171ae0065e86d0b0222001290f65f8028171ae3062e8339332ea00cbd00a1ea5bc6d0b0222764002464949312904905a55cc29be31a3a43c01d224001782f65f83dc050040b04b46a0aa250028168eb11e0010700803a4302c86c1081f41104728c074380752402002a0320aa0bc459e123e0a0219de0c6144269df0fc06cdd80b17a7340011b0d4ef42080014a0ac1f8d208203c4702a2be298230f808815c36136044264002254568891717a08e0085306d0d824023948000894bc22e1a45e8be8571c00882905f0008ad110d22fe5e9008441062381b0004568891700308255c9680f11c0a4610004448ad172000060d80702c0802340b9e33760008d8693461251781d03a15c4b918000559ab8260140b4348a4106238000084020801d8710b60e4040443c21d81980c06c77cdd82004c6b8138410024dc002470d268c260480e04347b0032f481c6407009000123a25334670cf1a009a1d40197a04c6b83a8270820f80a8390024dc00247492934d1a020901303883b17227071800742e6dce9a10640102c09213e1c84f0711760c8002034128141d81d0ae37873849008160658b51d055c9680a05a3f89780041280d028080642340703b1fc38ca98170c00a0219de05e22c1909c084054008f615a4dc198c40180d8040443c26ec6890f0a2134ef83d0d81dcf180023691c349a20fc05c300280867782884d05e22c1909c0840f8c086c11a0381a0790021c0648820065e89b82005c6b8560681825e06200c06c77c040443c235cdd9e300046d23869,
0x103001c049dd3760003584d446890041c22fc0a09d86c01a0708d8f00f859c010a608a354b4873254000152242fc8a8138210403301e00009abbc7b8170420bc089dd0540008d8151343302a01800e024ee9bb0ce0d4140152600281f0510b23b00e84702e018f19de0540008da2205e02c221cd074104ef0002361a81500014a4b08d0b11ac1144207d01a070a40220008881517e44a8b80a80126e3d45683902a00cbd02a2da1c42b80e0201c01885400e024ee8080280bc3a15f14c1a09800a07c1640b8063c60a01a9e1016110e683a0da080ef1bb00046d1100808e3481495725a2707c866114048d79050024dc1a05c01c040f19bb18a408d70000dc0203584c454934ce0f50544303603e05408823800444b51172254561d08606c05457c530682600281f05904411c8280126e74c8f82806a0c4091af0dc0601e007012774dd8c718c500d701700c78c0584439a0e8369de00046d112001ee1c44d03c030001002464883e0268701340f02a01800e024ee84137619c0011b444801de86d0002945107402e018f18a11560a01a80b0887341d1de00046c150d37781a0408440820008d84c77a19c0205830c350550005700740788e210074002314445fd070510302682886826a564970d60a801c049bb1020d4140a11560000f84a0e02947980a07c084089dd3bc02c221cd1f82d0bc0002368c02c8f80405442c86d044118360450008886a83e2200f80e02225c29405067042044ee80b0887347e0b42f00008da301a43503800214c1381181f000888690d405619c498ee3001400788e03a0301e8310ae038081e30100501782a2be7840d212004298a48a10500d440818134144341352b24b82a02102201c049dd3767780584439a3f05a1780002947980a00046d180d21a85fc1503e0024dc1a05c0664380197a07c001280f81ec131230f24920f4009371ea2b41983d000131232491e20f8009370681e41c83e,
0x102612c90888080228009370682bc091af0dc31c631ae07a0c40d05701c040f1808028078f080c04a090ef86500e024ee9bb01a0280006b22683401954044180228d600088915a2745c5f80100214c1146a8f22125a0908883127380181c20a04c0885b0ec0cc5703d0ae030128243be100451290c41fc1c808028078029d21640c41a81a3bc0600788e02e5b80b07a00c784070103c60049b88609801cdd8a70d8578049dd02a034050000d688c0e9871e45485311c0c214c5b0b70002941583f0d64640022345680104a0541a8b8bf81c13a0989791306a068ef0d2060018f18000d60208c8180ae0200a01e3c20f40701001a2500500c04a090029d21640c41a81a3bc054280113ba0583d0063c677cdd8000d6bb9008173061bc2d02e35c000260f901a0340e0520f61785000014a1a80d84500088c1517e0060340e0520f6178500001502943501b08a0842a0032f405c0c0270702f81881a0900dc038093ba6ec0006b09a028a38bc16e4b087932018094121df2ae3a4930f301436444808028078029d21640d4ef0150a00440b07a00c78cf091e1d8074101191400005286a0361185406c0a800cbd01703009c1c0be0620682403700e024ee9bb0001ac2697f0420085304a09c08c000d459a06c1405421a3d80d89a02e06003809376204098113ba00035bbd0340085304a09c08c350211505442f05f3041b00c92205c6b887932018094121df1b22240401403c014e901a4240542800f11c0583d0063c67844d0cc05406003809376204098113ba00035bbd4468901400214c354b49093920005293a0000a9120d42f0899150240423484e82625e48c928103c60a0108a81340f00c0070126ec40813022774100000d6ef511a240100a8010a608c1b02504e046280000a50d64640002a4468910017f0420085304a09c08c3500014a084540d91120200a09605255c968d2060018f197c0320b8d70453c22681e020,
0x107800c000004000085c002014001110081f4020028005f40244280400a001770032620100280073000819011006010068090040007b0000000180100008c014ae8050140011880305a044018070120002480200403c001a2014028078004a60240480f0009400400801e0012680700e03c0024b00600c0780048e0440980f0001340300601e0012480d33a03c002440080100680023803c0e00d000e9c028200240140011901a0340981101e000d111d0046500a802000e9c8c01c2a42980017a2f03501597c03454436000012354bf8192f20080004c2fc914d1979030680360002f05f911a2a44c05cd08190000110095641a058cf81900001100a082ae050548020001348e813206008000092320485386c02a000e20f8344044a12120007148e80f200064001571620386181900055c5780c0d229047000402014059500160012991d0142cc050004a0474048dd0120012691d010660040004964740389500e0012491d00c6580300048e474019920060010011900a014e901501e03806000230470020040b0000580ac15c0040093700013024046000000528000540901301009e00c0011701e1740180022a0382580300044c060fd2f00080031f016300f1802000c700508c3c2008003190123ecf0002000c5c040563be0080031500e2fcef002000c4c030133ba008003100060ec898433bc258459e122a134ef98802a02ce68080001b80107213c1d81980c04a090ef8040b02484f90620a04c009371e8048d786e18e318d709a02e1940380901a0280e8d31d400c029d21640c4dd8350347780a8500227740b07a00c78c100020001ac0403603a190210400580049b8390b60a4ab92d0246bc370c718c6b81e85701c0400401403c7840602504877c328070127740680a1a400c029d21640c4dd8350347780a81802c1e8031e301e2380006b4000087710a2020e45b0b70ec0cc0001f0360f85282b07e0080e905,
0x408000004010000000340180280100e000158000d40000400004a00878002006000138040a40100017d00e1ec020002f60182f0040005e40281b002001668000a6038000006fc0082f802000001bb00403202c000001aa0040b81800c010050080060040017e00018c0000a00089c008f700e0340280073a0006c001000001790070aa0240500045600c5e0030160010200114600403805000e8404849012001578030f0038000005ec0040080c006000560090280240100f0008200700e01e0005880c01803c000af00605804802006000ab00f0400080000801602c0100000a0245700900000106003]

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
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨3, by omega⟩ false x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨2, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 3 f_4 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_4 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_4
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_2 ⟨3, by omega⟩
    ⟨(fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [f_3_eq]; intro t ht; have := lower_3 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨3, by omega⟩ false
    ⟨(fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126205__k9.Helpers

theorem PEqualNP.Outside.V_meta_126205__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297830496301220100 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297830496301220100 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126205__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_126205__k9.Helpers.lower_0⟩
