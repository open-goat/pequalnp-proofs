import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_126407__k9.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (1537201849647512816 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (356258876 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (5436 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (118 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 3 → Bool) : Bool := (6 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [0, 4]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [8, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 13]⟩], 14⟩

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
0x100000000000000019e000033b9c000000000cde6a0600000000000004096c83cce6000000065f2d95416532600006480000180004800000032223000ed6b900063c018e80c000000208000000006371800003fd680000000018b7f62800fd148031200000031000001440000000000000c3e1800620f2cd64007e2c70a81002c02c007d801f584c1800000ec16040000000000000006000000005fefc0000002fa00000000000005f00000000000000000000000bdde9f200002bef200000000000001415c00bc3e2ee00003ddec00003d6ec0000185e8f3005d6e800b9dc800f278dc4000000000000000000000000000000000002e000005bc000000002dd6d56a0000ac0000156f0b65ac00aa000000000005aad3680059ecc00b280001640058ec40000000000000586c0000057c015e00180fe7e00002ba28ae2a4015b00000000000000015a000000000005640158ab801de0000000004f005588155aa000000000002a627000000000a9544003a0007550a777001daec0013800eb089f6a0ea7480000001c8306ea652870441900000007ca797cbca400000000074539474d000000000a652dcee6005280000001ecf4e5000000149a451dc8790051a8a5da250cf05c00508005ba08fceee300501c47617a88eaa19fb8400a04fa78013e0000000000000000e09eb7e7800003793add0000000004e37276004d8b89a1b9d000005a2ca6800db6d0d85a4c004e67137000026c00003640135004d00133004ca6200004c1b099004bdaf2e96cb130d64b82c20210281c064b008080815,
0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049fde00000000000000000000f700000000000000000000000000000000000000000001f499a8002549400003a1cce4492400001ed00000000000000007100003d800f5b4c0000000000000000006ad2f57a7d1e70000001e6f28000124f200247e300788000000000000000255a3e1f077c683319779a0cfeec8bb9db000000000001c0b05737a5126ce66b3196000000001219032a3ec98f475911c1646c8e920031c2800637698a18ecf63ae000075babd4e980001d2098241a008d244144610744006ee873f9c000000000000073400000000001cc0000000000072c00000000001190072b92000000390000000001c7e371400000071387c20000001c1004600000480acda000070000000000000002b0022e0000000000000311863d000011e00000008a8e006ff7c00360e11a000001800003580000002210c5400001a800000007c1e00040000017091540000610037a008b1537800dda300000000000000dd30581150000372000000370bf000036fb6da80228690000001b45f22c0000899a2240088af4cf1087a29790e006ce1a89002ec6200130021866328021653850036400440f10fb1d86bc00000000000000000212000000001ae000035bac000035600000000086000021000002eb54000021573a9d400109a7320960f06004174c0000694a4000d18c00b8820000042d200346000068b42000068000000067c0000000016e00,
0x2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f40000000000000001f300000000000000000000000000095b56540000000000000003e4000000000000000000000000000969480000000000001f1007c00000000000000000000000004a00000]

noncomputable def c_K_3 : List Nat := unpack 9 c_Kw_3

def c_Sw_3 : List Nat := [
0x11da17c1181403e0884b820012478808d71da108e200037a044529c31901180006e2322bd008d50006f4088a505e354e18c21dc2d89a13738c0003711915a4c8100092c0660b099c26454c4691802807ccb0981da108e200037a0a85412b390474230000dc4645680826e050d11a13404f40495008a0025400841c4ac2512b12e354000b25564d82513826e4d8000b2570540101692d059c0015c6c44f4d713d1ce300be1b90000ac6a8f734611d288e90006f41515a390038749c10001b88b8e80006f41b95138a038741c10001b88a8eb0006f41b95038a108759c40001b8899850087001a1f40161505406c07414c008c40a4720748e801c70475842388000de81601a46ce18004461317706e41ebf52297120c264650020101b8668cb001329129792e003cb88f11e05c00018041ee10c18011886d03d0521420012284c4983d4bc8011881983b8520e80012284c4903ccbb001188220710521400012284c48c3c4ba0d202e31868182014468001c4234670cf19a3445cc030c73bc774ee1db3b46080004c336428008c436a5e4851740009142624c33e470008c41785d8851730009142624833a2584b1c21a27a4f41e73cc7d0f51820007188d9d4304000d291a3a6608000fb18e748c10000963100d807386010e00c7056118240470006f4479bc390078c18963844708d91a02e310c298d3820027698204201ce180438031cf29232447d02398d0006f43598638a078c11c10013b4df98500e060021c018e790f19e23c27d0e180037a1acc29c5086200e20009da6f4c691a12c7088e11b31a4007f81718800276bc8378738de0004ea720e61bc0009c8e39cb378001381c63946f00026e230460de0004da714e39bc0009a8e21c4378001341c13826f000267386760fa000392708eb9f400047ce01d63e8000369bd39e7d00040a3787208106d02e700e291837a754e69bc3a272483890188764e19c238c002879f4,
0x144e1347a0f216c080048462cc594cf15937e71c3e8230282d84087c052704110c2148010e003d0e606c2401800e70c0004d37c710378a01f6298390043800f40e0053881c4580482002d0608a308e2003080037a0580682514070c618b317e394030c728a19c8d9c60001347b2271e83c92487a1f6298029c40e4010e003d0e62c4388b009061c7e0471001848d8ed0ee19c3d0be0001347b24949a8987900618e3840581114009406816386000de84214e010e00343e825c740eb30a7108d80009a3d8790f444c1b87680a234250c10e22fc5f48a83a11e7208d8011883b4850001ec6811306b492934260ee014468568f721c3e08980034089924a4d33411c7680618e1782983a11e72071878114140359c52360007b06b1f01247100f0241bc920570ac002650092f03546c136258001558c226c1146302f1e40288d0600ca0342a00b3864286101001c0540f1c103a10ce20280884608d8000d246c04849338679118d500c31ca08490f42f83b8671c42ec0022548e9252680909a308021c007a1cc6981b090060039c3000024269be3881bc5b156184718001bd0087001a1f423625c740eb30a0011606a0dc294030c72920fc4687a17c0a02211814422c2005538e3945f8ed33a4cc1b0a516c360598c338c0342a1c32360008da010122c434b11150018638cf3041d8d90f402a078e085b2203dc0511a0c03c8328d50501108c13f0c84280e84338846c008c415000100a080d288d220f60983b4721b61f0018638ce2426080024d1ec130248f833a3544a182014468bd1130501108c0f42ea2e88500618e0f83b03002a078e085b112074219c4236001040691ec130238a8002124620640ea6dca58004020250524f4883dc5280037a0445282f26c70c610ee16c3609002001247c6484a08a1187693238c0003711912e0500f9931ac644af0200124786414f01c704001bd0542a09584605e25c6a9c80001b88c8af,
0x105c1c8e18043800d0fa11b12e3a0759850902cc1e8a1000135020aa1544102c80f02424c4917000132912a0205409c698be01e048550ef2081606617000132912a0205409c688a207e6a8b780f0242b03f9a70343286e0032122745100c2324e44c8b411a460001bd02c0341282e0e470c021c00687d08d8971d03acc28481660f45080009a810678b61984240b86d10403cb91b01581fc558630044f8d78a21340b40d02407a2840004d4080945a00f1541685d81503c3bcb59a40062800400b0a821cc18122561b44102f1845c0481b1020038e080037a0580682505c1c8e18043800d0fa11b12e3a0759850902cc1e8a1000135022301440086c835058064380001ac801111780562808e8491660f45084a08a324641d02c858c0004d2ae22c1016233657ccb95d324000ae2044048200287a0400243685f0fc1f4118140922cc1e8a11040886100009a811008720400242f87e0fa08c0a04903e04c110c205c09406816386000de84214e010e00343e825c740eb30a120e211b14000026a261e40f4021c007a56cc787a22e7203918e1683043d92b0261248d81b042060039c30001347b86f0903e43e0720087001e8ea1f42bc868760f40a4e08713181207e8fe228398238ff1683042e80037a058068250e870c2a8401162888d9c7000134798a101a094508ed02c70c0007a162184de8440503c88887723046c0004d44c3d8790a00087001e873246488fa0a0042060039c3000134e206f0f40186394428416c002261ec3c9798770ee1e80004d1ec89c598f90f80a4e08af21a0f8390043800f40e0053881c4c50483161004594d08e624001bd02c034128a138630c598bf2942d88d9c60003d826a271e41dc500fd1fc450730b203a19c3b80037a058068250e870c2a8401162888d9c7000135138f30f4384058110087001a1f412e3a07598504a0340b1c3000280c20b237a10c0e9c42360186385b2221e8000f6,
0x107a0c81898204a1b4a399a2600500f82309002409822184001138f74022bc561ed01e0485607f15618c0100802e2680d02400089e540af2b2810690251540089202c096064000d60128886902b14400c0c83507627c1202d00089c1422246034c508a916e00c2885901e0484981906a248010081b017c6a8490182b85e8822e005c0800e3820000281c3886f40b00d0c81d48d9c306813c0511a0660f419031304094368142045201184801204c110c200089c7ba015e8124458262f06cc0083d1884484600037a1ac2811b38a000d1af42361b9258820020f4620bc072014e21122a46f8e280438006c1081800e70c3f00073a4617a11a068010e00343e846c740eb30a0008c11a0dc1f8698970000248c86d0023103310f09e0288d03307a0c81898204a1705a898072010e001c00a7106981b042060039c30fc6549681403e08c240090260886100044e3dd008ad0ce1405e8ae014468198251180982480214400c3900c0fa0206c1700da040070d50020f46203002a078e0831064608e280037a19c0b8750282041184801204c110c2280010e00343e825c740eb30a46c002271ee8050106e0fc0082c051034090002271ac8946a0d204a1f40102c0321c0000d62f0351110d20561c80186217c0641a8510b20026520244a8886986d0060641a83b13e09c151c80a2164010081b017c058110920301303738a5c00806902a0c00083d1881900681638646ce080044f329778095e046c35867006064160b91361442c000050889142251a217c0187017236c1201a00089c142282f033c248200be1f83e8002b8d542410a07a000cd82504a2840004d07a1b41e80009a3c81282001217c3f0230281240f8130443081702501a058e18000906f42181d0ce170551c42362cc4580009a89c3680f0247c8279771a0608f60570ac0085f0a20b42ec0a81e0062800400b0a80305a0b62e005c36882020038e080037a05806825,
0x1304094000f908c1f84b81c08c001138f262813c4a1822e62c80e91b12c2cc8e02500c31c0b97909c0f08c1740700f426829382010e001c04006c7601800e70c002271e4c50378460281b40f87a0121185307c052704aa03c230088610a400e70c003140de4641005205c0e0021c003806c108180023105e04f0144681983d0640c4c102516629010007386014e208000089c7b8170040206c8a105812c0c80b02270c0180c10e60c0901725604c178c204009c151c80006f43887e12e19c002271ee1b8400022743801689e10c60cb686325604c178c204009c151c80006f43887e12e0681200044e3dc370250ce3804307d010040071c10fc25c238030ce0304398302405c1a00a2340cc1e8320626081287b25604c178c2040001138f70dc1a438801188194301711405c01707b2560bc610201d200804017026374d583f11a460260841324180800e3821f84b80a2340cc1e832062608128400aa71c8d80044e3dc3706905619c529081be00c1d89f0480b40880b1421f84b9c300089c1406e46034c2380107a3108a9bb2fe0e83600037a0a81387e12e7208d800346bf4372310682a45b8030180901680f02424c0c8351541f8490cd02e11c028b30da2a02780a2340cc1e8320626081285c16a4bc2504515819c0a01f04612004813044308e200044e3dd0082004c6a4b71992624984d8020340901b9c50006f4070100fa22c018a20100300b8341544801000923e324e087e12e00113ca84022c4370d208e010e00390e22c0760471001848d87e03800113918492c505980107a3103310f000e7579a481500000281c3886f4089c315002c0022740202458a232362a8370d8001328048d51160080401724c7b8548b71b440c004a84022c4690274440d0010da20626c6d8b904c0dce2803144020551eb20235c5080c02e02c089c304e0a8e400000a070e21bd0aa100600e733e4d4008c411646ce383409e0288d033,
0x104a03c0907f0c63c043002034090018720c40ec0f00812a3502302b04e0981100706c70c00227236689111780600084f09d000358690d45b40780083d18814c2e83a0d80c03b01503c704001bd0547208d8001e61b98f8263e200c0602405a0288d0cf07a338c102501e0484981906a02c2d87e12e014279c4124334030c702e4a02a0462324ec6e84000089c790220042784e83b04e1b01d0530bc0041e8c40600f80a81e38246ce40030e45c03100b0b61f40412a0560186384602e19c001bd06e098218100441f84b80509e710e285400089c790d20803280c84b0921880585b04c0dce28020104a4938540561f84b80618e0f8180150d246c0083d1883880b80000a13ce21bd01c7042300044e3c8693120440c00a8692360041e8c41c4000de80e02010c2380c1220d02f02207c208a300618e05c2007e12e014279c4382118002271e468c2a01e02a0c00083d1882f45711b382000de83704c1f84b9c50001b8d1af04948a41104308e03048834146098460501141e08d9c5020038e080037a3880b8460020f4620220fc25c0284f388001138f23463c4200151743d43481008611c0609106828c1303738a1f84b9c1000014279c437a154200c029871c8d80044e3c8d18f108e0880a08b03e08c2400918a088610a00de03c090570ac0080405f01616c3f09700a13ce20492e02408380044e3c86922844a10c030c708c05c1f03002a078e08e40d00a0221180020f4620650c00d83f0970860342a00000a13ce21bd02270c8d80044e3c98885b098210010702e000c439830244ac6300a2340946a8ce19e6081b07d0100400712a08e030158270d80e82985e0020f46203007c0186384602e19c0a81e38246ce400037a044e187e12e014279c400089c7931134410c2808a0f00041e8c411216c0e843388230130490185c00800e382008f992925049c2302b38a46c002272361a4d10f10ce0288d09407a340f01df,
0x13860300011a0561bc5c09a02803c040570ac1b80e0001aa8101200320a1647b10c02e1041a8020440ac130232f66e0ac11638c3cc8582e01c0904085a1101200481300c31cbc84e078460bb0392e8134149c10700041e8c40243480e0d13e8010e002000a7100d82103001ce180c08c0008d0d40600b8070241021684404801204c858f30820b0019050b03d8860171a4070689f40023100900618e118bc84e078460bb0392e80e01e84d052704021c0040014e201b042060039c30180008d0261a20ac018b80340500b8410960011182619e098250450264b86b1940b42204c0b50b8198008c4024018638462f21381e1182ec0e4029c42e80e01e84d052704021c00da06c1081800e70c060002340241200204437c26083028378d68004583501382301c68ca804529c6e8ae11739007c240090260b82900618e118bc84e078460bb0392e80e01e84d052704021c0040014e201b042060039c30180008d0470240480e0003020200401c00035c1109002e0026581c3500500002902e5d81c00438006c1081800e70c1e8b3040014e200c02e088002270281f84b8002341b80603b03c0202380c0560d02e8240280880281c3880c00022723605c140680f2004620650c05c41e874256174221180006f40880b1400200708b03e120048c50de03c090570ac1b8489c32360007991b0dc68c6a81402808c6119000002003354402038340790502381f8851384608d80107a3107101714a6b09e0031081300100808e0d01805d0440380602b00a070e204600089c8d8261a80900880b03212ce18a52103780180c0560900d005038710002272360986780e098210010702e000c0603b03c09c1307d010040071c10000140e1c437a044058373863504a8460560880022723668818019096008040d412a118110cb006188d296a2e00ac318ab0600011391b3448881b8011883880b80037a0380807d3827c00511a3de4841e982,
0x80618e1180280200800c0000025604c178c20ea0043d8000003dc0285e0000007a8021c6008000f30081e0010001e200c298030080017e800114000020005ea00832002008001778010020f4620050001200210e0140100004700a0740391b0009200203a00a46c002530061400191b00092c0000d00046c002450041a8021c4004001df00711e72001000792014359c5004001e080302c70c010007760000000b37a0140006a0040d42080301205c010220100981b00738608cab91638c0ac060000de02c56814016001ce80a0144681983d0640c4c100e04a000d100b00c31c231791f8620aa83c2305d8308b10285d0c098006c01ce183d15e3e8750293821cc1580037a02c0291b0006887b00e07e2146e00201000c04817076078110950380301382a390238140680f21dc0a08903a1a8021c40020f4620e208c46c8c02b0006887b06b016130058001a20203b8790d00a04703f10a2708c08903a1a8021c4236004620e20660f4c100800001c1b0410580081100c05a0680180902e20c0a02b3866f402846000b440580a23402c190313043b80e86a0087101408e07e2144e11800001c1b0410580081100c05a0680180902e20c0a02b3866f40291b07a094002d1340020b61432202b40e86a008710710460020f4620ba1ea054348100a2160e091b34c03c040f110c0781382a390000038360820b0e19bd00a0ac0181710605066009196070010220180b40d0005a268c058190580081100c05a0685c014016044e180024a6f40282b0000ac048110162801100e11607c2400918a70c001250561bc078080ae1583701c37a014000d5018108021c40001a4028a70280ac00315008018638460b8090180660023100917909c0f08c1760725d01c03d09a0a4e0804380080029c40360840c007]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)
def F_4 : List (List Nat) := LinkN.enc2 3 4 (LinkN.rowFun 3 f_4) (List.range (2 ^ 3))

def c_Kw_4 : List Nat := [
0x100000001cb00000001ca4c400000000000000000724887200071dc600000000bd15000715c400000001c32f0bb00000709c1001c039c0008d304bc00000002e800000530000000000001bf6f9bd000520000000000000000000000087000000000000000000000006700000000000000000000000120000000000000006f1bb0000001c006e80000000001b900000014006e000001b76d8000001a398006d52e6d0b92e0b70012d6cdb2000000000000000001b1000004b000000006c00000000000e5000004ad2a000b600000000e42d529000004a1af000422180049cb46b8e300034214006b484199ac00083194826ad26389aa001a9001256a1a7001a6001a5490000000069123000000000068da2001a10012200000144e10006448481680b367d2047cb2380df00033478801fcde0019e6759c0011d66d1c0011b46800000000000000000669990019865c00001960019500119461940000064c7e000dd000000000000000648b100191000000000000000640dc0018f0000000000000002c0af000000018e000000000036c206346345cda4598c000620018b0518a10400000270007d0018904d880981f078000011518425140403644f0c84e00000000ae001876180000000614004518444c000000060c00609810018000000000000011244510000005fcad5f87c2b0ab0010f5f4aa360a91803f0005f35c4d2a03e0f47b000003587a354310f0300017c0010e29d0d000000017b5e97900000001785dd0c000005d8d45d57400173000a61302f5c90b4284b1781d424d34203b0b84a5c45d5c0a51e43a000005bd6e000005b4d20016c001070016b5a969000a441968000d128c490010517078000d016c7733c1102024008040040d0180302422,
0x1000000000000000000000021d0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001041d800000000000087000000000000000000000ce000000000000000000000000000000000001d4cd58d62289610000040e1b284a01d0000010227d014000086a195815f00000578ff8615d85c000000000000000000385a8595c856140015b569595600084e12844008420f0020e000000000000000000393309e2749c0b557165563f8fd3f20d5555400000000000002126c9a264cb3295354a0c82c00000000007326072544fb5414f3e94e1614d25d4c52cc9258572560a3e4178260881c00002068160480c00002020580c0a400000940b0151c4000014a806007fc0000000000005240000000000007f8007f400000007f00000000001fb000007e800000007e40000000001f87ddf600000001f57d1f300000001f2001f1000003e0f724c00000007c1ef000f67b8c800000001ed00000521ec3d4000000031c00000702480000000000f4000001202b06400000470000011800000000400f070000006f000000000b0280006000000453183800000000007ac00000c53cdea0000051c00000f251800001e9001e800000515440000079c0000000000f150c007994200091001e531037504f07904400000500564fde310c280a800000ef240ee0003606de223c0030c8e3b5e13086e780000000077cc14f8000000000000000ec779dd001dc0000076c007693d765d875dd600000001d54f000751d3300eb000001b48d3a8007488c22c004ec8a3a53a2fc6c1ac6a744e84e538740be1a4000d4682245573c004dd3600000000004d4004d000001ce4cc00001cd00000001cc4c800,
0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059d66594000000000000000000021f0000000000000000000000000000008780000000000000000000000000000000000000000000000000164]

noncomputable def c_K_4 : List Nat := unpack 10 c_Kw_4

def c_Sw_4 : List Nat := [
0x13e400037117374014ed02a22a7d00481d3e400037115316014ed02a3167d0070263e60003711333a13c0b9f10027a90d0a013e1cc00222238708de1be3801bcaf8000f00e44400833802c4d19600e054e813600132911a246ec5f8bc17a2bc000af95e000358bc17a1a83481599c0d20e865000994890be8d332c01c8e87f0fc37400180400ddc8c00c0286588c91a3281c08d91c2300025415b160804970ba2081c80601432c650381180460acc999b1a8130768a927c254018f90600ec178c20043e06080048a131232481f0e605c8212ba4b82d0b9000804031586a82bccb0211fc4b83b0b9000804031566a82b4ca05b1740300a0971fc66c108703866585c91700080501204950564c98530900300a0711f4084381c13282e4c9800402809024a82ae66c1199d33866c0015c6c46e00415e1d20b8000284505e01337d19e6d80415f1d212c000284505e81337d1a25280814c1962744d9b52b8000e211a339328d10ce0063e4a50951fa6d41d82f1840087c0c124a040a614b1900586700048a130ce4cb35a0087c05535a3047080048a1312419d29c00c7c94a2aa3ecaa15336a000264cb336338671ee0b2854ada1442687d0b9b5000718a6a0436a000d294c4066d4000fb1f2808da8000963e0270173e2004f50f90ae2584f87300a7687b9c7290028db0ce3dc538a694c02c3e0dc1bc3e4002769b506205cf88013d43e4ac21141e87c399bc00a768239bb3e8028da9f20013b4df9b802e134009ea1f255d0820e41a87cf88053b411cdd1f401e6e0f98009da6f4de14c19c7b8a714d37c6f4de0161f000276bc838e7fce38004ea520a41c70009ccfb9fd38e001389f63f671c0026f3ea7e8e38004da7d0fc1c70009a8f99f538e001341f23e471c002673e28210f8003927b903a1f00047cf520643e000369da40087c0040a38e7e4e394902c7c4fb1483dc814ff1ea4027f0ed0931f0824fa1f33ee00287a1f,
0x10e45789702305664ccd9870367c8c48463e6014ed0c507e7c44b0004021a08c98d048314f88053b4004f500d43e534dd18b33a001118682301b8b80c507e7c4029623b400100868012464af0001481e01c8001ac3516693600e0544d0991304d8004ca4460a8bf1520722203f000016324a89520100a0b516b0013291182a2fc3509b1362bc1fc5880702a0026522304e5f86a1782f45480000b2a482d050009940a86a1792d601c0a87f0fc2201c8000160e8168e71bc0026522304e5f86a2256f04d81000702a1fc3f0dd26c000058a40f00e49a80099488c150252d46580381523e67c448de270000058d20ba3a02493700132901a234488981395c0063e43c9e007a0f00d03e04e008748f811a00004a0148e925223991f0494018f9142278929001c23fcd4800012e647c04d1d201c0a8ca1925480000b2061d4190540100d03385c2103a40215c02c088678720460ac4b87100c534004a8162ef5dfa44494469111672c0000b80a40f00e40406739c002650094440916690800e6781006a16237c5e89802c0008403a05a1a01c9670012a058bbf48e9288d22244a0947485e05200c7c9011021904f083200194198ff1c86bceb9a32625ac010f818638c7492110e28c3a82e084214ae8163721ac0e000210170110cf0e408c158970e20e81686800c534004a8162efd23a4a2348891282559859c018f91aa2841803b05e2388e00429a574db80099402500bbd4929112511a444890ae09c36a338ae000235328e21a22ba00c7c83836a1e47603d0783b8550360043e01a88400080523a44494890261a32381c843823056664cc1c60180508296738a0025420600a46c1182b12e1c4060142326347f12f0012a101a054128000211a2a00882d0230563e8004a8400568579190420883b1c209000003205400010568fe2d4724060142ba4648d0fe2364701087037e654004a84068240215b31a014ed09131a7d40481e,
0x10cc1bcfa8ab1540d8088473e8534002010d63e02487f1721803e01b3e4184231f30701d0da8642ba0587d05943e004f504f0fe1381884d02e7c4002012301bc3f0021f01542088a0383bc5a0bf05c0001d06912e864578c63ea02c391520fc180308463e61d03e01b3e45740b05943e368799f40027a88b8fa09c0c4268173e2001009180de88c3f96a0101c0058320504140a14b0e200100ca84469152404c48c92cd197f0fc6706e87e2c08603f800012359bb82b0e000c7c91339a5b0f41913de7dc1806d22043ca08af18c7d4009ea22e47444136016080450e80ac588500b813e2dc398b600a768220193e20280214d3e40087c08f0665705d05b018340298631121048203836a1c0000b299402511a454901312324b3465fc13905018340298a93c4414e417d3c600c7c8300760bc368021f0154000b20129152404c4963e05639d20800c7c83836a604989063cc63cf61f60601b48810f2822bc631f50027a88b8560a80c8c68220ec2805c09f16e1cc5b0053b41100c9f101e018a69f30043e02a84111218c2984800002522a4809892cd197f04e2b43800c0284102d8ba2b86200d9f209014c31889314118f98080505a82b8cc0e01c4002010df2a11191b22e1c02b04f0027a83e1170367c82703109a05cf88002301be548fa172180308463e60e03a1b50c8574498670b287c009ea09e3e82703109a05cf88002301be54a4622e0087c0550822280e0ef1682fc170000741a44b89415e318fa80b0e45486705943e6b4a70600e8184231f31b43ccfa0013d41c02b04e0621340b9f100046037ca948c88c7d12a3aa34c000490d4794010f811e0cc000d448c131269a31ac0ac6822512e0087c08f0661a4168ef1682fc2580048c131259a3056344391520ae3300006f2fc88c8d8703281c08b80c0285401182b25c5783900040202254071018050388fa29e000044a82ae1c81182b0e425c388000112a05895e,
0x133a7cca68021f014c0287e31a768002010d12a0260ba0063e42c20c36a000260f01e83e0ce87f0205301c0cb13a2704d9b50fe0010086b09812429810298204468b51e0198379f52563c4288f53ee390a208628e7d8010f80a6064221f10e20182281320a7cc5d0040dc048009ea01a87cdd18b33a7c80287e31a768a68004021a25404c4482bc409251ac0680814c1061941a8e208400100a44012925121a248e11c298031f2358538af21414c241100780680206e0247c81f02700c114099050027a806a1f37462cce9f329a0087c0d000a1f8c69da2605a05d0bd23c2ec3b8ef0e200100868950130bf8ad21e040a612916a3c03306f3ea49cd70c302211cfa14d0001ad049a20923400814c1744a498169018050680480a62d4780660de7d4958f10a23d4fb8e4288218a39f60043e08780608a04c009ea01a87cdd18b33a7cc0287e31a768a68632724143402d000080381710640582501c1de1c4002010d12a02617f5a2440018f91ac35c5783c034010370123e45341f0270001ac8d8254923510222408e43c6893234a770bc8b03da7dc0601414621c9094a05007c151f400a768009ea01a87ca69ba3166742a0322e01f8c6800016080510bc24001c0a8802080580e04a1161ac590be1de1c4002010d12a11390500002c4c951001328670d20545ec820000161706993b15c244fa84b05c2300f82a3e8014ed0013d40350f94d37462cce808068420498672e01f8c68004021a0048241de0804580702a2006f8bd1642f80000b0940b43401c0d60026522544e0946e806084214228133e65340006b23668c23a2618c0108e0190887c4088473e81b8090013d40350f9ba316674f90050fc634ed14d0008043404c3468905d00001615c1d02d0d0048370040340f4f901c0d604c2280604e2a0a69f30001ac8d8471a80947a8af00e0544d0991308580011899470a541a01ec5f84b8031f21e4760190887c488942,
0x1098688d00950063e42b9551f6550a99b5000130cd8940063e42b9561fa6d41e0ee07c4fc5980601e7cc010f806a20c0200a3e45340006909867c1c0102980e06589d13826cda8000983e42b8102980e04e89c1366d4018f91943205e8040142c40300f0220600f8ea14a0002e88b026124350123e81584a81906e0901a13601615c4a0c90027a8068fa43e2580f01d0127c81300e3e67c4a68000d32a46988d104040a60fd1f83ecda8021f00681e80048e68111a440983d4650031f25841803b05e238000f60569102685603e1b02800702a2e8058530ac5ac4a0080503742b8130300444807b0063e42f01212a17c2180601e1e814804014328fa0013d40347d21f29a2580f01d0127c81300e3e600034ca90543240814c0703204e89c1366d4018f912a324430f41b64f0859043ec2f40200a1620180781103007c3605000e0545d00b0a6158b58940100a06e85702404c009ea01a3e90f89603c074049f204c038f99f429a00034ca9054130650021f050cc001a07a00123a4e0983d4648021f00d85581a07800123a4a0983cc5e8021f00d85502707c00124a4a0983c45880005a39c5881c274200000d444a89c6b0271a45f45d00702a328648002fd328151781a614c038ca1922f43e8f62902e86d9eb3ec0542b00815e07c151f415c244fa8053b4004f500d43e534dd18b33a5ac1a13601624c339701f46344a053000804340d027a490038152085ac53000016002652301a85f81502519c3485e8072447608585036c00014228458600bf17804c094678ba00034c9d84b05c230002284543586a02715e00c7c8d50600ec178004443d9778680063e46a9701421c41803b05e2380c8443e20143f18d3b45345d0004021a25405314621c94140156044239f4018050510bc24c43c0381516237c5e96b0d41a07787115e5940b0031f20b0da8102983185987f2f8388210a807c09c03045026414009ea01a87cdd18b,
0x13b43387e1b50560cc4189e000134351c4054894138f81ea1508c00b05e001bb81502a0ac0018101602c158001ae0a01402b0000a41f9b8028001b101602c0c8004cb0560ac190002ba0500a0320002cc1d9490600025483225e0bc000070603a4388d31022703c9e12b40902f0120027a80681b43e0fc1b8190647c40f01d012098071f3052010051f21a05343f0004020bc1295c21c10c0300f0100a0b50160d0158009ea01a06d0f8120bc0a40200a29a00c7c8a10e234c1803b05e2383f01e03a024f902601c7cc680004029101900001614cb59030ea0c82a0080680a02e1081044942b8dd02c2101a8850842544b00c0282885e0d704e018079f30ee2ec5381a008028f90021f03b03c8190ce534380711a6340002010981f8088c31c60087c0c10c82544b01803e1b02800702a2e805853064150b585c0100d0840710480a06e8161a6048098013d44507283f06e7c40f01d0127c81300e3e67d06814d000804263bb0ce0903406d0043e04d89512c004f500d03687c1f83703219ca69f103c074049f204c038f98d0000804260f60e00600896709e0fc310871460300a0a2178100070771760940489c25a394411250e234c0200a3e4018079f329a15c4a8963e8340002010983d9220670101c03880b0a80c84b8d31ba24c338120127c80980e3e6340009ea01a87ca69ba3166743f0004026807b1c24444604e0c20c81a0120013d44501f837032534f881e03a024f902601c7cc6800040268c7b04948a26cd81321a20300a07519a4107885118e2c07592300e0545d00b0a60c82a16b0b80201a1080503740b0120267dc010f80da1a0120013d40340da1f07e0dc0c9f103c0740482601c0b0da9250e23200200a3e4018079f31a053440857000804261a112c2ec3b80c0281d46682501225c968e5184384178021f00d4328040147c8a68584380000596443a58c0b07f1f86d42b8102980e04a0711a634000201,
0x10000a0b782f1481e01c80059a050108220b43982d80c07608c7f03005e46c190620300444817e3a2294000280401749c86309273c8f8140100fc2e0400bc00c7c84c0ce5741585f0860180787a0520100514d3e8094049f20027a80982d01c7cc0004d0d47108e1122284583482a0900886782f2bc0c8000b104601c0589a132260158530001a4151191f21341297e028730cd02302865ce204829e0883b19018e144a31843b65e0a69f71fc0c02000e3e60bc0603b0ea334190710001343482a2323e41297e1a814cc71ca20c3f81804001c7cc1780c07640c1907000e02c820f410c79cc11d62ec000140532d60aca69f60001343482a2323e41297e1a833838a1b2320c8178001a8094be97e1a22bc380533440acd01d30000a0ba91a04a024f902f2360c8310180222403d94d3e85d0b99d22542d40403f0b8100071f306620c4f00009a1a41522623268c7a8670a618c4482b1bc4e0000282141747404926e0001522640a8901385c0063e48704c04a004f50290080284f0b3082574090710127c81585f086018079f329a19c0004d0d47108e1122284583482a44e0b40380b0b84045484300c03cf989a132260168013d4094260700ce0201f8dd05617814804014534049f2000134351c42384488a1160d20a913a250e272c6891328c144638b01d648cfb8210607003b80c076578508cd0644100380b1740a02985c0100fc6e8cb36a4045484300c03cf996b056130148040147c8a680009a1a41522744a3dc8d8d405a000141090940b47391e0384e89000044e894138f81ee685012042fe170af8743660bc5b0b717000026bbb4441bc2a0031f21502e00009a1a8e202a1e0894138f61f01c0810ce0ca6ac158411c43fc029da0140101487a29a7c80004d0d4711138f10ce408ae82b066194800053b403c030430be534f980009a1a8e22251e61710f0532d6000141660960b84601f0300444807b29a7d002902,
0x13743ccfa1150960008d3160180841107605e0c0998162da0301d8230800000220e0a60841105a05e0c0998162dc0000220e15e100218250127c82000e3e60008c8040d2140320b90c00e43e01b3e4184231f302a5741585943e004f50d805e0c40b9f10960011111a22c1bc2681709a7c4ce80022612cb188406a010370121ba7c8010f806c2a80a8000500800380b100410158b217c1280e06b026114030b102211c1c94d3e60201f82603e0a8fa0ae1227d40295f052568ab9582b287ced0000541a07891c2360b80380b0400ac57828342750280e00d80001522845409c1302000e02c911d90a0380360000505dc9e0db1e8218a197f0043e01383e3ec12c1708c03e060088b100c03c1c8031f20542a0533e80201f8dd056048098013d40340da1f29a1200f01d0127c81300e3e6000150f60d211010007016490d39a63bc0001410d14c4306007d12414822004014534a400807e374158120127c80980e3e6000150692363d42a02000e02cd20eb0a0380360000505e8ee8b018e144a29120043e00d03c3ee12c1708c03e060088bd0080281c94d3e80201f8dd056048049f2026038f98000541a48d8f30a600c7c815088148490dc268058a40bd0080285880601e0440c0622360c8218250127c82000e3e67d0a68390003d8349190900081c8f81886180d03d00091d290f50880841105a1cc16c0603b0463f81802f00080d028040862501c8003360b42b8390003e40a81905a054a680009a0e4148560d03501788e0001352202d0906d006a1f29a674c59ba00a150149da0887c41c80009aeec0a80807e2200a935028000152230520841105a1cc16c0603b0463f81804001c0bc8d8320c4060088900f600c7c96109817c2180601e7cc3d029008028fa0250127c8009ea01a87ca68240680501b8053b4110f89ba3166741680009aeec158390027a83a0cc1b00bc0b9f11402e04f8b70e62d80004d7760ac3782d,
0x1008028f90b100c03cf991b0644a00814c1042340c837048020f883824e30c010391f002cc60110307d0a682d0001a48db17028500718102980b0da8380ca0d4168ac2360c80b0031f20541e81a17a010051f2162018079f329a0e4000694529282380b06805010800444020ef820042001188070043e0620f2258040a602c0700e42c1b505a2b4220521241f4600200100fc1180704c5200280b0527681714d0000a8108f22583001000807e0840814c0580e02c1b505a2b4290921b801c009ea01a87c6c98b096520010391f00d85611b06408822011030030fa0050160a4ed02e29a0001511a04c004f515b2b28490f82609c0c40b9f10960011106f0160300582a3e80001506b05c13c0b9f109a280002223801bc130521882b4010391f005822004014018079f31241f4600200100fc118070027a80681b43e1400f01d0127c82594829a000150040d2088000282f601c868a62180016d02008629c0d0d704e0007ba474920102381604c07c151f415c244fa80807e08c0380005446c3580b2680582980041c01c5313d3501f47b1480000a0100070162008202b1642f82501c0d60ec029da05c0880681709e0a4f8a1f29a0840002a04a83c118300cc1bcfa8511ea7dc290f7290018228133e6534118002361ac7820f44c0ec0814c0580e4ab05836a0ec168004989412920f1e0924d10301e46c40814c1661083f82d30a00c7c81515009c010391f00c0000f04989412920f4926887b03b0063e40a983224514000f04989407b04906000c7c81515a310290f7290444a10660de7d45583602211cfa14d0040e47c0c600046c358f041e898d18231ba0ac090093e404c071f30000948d8690443741588406a010051f210a1080300f3e60087c036158458009ea01a87cc584b022060a68102980b01c0390b06d42200509a0a46c9da054030fa02d0000a81291a0423d86e053290014ed0502360c8310013d40350f94d,
0x4b9002002028000002360c80000040c0085f8020420016980108600c008000080005a0000100011400220e0080500040400c84807014001020013c801804804000e7800000050014008030003500507b0140017a80609401c000d300a0700380019e00c34806042001670020063e40a80b004014000f401422805021000b400387a00e000788050660140400044a0182f8060003cc01041004020002270143b405004000bc40388f0140100039b00a4f802804000bcc0305500a0100039d0040081c8f800e000240043d20100300008e01cd9007010001d38040e40281c809010084000d10025740202b002000d10080000a08384c1da0e83483311e1c8050090382282085500a0081c8f80da350178082ba010158010420007b80b324030070004a40186d00601c001250090f80240700048e0283080b01c001248050c0014070004880202ca1f01c000e28010027a80200d010028258002380386c02f00a0008c80d062014001150147c0a400a000c78060463e60280031501606cf900a000c4c048173e20280031000a014ed00901c0003700a054018fa0000d60246c80600045c0400c0080018b00618a090041f100a330109da01c0008d8040000a06902514a3a80585d1162142100601e7cc2486a1080d40200a0043e01b0ac22c0440c00c3e8040a602c0700e42c1b5090004f500d03687ca682003c074049f20960b4108000d2038018f902a29c690ca3540bc1e01a0080281f02700c03c010f811a2080b038072000140a51d407c0a05d11604c071f30921a8090093e40840c837048020f894d0001a48d8200586d40814c0fe0e4168031f2598b296402a0ac0019e1aa6880b0433583b81e92627e2a0018f902a0b0da8bd]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_4 : ¬ FormulaSat F_4 :=
  checkW2_sound F_4 c_K_4 11 c_Sw_4 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_4_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨4, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel
theorem f_1_eq : (fun x : Fin 5 → Bool => f_0 (insertBit ⟨1, by omega⟩ true x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 3 f_3 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_3 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_3
theorem lower_4 : ∀ t : ℕ, HasCircuitSize 3 f_4 t → 5 ≤ t :=
  LinkN.size_of_unsat2 3 4 f_4 (List.range (2 ^ 3)) (fun _ h => List.mem_range.1 h) unsat_4
theorem lower_2 : ∀ t : ℕ, HasCircuitSize 4 f_2 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_2 ⟨0, by omega⟩
    ⟨(fun k : Fin 3 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (1 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [f_3_eq]; intro t ht; have := lower_3 t ht; omega)
    (by rw [f_4_eq]; intro t ht; have := lower_4 t ht; omega)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨4, by omega⟩ true
    ⟨(fun k : Fin 4 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (2 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 9 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨1, by omega⟩ true
    ⟨(fun k : Fin 5 => (4 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (2 : ℕ).testBit k.val), by decide⟩
    8 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_126407__k9.Helpers

theorem PEqualNP.Outside.V_meta_126407__k9 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1537201849647512816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1537201849647512816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_126407__k9.Helpers.upperHalf, PEqualNP.Outside.V_meta_126407__k9.Helpers.lower_0⟩
