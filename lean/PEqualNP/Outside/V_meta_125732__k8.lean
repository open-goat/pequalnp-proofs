import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_125732__k8.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 6 → Bool) : Bool := (12603900528786276352 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 5 → Bool) : Bool := (4280876800 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 4 → Bool) : Bool := (63216 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 3 → Bool) : Bool := (96 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [6, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [9, 12]⟩], 13⟩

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

theorem upperHalf : HasCircuitSize 6 f_0 8 :=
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
0x16cc006c935001b16c0c52901300000001af6b9ad0000000000000000000000000380000000000000000006b1340000000000001ab000001e5aa0000000000001a9000070c44228d33000a26a08c0008b019a712000001a600132001a5029a428400001a368931000082806700000685a0310c30000000000000000000000000000df00000000000000067c00001056799d00000000000019c0009f66d9a6640000198001970002c104404c03f1e05f001040f9962280000103000c2224004bc001dc0000037198c14b8de6559400000000000000000000001930019200000644000019063d8e0018d00000000003758c000000000000102404764012d0018b1d52c62989000dc300ff62187618882fcbe1d12b0000000000000000012a00000614000018460c00000000000000182605800017f5f97d001294a17c0017b5e979001785dd7600000000000000000000000005d4000000000000000005d07349cfe498bd00000000525ccfd06800278db3683d000470009d089722f00017800000fc4945d270fb5c43000000000000000000000000000000000000000d900000000003e8000000021cbb4900000000000f900000170ba2e4f85c02f11836001233dc51219225bcf6000f55b89b2156d26884000d80003c3d08314099000d72605b090652e0b700000000000000000000000000016c00000484000000000000480000011f000005ad6a000d64791d5a56859c5a13c9700166594b62084e0000059081164452d4b43543508c2b00000000000000000000000002cc0000000001634709600000000b23cc720016246d6100095190d4000b134c71000943c8f1000000000000000000d20000046960000d13c0703bc150645801409034100080104418,
0x1000000015b0000000000000000000082c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c000000000000000000000000000000000000d0000000000000000001190015a00000000001bc00565181360a0000013209820cf2000081caf5615745c00818008160400000002038080e458000000000000000000507f806007fdfe7f5fc7edfa55800001f97e1f77d9f5001f4000000000000000001152b9557cdf215c4b0a8293395454c007c5f00000000000000cd450ee3b47e3b15244d5154000000000014f7bdee7b5ec3314e3ad4d2b54c1b94b7ac93080567a9e93a84a7a1e779800001e5791e378800001e10a01f1f4003a43b06c0309c0000012781df778000000000000001dd0000000000771db000000000076800001d9761d70000000000001d600000001d57500074c00749d100000001d000112000000d0e8154000003a000001f0000000003004058000014a000000000b05c0015000000260cc44000000000073c0000000000000000000000000e72b1ce000000004900000444ab734000000003c00000cb249cc000001b4e672d4918c1e0b9105206c51c005190f3940007453071ca0010e390917242d10d450e4002a86b2a49051062000000000000000000000000000000001437214200000001c7001c6001c57100000000434000000070c00430ca7090b0c80038c610950a000a870541701bf29dbe23c6a424c96f5404fc7b320e2298604f93d421074f13b2388d000000000000000000000000000000001bc4193a00000000006edba000c76e40000000294006e000000000007a318006dc006d8210e000000694e5b5001384dc006d1361a0e1,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008315f578000000000000000000000000000000000000000000000000015d570000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 10 c_Kw_3

def c_Sw_3 : List Nat := [
0x13a2010e704b40e1fc0011c380710de1180de6c00986e4186b80004d23a3b8771cf0fc800ff9fe3fa831009a1000718d701804e44c768ec22a0008c4ca3843d8d04a82fc5800c1010ea3fc9600030083dc211a01e468b00001642c15c17e02852c8a0ad3420207512105a1d8161020380007486200093d28a5274e678780f21ec130bc814296450569a10103a8be82d0c813c210830a46e83b02c204070000381d21880024c49e945293a75ec5dc078932340dc6993502e28cbc8022ee15cbd8f32f82102d02636a69c0d01f0a00017b2f95f6bf07b97d0ce2c0078f11e005c091ae000821058b2008d75599791e228c078023dc8080b8263605e4002084172a0021562b25ec518f001e008f69eb02e098d997b00082106ca800855cbe0572fc5f4be0002b8d88d38081d4190278421061480003834e550251a11ba3a40024c49e9442419f37406c410081d42dc5b0001d223c0024c49e3e07b048742bdcd38081d454cd08b7070458000e90581d80024c49e3e07b048334674cf0142965284904907c1dc2f000996e98cd8013942ac7c9d202c174ea0000dc454a68013942a87c1d00060f0ea8000dc44ca61e3342000d294b3c4684000fb1d4784d08000963a4021ce1d42b0369f64183b8e794d29852c248e933669c2e8163a80f0019d5002038cf1d13940ccdd1d60013b4d080439c3a85606d0923a41704506a00276b1133c114071d1008738751f93f07d50607f34e004e50e633c748051a13a8002769bf3360381a80439c3a8aa9f73e87cd061d10027288819b3a002c989d50013b4de9a71dc73ca694c296124748a134e22c004ed7906e8ef1ba0009d4eb1dc374001391d53b46e8002703a8764dd0004de74cea9ba0009ace91d3374001349d03a06e8002673a279d0600039273cf320c00047ce71e5418000369ca3be8300040a3747600901109273ced9d639c790ee9ca3c0748dd03a1d27a0eb9d43a200287a0c,
0x101e478248de1cc0008809e1942e47486a18028cc580704a2e8021ce026038489d14186b8b089205e0c8e98f91567487c0aa3a0000590b00126843594900a070448680c60007486a00e094e987b032640c69332324404f0ca172244e89d535c00265009342e843591b15e478d484c21800004a44444134880101481c4630950183c43e0b91227446c0ab3a42e8550f003c570af17e0425240484209e0207506411e01c129d323c70c821103a0000749542d4158d09ae3a8002651a17421ac8db9b45e130c80101483c8828b20000a1112260483447880c0b029426869000359178d21a88b4128f001e3c4780001642c15998b01e3407786f0f062c6e0b902e0981003734e068b000207e100390e73ac010e701301c244e8a0c35c5844902f06474c7c8ab3a43e0551d0000684359a32fc03c680ef0de1e07b8913a205c1302006e69c0d1600043f4739d60012a0359192c25f8b0800164ae0b00081d41905400704a74c901c71bc398e911e388410881d035c0007c0f60d6124aa0081d41905400704a74c2790d1ea074030333ac0007482c110050a59902a85a88a009292084708bf2c02b0fda0c0226c8ea1ae0001307b1184141ac8d8253406f8040ea2d4334d084f0843d41683e00c0cceb0001d21a86e80704a74cd70000983d835a4f33e640cf00704a74ca11901bc398e91ae0003e07b19a0d693cce9540103a8b51523e07bcd08000983d8cd91402852c8a0ad2a87c8f89a10001307c96a0103a8b50d523a470000f6444bbcd480439c2e01704506a00111118238c44c08012b0728488f73a20585d9d400080404a0a232600658780de15c0d1182b203c010af19e044d48002fc5ec6a0cf04a800a780c03c3b0a895029e0026502a2f25fc0c1813005fc001802fcddcc480c03c3b05a88114c53c0c027256624df0009940a91717e04e6d4021ce0b80bc191d3002728a694c3600008e22b380710de0682306cc2280e,
0x136604cfd1552e620c290072ea7f1061ae07c1dc2f000456e987b0f809011d2891b0dc5ec3208f06c034cd86600e10c040ea1061480280b3aa004e503205e010e70134185cc1697829a530ae1d335c0007b0f81e466929047456468bd00f16018c340700ce2ec0b01704c0801b9a70345800114e13a00c160090147500e005016754009ca2c21b4d700033411dd322b0dc464b98590480402f87c0180781102a26a2207111a04e0ac9019b07a050a583f07c1d80019a74c8ad06ba374a83ca700c03c0d0408a70884200807c1180026522b45a8bc130d45a84d40780229c15c0d17b2f8348d78d326a05c0900095082d06808410010b713224a0c0d7208008738b99113ac0b82283501c744002522341bcae15c2dc0007b0f85f85e0021ce026830d70bb02c75017843002728129d329a5300020a7864683717600212ce5025086170e9800456f0ce211b2ea7b02b81a2f45e0d880f0042c0381340012a00420a00a484a70570345d8ba9ad316008d6000950021048031de03c680ef0de6a0000b2412804018f50103a8908f50003d87c0f25f8570278420003a43103e0103a86695c094685051530744f00a14b0ca4b4ca1930005fc67a0845493d293a12ca2080d8081d45580024f3383e07b0f009a5700a14b0520a0d09522c8374a983600132869a2b340e80ada062d4000d10f92a60207515c2b6002650d33443d07b0f82a4050a59532a4684001a033c6887a9641281a0c58a3000834592080123b0660a72ca060139131da3b0004ca45e8346a920020290388c612a000142224480906791e0202905893b0680001422a444090698f90fa4200c0270e861c7098811c0300f1640b02942686900132917a2d4180947c00f004248318681120700280b3aa1c03392e058024051d435c000d08690122c0238e60d21340c87b00a148419d50202903887c18c2540601e2ba56cad17e0103a856856342190479202826446f8d1,
0x15a80ac3497126a0840b019006034510062f2024051d400a02cea8cd3425c0d720b0740c4040ea2a6100279710008ad183a71ec0996a0691e05789a82102c064019d501a2880301d2f0000b80e9084024051d435c5781d0310103a8a98401042600022b460e9c7b0265a81a57c1710103a8410990d6014059d513006c0480a3a86b8000f81ec1a4269700140240d83b35c7509306c0a01580a14b0940a4141a10008ad1820f4166887b96f01881039a032540006b0d2056351bf96703009c5f0751c41cc83810118560bf83a0620010422b4600a8b188d17c0601387d1d65fc740100be0c4300590182d06a0220540010422b460b54ac00c03c59c2c82402017c188220543d4608e3206438068a20763888d027336214a40081d45a8410991c81441c9d5130240230153a80003700439c5e88882e08a0d4071d10027281980635c7587490f24c00115ba64601a0ab00c03c58c1a058190134e00102802300022b9948b11720a04cb507a81704c484ac17102a7507a8020da5c0299d32de038e88000de464889610da004ae17a3944440022b4601a1291262e6570bd111056050a583f07c1dc2f12610a000ab0e903a00115ba64a43dd7e94e29c17842052058024051d4038014059d535c00115ba61ee83c2386924c198129d3002728d98132b85e9060a11160c0d7000456949181180d04440091124c758e50320b874c0022b4601a08d97a10a0fc570e5000e99290f709a558158f61ca54c040ea2ae0f8ab07722c178bd000456e988c2521ec4b89304106012c889d60027281905c3a602c0292e0003a40e9782d46b8ea95522800115ba62309487b04c2f40242104f2f40007481d2f05a8051d40027281902f00873809a0c29a530ae1d335c0011599a2309487b04c2345547e0471146b8258393aa5ec0022b74c3d87c04808e9448d92e0405801f96e25c0b076089038008490c002852c1b08f0c80207504f084024051d4,
0x120e4d45602102c7500c8033aa5e8af0004568c08d8d41fa03c580630d0274019d50e019c5d8163a805c1302006e69c0d1600041b47e8000d2c788c9082e6178ab01502c498ea12e2ba5780022b4603d9290fb2ac5cc2f12f00c1507e8202c05b8bb0531d8274010110243a0021ce1f627c2e02f08674c2e8163a80f0019d53ac3e8d71080008ad183c32a45a8729782a400034a524601187b1562e03d8000e903a001180694a41187b2fd2a45382800045683d293a61ee4bcb792f02852c25029050684bb05c0a610c7d1d3080574af0004568c1e1ba7210100ab1080008ad180681f4010e70fb13e6b82e0fa05e10ce985d02c7501e0033aa00115bc34121a47400439c3ec2e0fa05e10c039480b4560ad9ae3a61740b1d407800cea956080050a585609805c1302006e69c0d16000407c8d027048164060e21d02d03988d0200c4ad02a04417c25029050684a90004568c16a95e0003a43508f000bdc263a1498520021ce1f40bc002092284488e11a6304b0000e929043c002fc098e99299131781500312e3ac010e701302a830d70211c22fcc00780de19c3800f12818c3412c02e0981003734e068b00020aa0603e97f23409c12059018388740b40e6234080312b40a81105f0ba058ea03c006754ab1130008ad182d51ec5482a00625c2f0021ce026055061ae0322383a09d0ba058ea03c006754eb000456094bf8f674c1a50612c25e468138240b259066970210684a900c1c43a05a07311a0401895a0be0881515308000115a305aa3d9d391303009c661132fe0026502a2f4354710cc03009c3a8ff2583880601e0740c42c8600008c0670d005409cad0b32c64280601e0740c41a04e12c180ad0004568c1d38f65a8574b8810062230840400008ad183a71ecb501315a144018931ae01a0e81897a2a600115a303441a08400d14002810908088030b410a2ba0d0ad03a0625780b1d42a61000022b460e9c7b026,
0x1060474d70d604600115a081ee28cd98f50c208c508411160c0058050a4210761ae3aa6003c0d00ce2c0c58a302e0481003734e068b000203e140168001d21881590a02852c2b04a0520a0d091d0008ad040f70983e8299243a604d061ae0009308e8f502852c7a85621e08c250290506847d09f0cc668cc8b801c744ce99c246120e81a41402700a9d411411c7e0393aa12c009ca0661503910a1fa018eb1ae0008ad0425323a5f4e49460d800129a4e4a03dd7b04d21e488bc06c20e00118a5349a91523a4e4a03d87d0081d4354648b60c2000748901f65a87d00049a91523a4e4a03d8261070103a86a8c916c184000e91203ec7a9240a674c068490220483f20c2d43e82886e0b61180a9d4008738888da1b20d4071d1002728199d60060c4ea800456821e491a1fa020750821300007c0f61e4be07d8001d23904c8c923a0012804c48a3cc7d08d17c0601387d1d65fc0805f0f81e84000c03c5286a0220543e81d890206438608e30003a4308230008ad0424d49c940261a31ee3d4da8c80f42f8838f50745000022b4108291622e5a83e8701342420025420a00a2f0021ce026830d7108178150009ca066758a68393aa0f0003c9234c741880439c04c0aa0c1f64205e05400c3f4189ae3ac1740b1d407800cea8fa0008ad1810a02e0989083b036024051d41f46b87781f0984282d12f0008ad182090620d8a400735c0341d0310cc5487d96a0008ad182f7098428be8420a40001c0e90d40d80683a0621987d8d629c5dc03952012028ea005016754931ae0464bc0022b460949040fd0d40d80a14b0ac128148283420001c023166578039521d214842120158064018fd25e014059d52f46b80022b46046c7d8d704206c0480a2e00007486a06c050a583f2cc428b18b31fa010e701302a830840bc0a8018eb05d02c7501e0033aa3e81f0770bc01ca91ae21e574af0fb0008ad180f625e5684b04e0c059c0f034,
0x12147580084b01a1984f9ae06c1a8e50004573287c0490d4f252608f0e44282a00603a5e0eb00d0cc0d8350fa012028ea005016754038e8168340828b235c5a8580a61023f02a8bf27e160778004573281397f1a21900a14b06c3005a08f0c80207504f08420c290001d26e8cf16a228001158f609893d28a4c0903e8d98ee34468c980a30140240d8fa0766b8ea0004572a116a0b1ee3f0000e9120720608460087384e0153a828c1700e3a23386187f184004e50253a63a0039480b40d80a14b0ac128148283426b85a0004572a1168f75f21307d0001d2714c711f10c010e71800f01bc1700e3a23386187f18451c428c52c0570919b93046acaf80f00424c620d21c046c241d017c3a0039480b40d80a14b0ac1305d8bc0940a4141a11f4154828b214c2046d93e35c2d00022b04e5fc68a2c1de05c130ef000826540040102ec031552282ec58031042058ea0033aa340d70004572a113a2f4588287b0fa20e3d42d886090740230153a8144021ce1f80e4ea8a305c1141a80e3a22f85a0b00008ae5422745e3d8340d0258534a60134186b86c0ab3a40c8e980139400104a270d01b85f001222728b08009501a08c8a3002444e51613663b85084125e22c1806c2f06b8b80a30008ae5422f1ec13458001222728b09b31dc694d308b0601b09110a016014358f435c7540022b9508bc268f91460300f0cc36a200408a61e81ac0280b3aa1103d0d7036024051d435c0408b9701463e85807c092044090d00008ad040b40fa17c24811024060c28be0e64a84680c1683501102a11800115a0804a34000911394584088123663d4680a10824284583023a6b80022b4101a07d1732284449702d0003a40e9782d447451800456820260b005a0ac06849022048000e903a5e0b50b0146004ae175082428181ca04a01cd71d323a00115a0849a3406b1442e0001158f649a1a4268b001a1240f83625a2b8ba8070703e82090a,
0x10622b0019d5142170de03a0da22c2485f35c001158361b62f05d8b418a58001055200424850c71000300f0cc0440a84609c0200d83e0660c800115cca0be59c0f03416617c438b40c800115cca0560d80601e40a0d02f8581902704b1c12140d80022b9945f83200c03c3883e81804e1cc4697f0440a8460100f81980022b9945f8150360c80d84e0004573281386611e27c0f8a10b81b4458660008ae6522d138010e709c02a7501704506a038e880045a4608e06f0b8170960b429a530191d30027280022b2381a0370a103635cb8009014750d700045a3d82686911e23caa00603a5e0b50fa012028ea005016754038e81686b80022b9943d83484c13e1a8851552281b40f8ee0961f87a80e3a2120e80153a80e4ea8134186b80022b9524744580c03c3b440112190060138fe30c4f82207a0013281397e4581900601e1c432039887168200320440f41982a8004573281397f06c000748e3182118021ce3001e03780f126310690e005c038e88ce1861fc6114710a314b00022b82700a9d4002728129d31d001ca405a06c050a58560982ec5e0fc0940a4141a11166b85a00045732a5422d0cc6cc7719f0cc27ca20d626028c0500903635c580ef35c7500022b9952a1168f61166cc770a10824bc458300d85e0d70a32e000115ca81ec1347c0b01f4024051d400a02cea8010967281905c1aa4bcbc0f50cc27ce99ae1a0000748b02d400115cca9508b47b04c1de0d4071d1002728199d6008738518033aa3686c83100c0b41580d35c00118cca9503e17e8472387108d0d50087382d8c91aa020750b716c1844e0153a828c1700e3a23386187f184004e50253a63a0039ae16800115ca845a3d87c04749a340021ce0d44bc241d00727544e0153a828c1700e3a23386187f184004e50e800e23caa00603a5e0d70b40008ae654a845a3d87c04916041c2d88608c144770004623d929a4d622c4d8d31c23a1a82a072,
0x10d41a02501803c1d47f824020124300960945fc2f80005435067a092fc13c5d8bc03e0ec0d8090147502608f09e0182a0723ac378e68d83766100c0bd20c0d84694c29a04d061d20cc1b4db98903c1c43d0440201244617f0be6b80002a1a833d0497e4621284e0770bc188bc16a03a0007484a0f80006a0cf4125f91886944e9492404c09e2ec101600040fc169781cc2bc4916419a684040ea2a62703b02c20407027842012028ea0830a4014059d535c0006a0cf4125f834a520986882384a02852c2b04a342000261a23386687b89c1be344078af19e5aca08bb0405800101f0a05e0b502d056000749423240006a0cf4125f918a274a4920261a30f819c3800f15e33c79842176080b000203e140168001d2188bc98c31e3184a810092230bf93d0540d85b0b72ee0181580d0be5a83e00901475020831006014059d500e10c961d335c0006a0cf4125f9189122284703491a11a4e06989a1c8144000e92163700685f0fc830b506e0b632c2b81a2305640c01e1fc31c2200f0042bc6781f0d45705c0f50907400a9d4072754c091101c744458730f21c43484d0005e06a0cf4125f91882511800074862056018188030582200685f2d41f05000501675403843258534a60134180840b1d3012028ea06635c00104a314581b8458c00ca0342f8ae1f625c1b0b707006c0020923493ce22514981343e00015c300328e915001c2192c29a53009a0c3a60701e80d0be11c0c80312e0d82d02700a02cea8660da6b8002094628891722d0e6000748e31821180a9d42163700685f0fc8305c00e3a25a83705c0c84440022245a1bc368721ce7589614d29804d061ae06474c009ca000825188680dc1982d80e3a21700022d230910378640003a40e97800c0c40e03d01a17c238190065a847805016754d70004628b9168f60d209c1385f0006040f01e0be0006b83a074124004cb0be4f01b000052124031552285c0f501f,
0x135c000150d419e8b918a220e653c0c01e1fc31c2208f1ee72c4f10c3527448a93215a684b80730f006c0480a3a81bc0280b03200cea8560220483684106013cd70002f035067a0845c8c51120f04a20c038380465d81d9ae0008203711a09abe07b8780103a84b82307001cbb1571ba5941b0990d62600d8090141bc0280b3aa084708bf0ba1100b1d40ac1543684106013cd700019e8211723144483c1297f0e6000748620560701e80d0be11c451ae2d4001172314a49448d04c0de570258004a47103786d0003a45486506c0342f87e4182e0b506e0c208c350483a0054ea0f530228c0881201c744009ca0667580184a00c6b8ea8004108b918a224a613c2500609e04d061ae0067542b06d18e36c002d79508b918a2241e094bfa0b0ba010e70134186b8390e73ac28c178323a6004e514d298002542310dc1a02b0d50be5a80001b076024051d435c3a40e85004e11c05819006754004a845c8c507a0b45a4712906909e2f06d8c70881cc3c8710d21345d8c52c00082a9002121bc0804920c21c1b04f0000a86a0cf4121482d0a800e10c9605d07804c0a8163a8830e98001d25580e03d01a17c238190065a80280b3aa20c4a8560d2134290790e205c1302006e69c0d1600041548d01e048258d700019e824bf8254601bc0e03d1380a4141a100a1ec0c86909a0301d0b327421cb111b3aa000749c22d21e0379be14619c3800f2324ccc19b81742a8e8149004154498c413c328e88010a626c1b07c3a6728d700059e824bf825012131290681064b0a694c026830d70323a6004ae1ca000825290682341f0429130800342f84b1445a8838f50b6218241d008c054ea05130228c071d1002728199d6006128031ae3aa0025422245c8c10704c4a61580c8310008b9e4b1d0940c4031561926a41088f098058ea0033aa1287719632e6606509e2206b8e88009508891800909a148d80a3002728004a82386f0e01c4,
0x10008b826209638174000e9150168038253a60701e89c0520a0d08050f60041384139400cea9ae0008b8262096383dc180bc0762405d823152000749430ca314b000203e2148984001a17c3f20c2d4570838f50b6218241d008c054ea051072754021ce1360d8299d32220b82283501c744002300981bc1380f00424c620d21c034c9c09a1c81441c9d51762f01d89008c054ea0001d250c3289c04e0a4141a11ea010e709b06c14ce98a303e0b82283501c7443306a06013c0022e46210437806094014059ae03200cea8270d413c0022e4621a41806d0820c036050040580010660140240d83b1782ec0f84c35c750002314123dc2682704e22c3306a0b8001172311ec13c2e88024a4207c8490300783e8eb0180e82209d00873809a0c05e10ce994d2981cc320712fe17c8b97600e0e04b8362e01bc0304a006014059d535c084468163a8158088120b813c0022e4628203501803c628959bd020124530812245fc2f80045c0a9068d1088040248a61021e47900c074190400440d40011722c05482d118710180e8320b10b01c43c8100921e80022c05482d11ad70d41a8ae0f50907400a9d4072754021ce1360d8299d32220b82283501c744002311ec1bc2e0a90ca27014828342000370e90c208c7a80439c26c1b0533a628c0f8da1b20d4071d1002728199d60061280308335c7540022e4628207b84f0b828c46023002728199d60061280308309e044091ae3aa001172314108b4468a90ca0d84e029050684000ee1d21847a80045a3dd7b06f23a2303c01b012028ea06f00a02c0c8033aa1580f86d0820c0d700045c8c5040f74a420c710ed0be000150d50c841c7a86410c120e804602a750288393aa1b82e0a30ac09c0022e4632a07b22d09e274760170400dcd381a2c00088a9a000e0e04b83615a684b81001065fc2f9090201243d04411e1e00d80901475037805016064019d50ac0440906d0820c027852,
0x10d6c64328ab3a400035b15090120e80006241bc2f0aa3a000035b130ba730e80000d2c4dde80e01c744003100de168489d10001ad8885027a0d80002b5a813c8303600009dbf84b2760d8000275aa1289d0360000956ab7f00c018d70004a6f202388a35c00128bc600a014d70004a0f1c0480935c001273c5080410d700048eef01b86506c000d1ba104a26c1b000236c640a014296000ce19a344678d00180300780017a2f05f8be0040087380011c22c4488a11a230020040ea0003d0790f81ec3c00600c0740006a0d219c34000801394000350680dc000000e9000130230480200402480004c0a8120070060640685f0801041f8ae3aa0043686c0a00c026047394094038380460f01988a022048219ae3a6001172514100800b82006e69c0d160004044000060108381805e08013c180471146b88b0081d45b04c86b086001172511f03d81e00439c3b8258471463686c87f262004e502500e0e04b8363a600c250061ca3d82096a35c7540022e78f2a07c8331942788611c0103a8d71d100212c0685f3945c0a980009a710790f41ec688180171d82241003734e068b00020220481803f02852c1e81c00a1ec1f07705a5e0030333ac6b8000e92a85a8008270827280185a3aa4501e00045c130218171d8210a283004c0801b9a70345800101f0a0074030333ac0007481c07a270148283420143d80104e104e50030b4754d700045c1307b83c05e0c8e9801394010e717203228c0881206002c0284335c5341c9d50780011704c63a1680b8ec1085141003734e068b0002022048180502f00740304a0003a40e03d01a17c2388a35c064b500045c1318ea51086168540070864b0a683c02609d061d30003a4ab0410380f40685f08e5a80280b3aa1f00304a032174d700045c131048301281a044949176080b00021240fc0a14b07a0700287b07c1dc1697800c0cceb1ae0003a4aa16a2280c000827082728019d5,
0x10b0058190004103441280c0182084c8f40321ac048030f00281085313006c200160640010422c09a02009953000468e21a200a5dc2001601200c1902b1380e014073046001042524629307b80001a0c0760200280081204e0ac0e86c04800202c170291721405d05d0101dc17865000530a6805146044090004101a0191010603b00f079162008120590ac0145181102401c250340081bc3687114e2d40c8004101a06982e0d21340c836000889120cf052010350540e82380c8750481381d0004608891302a4183441007411c0643f0040de1b4388004440a9060d303c004588a4054088278001a88881581409e1906a000410354058100c22a4128132d40a4119070b62182f0460141443306e1ea0201703508a1680a0320008208c06f00a6544203d0262882084700a2b8bc16d28c2003600b086001170190103b82182f0ca530a69610220483e0000060244015c00a00117252016000058091000540c8320280011711b00a1641200d36c1040381e0aa0042906408845cda0110660141e05f0d610c1000045c944400cb0ae0689412726e03c010940c64d84d0bb03e1300004d5f48247b85f1aa17c002311f0468e24a8238bf42387f24017c0022f41a3542491e0920011122419e0901b0f90920d80022204834c3f0f80be0011682545e8303e8f1092001112261a20901d0f0074000128d41a48bd1687b2fe17c0002a2f21e8da85f0008b81517e04e0788d01e00083dc200d01a17c000f8388468d1013026830d70000dc4743b87e418000e291d0520a4d080033a3dc14028342000cd8f70e61f42f80005434cbe8711d617c0017b1a61bca885f0005e46986d22417c0002a1a25ec351500be000bc8d10a8150eb0007921a58f8390727540031d0de1983d9d5000c7035bc601602cea80078c1a4018033aa0018e06902a054ea0006361bc0500a3a8001e206902c058ea0006341a4298533a60018c06f0640c8e9800,
0x10060d0018001a60303d0000005e4048090140016a8030060280002b0000000500019e02c658570344a09393701e0084a06326c1240c8bb0107a5048640003540508b0100903a84e14a1600384b17a010350010680240007a01400c000f60dc3500300f004250318680e8238688df2524e4590be00c0c01305501a0902700100022c3d8340120640384b10e020018001ec1b86a17f01409c2e0000983d837805058220028a0080058ab0470620840a88b010028298001ec8b03480610e020030070940103787a0e200c0082a0440006a2d50120045a8a70320001104f0003501580309e1480402a000350678000603b04481c01200c010110240fc0c0760581000b1140560f81681003a5e00a16a01811c000320c02580384f0541a42680101604c100190008200417435447ce303701c2e8630950f0028298171780ec0d84002c15c0d1180081e85e84b1961300780215e33c3a09a0d60240188f0646fc2680709e0a83d8190100440900101604c100004101340609a0fa01c2503414e2d40c86b01200c478080180c8002081a604c0c0760581000b1140560f81f82d020074bc0142d411c00032048404180ec03c1e4588020220480206f0da1c42c8070940d0538b5032001040d30980300807f0c01380384f044030500160220483b80a03a5e00996a01011c1882104614c0a832000820688200603b04481c01200c010110240fc0c0760581000b1140560f81681003a5e0b508f0402fc9f8580081a82a0bd09611c000320c01380384f044030002081a28b41181b0761000b01408e000190004108c5058f70401c81c83102a00034a31792000548251380a0398100c208c000004108c47b84c4a40503102b0c01380384f0440302383104214c0a8100582204e0080501cc20016064001040d11ee8b0098741345f41190d2f05a80e88e0320103504f0441503a82409c0ac31047062054080080582202000504214c500a5,
0x101a000008000000c001005000838000260000000380204803802002000e140084c0060040000900a07c0180095200045808000014002310080180280a0003d8019810084440185a0001bc028ee0020008e80300a1cc14003000130008102163702d90e2060644e0510cc604021110b4004000f7334130ce00511602002800000130370010f2004010004460105280c0040011680000e010000000480082580200009c020040220244380817a001bf0020201088688814a0304e0280e63cc338700800585f13925237c6880f00424c620080c61a03a08e0320c01301f006034020110121d41200b00e180070000001303723000a0180280a0001307b0030d4000018002f604427003000b68070580060016b80c16400c002d00163c80180059a0040080a01802c000d0]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW2_sound F_3 c_K_3 11 c_Sw_3 (by decide +kernel)

theorem f_3_eq : (fun x : Fin 3 → Bool => f_2 (insertBit ⟨2, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel
theorem f_2_eq : (fun x : Fin 4 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_2 := by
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
  exact size_ge_add_one_of_restrict f_2 ⟨2, by omega⟩ false
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 3 => (0 : ℕ).testBit k.val), (fun k : Fin 3 => (5 : ℕ).testBit k.val), by decide⟩
    5 (by rw [f_3_eq]; exact lower_3)
theorem lower_1 : ∀ t : ℕ, HasCircuitSize 5 f_1 t → 7 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 4 => (9 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (0 : ℕ).testBit k.val), (fun k : Fin 4 => (4 : ℕ).testBit k.val), by decide⟩
    6 (by rw [f_2_eq]; exact lower_2)
theorem lower_0 : ∀ t : ℕ, HasCircuitSize 6 f_0 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_0 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (8 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (0 : ℕ).testBit k.val), (fun k : Fin 5 => (8 : ℕ).testBit k.val), by decide⟩
    7 (by rw [f_1_eq]; exact lower_1)

end PEqualNP.Outside.V_meta_125732__k8.Helpers

theorem PEqualNP.Outside.V_meta_125732__k8 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12603900528786276352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12603900528786276352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_125732__k8.Helpers.upperHalf, PEqualNP.Outside.V_meta_125732__k8.Helpers.lower_0⟩
