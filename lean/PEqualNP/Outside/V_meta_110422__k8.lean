import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_110422__k8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def tableNat : ℕ :=
  (((((0xFFFFFFFFFFFFFFFE : ℕ) <<< 64) + 0xFFFFFFFFFFFFFAFA) <<< 64) + 0xFFFFFFFEFFFFFFFE) <<< 64 + 0xFFFFFEFEFFFFFAFA

def tableF (x : Fin 8 → Bool) : Bool :=
  tableNat.testBit (tableIndex x)

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 7]⟩, ⟨GateOp.and, [5, 8]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [6, 10]⟩,
    ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [2, 13]⟩, ⟨GateOp.or, [0, 14]⟩], 15⟩

theorem witness_fanInTwo : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem upper : HasCircuitSize 8 tableF 8 :=
  ⟨witness, witness_fanInTwo, by decide, by decide +kernel⟩

def legalGate (g : Gate) : Prop :=
  (g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) ∧ g.inputs.length ≤ 2

def gateSupp (ss : List (Finset (Fin 8))) (g : Gate) : Finset (Fin 8) :=
  match g.op, g.inputs with
  | GateOp.and, [a, b] => ss.getD a ∅ ∪ ss.getD b ∅
  | GateOp.or, [a, b] => ss.getD a ∅ ∪ ss.getD b ∅
  | GateOp.and, [a] => ss.getD a ∅
  | GateOp.or, [a] => ss.getD a ∅
  | GateOp.not, a :: _ => ss.getD a ∅
  | _, _ => ∅

def initSupp : List (Finset (Fin 8)) :=
  List.ofFn (fun i : Fin 8 => ({i} : Finset (Fin 8)))

theorem initSupp_getD_lt (w : ℕ) (hw : w < 8) : initSupp.getD w ∅ = {⟨w, hw⟩} := by
  interval_cases w <;> rfl

theorem initSupp_getD_ge (w : ℕ) (hw : ¬ w < 8) : initSupp.getD w ∅ = ∅ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [initSupp]; omega)]
  rfl

theorem ofFn_getD_lt (x : Fin 8 → Bool) (w : ℕ) (hw : w < 8) :
    (List.ofFn x).getD w false = x ⟨w, hw⟩ := by
  interval_cases w <;> rfl

theorem ofFn_getD_ge (x : Fin 8 → Bool) (w : ℕ) (hw : ¬ w < 8) :
    (List.ofFn x).getD w false = false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
  rfl

def suppStep (ss : List (Finset (Fin 8))) (g : Gate) : List (Finset (Fin 8)) :=
  ss ++ [gateSupp ss g]

def wiresStep (ws : List Bool) (g : Gate) : List Bool :=
  ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]

def suppFold (ss : List (Finset (Fin 8))) (gs : List Gate) : List (Finset (Fin 8)) :=
  gs.foldl suppStep ss

def wiresFold (ws : List Bool) (gs : List Gate) : List Bool :=
  gs.foldl wiresStep ws

theorem getD_append_cases {α : Type*} (l : List α) (a d : α) (w : ℕ) :
    (l ++ [a]).getD w d = if w < l.length then l.getD w d else if w = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : w < l.length
  · simp [h1, List.getElem?_append_left h1]
  · by_cases h2 : w = l.length
    · subst h2
      simp [List.getElem?_append_right (Nat.le_refl _)]
    · have hgt : [a].length ≤ w - l.length := by simp; omega
      rw [List.getElem?_append_right (Nat.le_of_not_lt h1), List.getElem?_eq_none hgt]
      simp [h1, h2]

theorem gate_eval_agree (ss : List (Finset (Fin 8))) (ws1 ws2 : List Bool)
    (g : Gate) (hg : legalGate g) (x y : Fin 8 → Bool)
    (hInv : ∀ w, (∀ i ∈ ss.getD w ∅, x i = y i) → ws1.getD w false = ws2.getD w false)
    (hAgree : ∀ i ∈ gateSupp ss g, x i = y i) :
    g.op.eval (g.inputs.map fun i => ws1.getD i false) =
    g.op.eval (g.inputs.map fun i => ws2.getD i false) := by
  rcases g with ⟨op, ins⟩
  rcases hg with ⟨hop, hlen⟩
  dsimp only at hop hlen ⊢
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · rfl
    · have ha : ws1.getD a false = ws2.getD a false :=
        hInv a (fun i hi => hAgree i hi)
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, ha]
    · have ha : ws1.getD a false = ws2.getD a false :=
        hInv a (fun i hi => hAgree i (Finset.mem_union_left _ hi))
      have hb : ws1.getD b false = ws2.getD b false :=
        hInv b (fun i hi => hAgree i (Finset.mem_union_right _ hi))
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.all_cons, List.all_nil, id_eq, ha, hb]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · rfl
    · have ha : ws1.getD a false = ws2.getD a false :=
        hInv a (fun i hi => hAgree i hi)
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, ha]
    · have ha : ws1.getD a false = ws2.getD a false :=
        hInv a (fun i hi => hAgree i (Finset.mem_union_left _ hi))
      have hb : ws1.getD b false = ws2.getD b false :=
        hInv b (fun i hi => hAgree i (Finset.mem_union_right _ hi))
      simp only [GateOp.eval, List.map_cons, List.map_nil, List.any_cons, List.any_nil, id_eq, ha, hb]
    · simp at hlen
  · rcases ins with _ | ⟨a, _⟩
    · rfl
    · have ha : ws1.getD a false = ws2.getD a false :=
        hInv a (fun i hi => hAgree i hi)
      simp only [GateOp.eval, List.map_cons, List.headD_cons, ha]

theorem wiresFold_agree (gs : List Gate) (hLegal : ∀ g ∈ gs, legalGate g)
    (ss : List (Finset (Fin 8))) (ws1 ws2 : List Bool)
    (hLen1 : ws1.length = ss.length) (hLen2 : ws2.length = ss.length)
    (x y : Fin 8 → Bool)
    (hInv : ∀ w, (∀ i ∈ ss.getD w ∅, x i = y i) → ws1.getD w false = ws2.getD w false) :
    ∀ w, (∀ i ∈ (suppFold ss gs).getD w ∅, x i = y i) →
      (wiresFold ws1 gs).getD w false = (wiresFold ws2 gs).getD w false := by
  induction gs generalizing ss ws1 ws2 with
  | nil => exact hInv
  | cons g gs ih =>
    apply ih (fun k hk => hLegal k (List.mem_cons_of_mem g hk))
      (suppStep ss g) (wiresStep ws1 g) (wiresStep ws2 g)
      (by simp [suppStep, wiresStep, hLen1])
      (by simp [suppStep, wiresStep, hLen2])
    intro w hAgree
    rw [suppStep, getD_append_cases] at hAgree
    rw [wiresStep, wiresStep, getD_append_cases, getD_append_cases, hLen1, hLen2]
    by_cases h1 : w < ss.length
    · simp only [h1, ↓reduceIte] at hAgree ⊢
      exact hInv w hAgree
    · by_cases h2 : w = ss.length
      · simp only [h2, Nat.lt_irrefl, ↓reduceIte] at hAgree ⊢
        exact gate_eval_agree ss ws1 ws2 g (hLegal g List.mem_cons_self) x y hInv hAgree
      · simp only [h1, h2, ↓reduceIte]

theorem init_agree (x y : Fin 8 → Bool) :
    ∀ w, (∀ i ∈ initSupp.getD w ∅, x i = y i) →
      (List.ofFn x).getD w false = (List.ofFn y).getD w false := by
  intro w hAgree
  by_cases hw : w < 8
  · rw [ofFn_getD_lt x w hw, ofFn_getD_lt y w hw]
    exact hAgree ⟨w, hw⟩ (by rw [initSupp_getD_lt w hw]; exact Finset.mem_singleton_self _)
  · rw [ofFn_getD_ge x w hw, ofFn_getD_ge y w hw]

theorem eval_agree_on_supp (gs : List Gate) (o : ℕ) (hLegal : ∀ g ∈ gs, legalGate g)
    (x y : Fin 8 → Bool) (hAgree : ∀ i ∈ (suppFold initSupp gs).getD o ∅, x i = y i) :
    (Circuit.mk gs o).eval (List.ofFn x) = (Circuit.mk gs o).eval (List.ofFn y) := by
  exact wiresFold_agree gs hLegal initSupp (List.ofFn x) (List.ofFn y)
    (by simp [initSupp]) (by simp [initSupp]) x y (init_agree x y) o hAgree

def ValidComp (ss : List (Finset (Fin 8))) (comp : Fin 8 → Fin 8) : Prop :=
  ∀ w, ∀ u ∈ ss.getD w ∅, ∀ v ∈ ss.getD w ∅, comp u = comp v

def IsStrictTree : List (Finset (Fin 8)) → List Gate → Prop
  | _, [] => True
  | ss, g :: gs =>
    (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
    (∃ a b, g.inputs = [a, b] ∧ Disjoint (ss.getD a ∅) (ss.getD b ∅)) ∧
    IsStrictTree (suppStep ss g) gs

theorem image_merge_card (comp : Fin 8 → Fin 8) (u v : Fin 8) (hne : comp u ≠ comp v) :
    (Finset.univ.image (fun k => if comp k = comp v then comp u else comp k)).card + 1 =
    (Finset.univ.image comp).card := by
  have hImg : Finset.univ.image (fun k => if comp k = comp v then comp u else comp k) =
      (Finset.univ.image comp).erase (comp v) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk : comp k = comp v
      · simp only [hk, ↓reduceIte]
        exact ⟨hne, u, rfl⟩
      · simp only [hk, ↓reduceIte]
        exact ⟨hk, k, rfl⟩
    · rintro ⟨hcv, k, rfl⟩
      exact ⟨k, by simp [hcv]⟩
  rw [hImg]
  have hv : comp v ∈ Finset.univ.image comp := Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩
  have hpos : 0 < (Finset.univ.image comp).card := Finset.card_pos.mpr ⟨comp v, hv⟩
  rw [Finset.card_erase_of_mem hv]
  omega

theorem validComp_same (ss : List (Finset (Fin 8))) (comp : Fin 8 → Fin 8)
    (hV : ValidComp ss comp) (g : Gate)
    (hNew : ∀ u ∈ gateSupp ss g, ∀ v ∈ gateSupp ss g, comp u = comp v) :
    ValidComp (suppStep ss g) comp := by
  intro w u hu v hv
  rw [suppStep, getD_append_cases] at hu hv
  split_ifs at hu hv
  · exact hV w u hu v hv
  · exact hNew u hu v hv
  · simp at hu

theorem validComp_merge (ss : List (Finset (Fin 8))) (comp : Fin 8 → Fin 8)
    (hV : ValidComp ss comp) (g : Gate) (a b : ℕ) (u0 v0 : Fin 8)
    (hSupp : gateSupp ss g = ss.getD a ∅ ∪ ss.getD b ∅)
    (hu0 : u0 ∈ ss.getD a ∅) (hv0 : v0 ∈ ss.getD b ∅) :
    ValidComp (suppStep ss g) (fun k => if comp k = comp v0 then comp u0 else comp k) := by
  intro w u hu v hv
  rw [suppStep, getD_append_cases] at hu hv
  split_ifs at hu hv
  · have hEq : comp u = comp v := hV w u hu v hv
    simp [hEq]
  · rw [hSupp] at hu hv
    have hSide : ∀ z ∈ ss.getD a ∅ ∪ ss.getD b ∅,
        (if comp z = comp v0 then comp u0 else comp z) = comp u0 := by
      intro z hz
      rcases Finset.mem_union.mp hz with hza | hzb
      · have h1 : comp z = comp u0 := hV a z hza u0 hu0
        by_cases h2 : comp z = comp v0
        · simp [h2]
        · simp [h2, h1]
      · have h1 : comp z = comp v0 := hV b z hzb v0 hv0
        simp [h1]
    dsimp only
    rw [hSide u hu, hSide v hv]
  · simp at hu

theorem comp_bound (gs : List Gate) (hLegal : ∀ g ∈ gs, legalGate g)
    (ss : List (Finset (Fin 8))) (comp : Fin 8 → Fin 8) (hV : ValidComp ss comp) :
    ∃ comp' : Fin 8 → Fin 8,
      ValidComp (suppFold ss gs) comp' ∧
      (Finset.univ.image comp).card ≤ (Finset.univ.image comp').card + gs.length ∧
      ((Finset.univ.image comp).card = (Finset.univ.image comp').card + gs.length →
        IsStrictTree ss gs) := by
  induction gs generalizing ss comp with
  | nil =>
    exact ⟨comp, hV, by simp, fun _ => trivial⟩
  | cons g gs ih =>
    have hg := hLegal g List.mem_cons_self
    have hgs := fun k hk => hLegal k (List.mem_cons_of_mem g hk)
    by_cases hMerge : ∃ a b u0 v0, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧
        g.inputs = [a, b] ∧ u0 ∈ ss.getD a ∅ ∧ v0 ∈ ss.getD b ∅ ∧ comp u0 ≠ comp v0
    · rcases hMerge with ⟨a, b, u0, v0, hop, hin, hu0, hv0, hne⟩
      have hSupp : gateSupp ss g = ss.getD a ∅ ∪ ss.getD b ∅ := by
        rcases hop with h1 | h1 <;> simp [gateSupp, h1, hin]
      have hDisj : Disjoint (ss.getD a ∅) (ss.getD b ∅) := by
        rw [Finset.disjoint_left]
        intro z hza hzb
        exact hne ((hV a u0 hu0 z hza).trans (hV b z hzb v0 hv0))
      let comp1 : Fin 8 → Fin 8 := fun k => if comp k = comp v0 then comp u0 else comp k
      have hV1 : ValidComp (suppStep ss g) comp1 :=
        validComp_merge ss comp hV g a b u0 v0 hSupp hu0 hv0
      have hCard1 : (Finset.univ.image comp1).card + 1 = (Finset.univ.image comp).card :=
        image_merge_card comp u0 v0 hne
      obtain ⟨comp', hV', hLe, hEq⟩ := ih hgs (suppStep ss g) comp1 hV1
      refine ⟨comp', hV', ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro hTight
        simp only [List.length_cons] at hTight
        exact ⟨hop, ⟨a, b, hin, hDisj⟩, hEq (by omega)⟩
    · have hSame : ∀ u ∈ gateSupp ss g, ∀ v ∈ gateSupp ss g, comp u = comp v := by
        intro u hu v hv
        rcases hg with ⟨hop, hlen⟩
        rcases hop with h1 | h1 | h1
        · match h2 : g.inputs with
          | [] => simp [gateSupp, h1, h2] at hu
          | [a] =>
            simp only [gateSupp, h1, h2] at hu hv
            exact hV a u hu v hv
          | [a, b] =>
            simp only [gateSupp, h1, h2, Finset.mem_union] at hu hv
            rcases hu with hua | hub <;> rcases hv with hva | hvb
            · exact hV a u hua v hva
            · by_contra hne
              exact hMerge ⟨a, b, u, v, Or.inl h1, h2, hua, hvb, hne⟩
            · by_contra hne
              exact hMerge ⟨a, b, v, u, Or.inl h1, h2, hva, hub, Ne.symm hne⟩
            · exact hV b u hub v hvb
          | _ :: _ :: _ :: _ => simp [h2] at hlen
        · match h2 : g.inputs with
          | [] => simp [gateSupp, h1, h2] at hu
          | [a] =>
            simp only [gateSupp, h1, h2] at hu hv
            exact hV a u hu v hv
          | [a, b] =>
            simp only [gateSupp, h1, h2, Finset.mem_union] at hu hv
            rcases hu with hua | hub <;> rcases hv with hva | hvb
            · exact hV a u hua v hva
            · by_contra hne
              exact hMerge ⟨a, b, u, v, Or.inr h1, h2, hua, hvb, hne⟩
            · by_contra hne
              exact hMerge ⟨a, b, v, u, Or.inr h1, h2, hva, hub, Ne.symm hne⟩
            · exact hV b u hub v hvb
          | _ :: _ :: _ :: _ => simp [h2] at hlen
        · match h2 : g.inputs with
          | [] => simp [gateSupp, h1, h2] at hu
          | a :: _ =>
            simp only [gateSupp, h1, h2] at hu hv
            exact hV a u hu v hv
      have hV1 : ValidComp (suppStep ss g) comp := validComp_same ss comp hV g hSame
      obtain ⟨comp', hV', hLe, _⟩ := ih hgs (suppStep ss g) comp hV1
      refine ⟨comp', hV', ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro hTight
        simp only [List.length_cons] at hTight
        omega

def WireRO (ss : List (Finset (Fin 8))) (ws : (Fin 8 → Bool) → List Bool) : Prop :=
  ∀ w (m z : Fin 8 → Bool),
    (ws m).getD w false = true →
    (ws z).getD w false = false →
    (∀ i ∈ (ss.getD w ∅).filter (fun i => m i = true ∧ z i = false),
      (ws (Function.update m i false)).getD w false = false) →
    (∀ i ∈ (ss.getD w ∅).filter (fun i => m i = true ∧ z i = false),
      (ws (Function.update z i true)).getD w false = true) →
    ((ss.getD w ∅).filter (fun i => m i = true ∧ z i = false)).card = 1

theorem wireRO_init : WireRO initSupp (fun x => List.ofFn x) := by
  intro w m z hm hz _ _
  by_cases hw : w < 8
  · rw [ofFn_getD_lt m w hw] at hm
    rw [ofFn_getD_lt z w hw] at hz
    rw [initSupp_getD_lt w hw]
    have hF : ({⟨w, hw⟩} : Finset (Fin 8)).filter (fun i => m i = true ∧ z i = false) = {⟨w, hw⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · intro h; exact h.1
      · intro h; subst h; exact ⟨rfl, hm, hz⟩
    rw [hF, Finset.card_singleton]
  · rw [ofFn_getD_ge m w hw] at hm
    exact Bool.noConfusion hm

theorem wireRO_and (ss : List (Finset (Fin 8))) (ws : (Fin 8 → Bool) → List Bool)
    (hAgree : ∀ x y w, (∀ i ∈ ss.getD w ∅, x i = y i) → (ws x).getD w false = (ws y).getD w false)
    (hRO : WireRO ss ws) (a b : ℕ) (hDisj : Disjoint (ss.getD a ∅) (ss.getD b ∅))
    (m z : Fin 8 → Bool)
    (hm : ((ws m).getD a false && (ws m).getD b false) = true)
    (hz : ((ws z).getD a false && (ws z).getD b false) = false)
    (hMin : ∀ i ∈ (ss.getD a ∅ ∪ ss.getD b ∅).filter (fun i => m i = true ∧ z i = false),
      ((ws (Function.update m i false)).getD a false && (ws (Function.update m i false)).getD b false) = false)
    (hMax : ∀ i ∈ (ss.getD a ∅ ∪ ss.getD b ∅).filter (fun i => m i = true ∧ z i = false),
      ((ws (Function.update z i true)).getD a false && (ws (Function.update z i true)).getD b false) = true) :
    ((ss.getD a ∅ ∪ ss.getD b ∅).filter (fun i => m i = true ∧ z i = false)).card = 1 := by
  rw [Bool.and_eq_true] at hm
  rw [Bool.and_eq_false_iff] at hz
  rcases hz with hza | hzb
  · have hSub : (ss.getD a ∅ ∪ ss.getD b ∅).filter (fun i => m i = true ∧ z i = false) =
        (ss.getD a ∅).filter (fun i => m i = true ∧ z i = false) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨ha | hb, hmz⟩
        · exact ⟨ha, hmz⟩
        · exfalso
          have hna : i ∉ ss.getD a ∅ := Finset.disjoint_right.mp hDisj hb
          have hEq : (ws (Function.update z i true)).getD a false = (ws z).getD a false := by
            apply hAgree
            intro j hj
            have hji : j ≠ i := fun h => hna (h ▸ hj)
            simp [Function.update, hji]
          have hT := hMax i (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hb, hmz⟩)
          rw [Bool.and_eq_true, hEq, hza] at hT
          exact Bool.noConfusion hT.1
      · rintro ⟨ha, hmz⟩
        exact ⟨Or.inl ha, hmz⟩
    rw [hSub]
    apply hRO a m z hm.1 hza
    · intro i hi
      have hnb : i ∉ ss.getD b ∅ := Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp hi).1
      have hEq : (ws (Function.update m i false)).getD b false = (ws m).getD b false := by
        apply hAgree
        intro j hj
        have hji : j ≠ i := fun h => hnb (h ▸ hj)
        simp [Function.update, hji]
      have hF := hMin i (hSub ▸ hi)
      rw [hEq, hm.2, Bool.and_true] at hF
      exact hF
    · intro i hi
      have hT := hMax i (hSub ▸ hi)
      exact ((Bool.and_eq_true _ _).mp hT).1
  · have hSub : (ss.getD a ∅ ∪ ss.getD b ∅).filter (fun i => m i = true ∧ z i = false) =
        (ss.getD b ∅).filter (fun i => m i = true ∧ z i = false) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨ha | hb, hmz⟩
        · exfalso
          have hnb : i ∉ ss.getD b ∅ := Finset.disjoint_left.mp hDisj ha
          have hEq : (ws (Function.update z i true)).getD b false = (ws z).getD b false := by
            apply hAgree
            intro j hj
            have hji : j ≠ i := fun h => hnb (h ▸ hj)
            simp [Function.update, hji]
          have hT := hMax i (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ha, hmz⟩)
          rw [Bool.and_eq_true, hEq, hzb] at hT
          exact Bool.noConfusion hT.2
        · exact ⟨hb, hmz⟩
      · rintro ⟨hb, hmz⟩
        exact ⟨Or.inr hb, hmz⟩
    rw [hSub]
    apply hRO b m z hm.2 hzb
    · intro i hi
      have hna : i ∉ ss.getD a ∅ := Finset.disjoint_right.mp hDisj (Finset.mem_filter.mp hi).1
      have hEq : (ws (Function.update m i false)).getD a false = (ws m).getD a false := by
        apply hAgree
        intro j hj
        have hji : j ≠ i := fun h => hna (h ▸ hj)
        simp [Function.update, hji]
      have hF := hMin i (hSub ▸ hi)
      rw [hEq, hm.1, Bool.true_and] at hF
      exact hF
    · intro i hi
      have hT := hMax i (hSub ▸ hi)
      exact ((Bool.and_eq_true _ _).mp hT).2

theorem wireRO_or (ss : List (Finset (Fin 8))) (ws : (Fin 8 → Bool) → List Bool)
    (hAgree : ∀ x y w, (∀ i ∈ ss.getD w ∅, x i = y i) → (ws x).getD w false = (ws y).getD w false)
    (hRO : WireRO ss ws) (a b : ℕ) (hDisj : Disjoint (ss.getD a ∅) (ss.getD b ∅))
    (m z : Fin 8 → Bool)
    (hm : ((ws m).getD a false || (ws m).getD b false) = true)
    (hz : ((ws z).getD a false || (ws z).getD b false) = false)
    (hMin : ∀ i ∈ (ss.getD a ∅ ∪ ss.getD b ∅).filter (fun i => m i = true ∧ z i = false),
      ((ws (Function.update m i false)).getD a false || (ws (Function.update m i false)).getD b false) = false)
    (hMax : ∀ i ∈ (ss.getD a ∅ ∪ ss.getD b ∅).filter (fun i => m i = true ∧ z i = false),
      ((ws (Function.update z i true)).getD a false || (ws (Function.update z i true)).getD b false) = true) :
    ((ss.getD a ∅ ∪ ss.getD b ∅).filter (fun i => m i = true ∧ z i = false)).card = 1 := by
  rw [Bool.or_eq_true] at hm
  rw [Bool.or_eq_false_iff] at hz
  rcases hm with hma | hmb
  · have hSub : (ss.getD a ∅ ∪ ss.getD b ∅).filter (fun i => m i = true ∧ z i = false) =
        (ss.getD a ∅).filter (fun i => m i = true ∧ z i = false) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨ha | hb, hmz⟩
        · exact ⟨ha, hmz⟩
        · exfalso
          have hna : i ∉ ss.getD a ∅ := Finset.disjoint_right.mp hDisj hb
          have hEq : (ws (Function.update m i false)).getD a false = (ws m).getD a false := by
            apply hAgree
            intro j hj
            have hji : j ≠ i := fun h => hna (h ▸ hj)
            simp [Function.update, hji]
          have hF := hMin i (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hb, hmz⟩)
          rw [Bool.or_eq_false_iff, hEq, hma] at hF
          exact Bool.noConfusion hF.1
      · rintro ⟨ha, hmz⟩
        exact ⟨Or.inl ha, hmz⟩
    rw [hSub]
    apply hRO a m z hma hz.1
    · intro i hi
      have hF := hMin i (hSub ▸ hi)
      exact (Bool.or_eq_false_iff.mp hF).1
    · intro i hi
      have hnb : i ∉ ss.getD b ∅ := Finset.disjoint_left.mp hDisj (Finset.mem_filter.mp hi).1
      have hEq : (ws (Function.update z i true)).getD b false = (ws z).getD b false := by
        apply hAgree
        intro j hj
        have hji : j ≠ i := fun h => hnb (h ▸ hj)
        simp [Function.update, hji]
      have hT := hMax i (hSub ▸ hi)
      rw [hEq, hz.2, Bool.or_false] at hT
      exact hT
  · have hSub : (ss.getD a ∅ ∪ ss.getD b ∅).filter (fun i => m i = true ∧ z i = false) =
        (ss.getD b ∅).filter (fun i => m i = true ∧ z i = false) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨ha | hb, hmz⟩
        · exfalso
          have hnb : i ∉ ss.getD b ∅ := Finset.disjoint_left.mp hDisj ha
          have hEq : (ws (Function.update m i false)).getD b false = (ws m).getD b false := by
            apply hAgree
            intro j hj
            have hji : j ≠ i := fun h => hnb (h ▸ hj)
            simp [Function.update, hji]
          have hF := hMin i (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ha, hmz⟩)
          rw [Bool.or_eq_false_iff, hEq, hmb] at hF
          exact Bool.noConfusion hF.2
        · exact ⟨hb, hmz⟩
      · rintro ⟨hb, hmz⟩
        exact ⟨Or.inr hb, hmz⟩
    rw [hSub]
    apply hRO b m z hmb hz.2
    · intro i hi
      have hF := hMin i (hSub ▸ hi)
      exact (Bool.or_eq_false_iff.mp hF).2
    · intro i hi
      have hna : i ∉ ss.getD a ∅ := Finset.disjoint_right.mp hDisj (Finset.mem_filter.mp hi).1
      have hEq : (ws (Function.update z i true)).getD a false = (ws z).getD a false := by
        apply hAgree
        intro j hj
        have hji : j ≠ i := fun h => hna (h ▸ hj)
        simp [Function.update, hji]
      have hT := hMax i (hSub ▸ hi)
      rw [hEq, hz.1, Bool.false_or] at hT
      exact hT

theorem wireRO_fold (gs : List Gate) (ss : List (Finset (Fin 8))) (ws : (Fin 8 → Bool) → List Bool)
    (hLen : ∀ x, (ws x).length = ss.length)
    (hAgree : ∀ x y w, (∀ i ∈ ss.getD w ∅, x i = y i) → (ws x).getD w false = (ws y).getD w false)
    (hRO : WireRO ss ws) (hTree : IsStrictTree ss gs) :
    WireRO (suppFold ss gs) (fun x => wiresFold (ws x) gs) := by
  induction gs generalizing ss ws with
  | nil => exact hRO
  | cons g gs ih =>
    rcases hTree with ⟨hop, ⟨a, b, hin, hDisj⟩, hTree'⟩
    have hLegalG : legalGate g := ⟨hop.imp_right Or.inl, by simp [hin]⟩
    have hSupp : gateSupp ss g = ss.getD a ∅ ∪ ss.getD b ∅ := by
      rcases hop with h1 | h1 <;> simp [gateSupp, h1, hin]
    have hLen' : ∀ x, (wiresStep (ws x) g).length = (suppStep ss g).length := by
      intro x; simp [wiresStep, suppStep, hLen x]
    have hAgree' : ∀ x y w, (∀ i ∈ (suppStep ss g).getD w ∅, x i = y i) →
        (wiresStep (ws x) g).getD w false = (wiresStep (ws y) g).getD w false := by
      intro x y w hA
      rw [suppStep, getD_append_cases] at hA
      rw [wiresStep, wiresStep, getD_append_cases, getD_append_cases, hLen x, hLen y]
      split_ifs at hA ⊢
      · exact hAgree x y w hA
      · exact gate_eval_agree ss (ws x) (ws y) g hLegalG x y (hAgree x y) hA
      · rfl
    have hRO' : WireRO (suppStep ss g) (fun x => wiresStep (ws x) g) := by
      intro w m z hm hz hMin hMax
      simp only [suppStep, wiresStep, getD_append_cases, hLen] at hm hz hMin hMax ⊢
      by_cases h1 : w < ss.length
      · simp only [h1, ↓reduceIte] at hm hz hMin hMax ⊢
        exact hRO w m z hm hz hMin hMax
      · by_cases h2 : w = ss.length
        · simp only [h2, Nat.lt_irrefl, ↓reduceIte] at hm hz hMin hMax ⊢
          rw [hSupp] at hMin hMax ⊢
          rcases hop with h1op | h1op
          · simp only [h1op, hin, GateOp.eval, List.map_cons, List.map_nil, List.all_cons,
              List.all_nil, id_eq, Bool.and_true] at hm hz hMin hMax
            exact wireRO_and ss ws hAgree hRO a b hDisj m z hm hz hMin hMax
          · simp only [h1op, hin, GateOp.eval, List.map_cons, List.map_nil, List.any_cons,
              List.any_nil, id_eq, Bool.or_false] at hm hz hMin hMax
            exact wireRO_or ss ws hAgree hRO a b hDisj m z hm hz hMin hMax
        · simp only [h1, h2, ↓reduceIte] at hm
          exact Bool.noConfusion hm
    exact ih (suppStep ss g) (fun x => wiresStep (ws x) g) hLen' hAgree' hRO' hTree'

def bitsOf (n : ℕ) : Fin 8 → Bool :=
  fun i => n.testBit i.val

theorem all_vars_active : ∀ i : Fin 8, ∃ x : Fin 8 → Bool,
    tableF x ≠ tableF (Function.update x i (!x i)) := by
  intro i
  fin_cases i
  · exact ⟨bitsOf 0, by decide +kernel⟩
  · exact ⟨bitsOf 32, by decide +kernel⟩
  · exact ⟨bitsOf 0, by decide +kernel⟩
  · exact ⟨bitsOf 64, by decide +kernel⟩
  · exact ⟨bitsOf 0, by decide +kernel⟩
  · exact ⟨bitsOf 2, by decide +kernel⟩
  · exact ⟨bitsOf 2, by decide +kernel⟩
  · exact ⟨bitsOf 32, by decide +kernel⟩

theorem lower (t : ℕ) (h : HasCircuitSize 8 tableF t) : 8 ≤ t := by
  by_contra hlt
  have ht : t ≤ 7 := by omega
  obtain ⟨⟨gs, o⟩, hFit, hSize, hEval⟩ := h
  have hLen : gs.length ≤ 7 := le_trans hSize ht
  have hLegal : ∀ g ∈ gs, legalGate g := by
    intro g hg
    have h1 := hFit g hg
    simpa only [legalGate, Set.mem_insert_iff, Set.mem_singleton_iff] using h1
  have hFull : (suppFold initSupp gs).getD o ∅ = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true]
    by_contra hni
    obtain ⟨x, hx⟩ := all_vars_active i
    have hAgree : ∀ j ∈ (suppFold initSupp gs).getD o ∅,
        x j = Function.update x i (!x i) j := by
      intro j hj
      have hji : j ≠ i := fun h => hni (h ▸ hj)
      simp [Function.update, hji]
    have hEq := eval_agree_on_supp gs o hLegal x (Function.update x i (!x i)) hAgree
    rw [hEval x, hEval (Function.update x i (!x i))] at hEq
    exact hx hEq
  have hV0 : ValidComp initSupp id := by
    intro w u hu v hv
    by_cases hw : w < 8
    · rw [initSupp_getD_lt w hw] at hu hv
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
    · rw [initSupp_getD_ge w hw] at hu
      exact absurd hu (Finset.notMem_empty u)
  obtain ⟨comp', hV', hLe, hTreeEq⟩ := comp_bound gs hLegal initSupp id hV0
  have hCard0 : (Finset.univ.image (id : Fin 8 → Fin 8)).card = 8 := by decide
  have hConst : ∀ u v : Fin 8, comp' u = comp' v := by
    intro u v
    exact hV' o u (by rw [hFull]; exact Finset.mem_univ u) v (by rw [hFull]; exact Finset.mem_univ v)
  have hCard1 : (Finset.univ.image comp').card = 1 := by
    have hImg : Finset.univ.image comp' = {comp' 0} := by
      ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨k, hk⟩ => hk.symm.trans (hConst k 0), fun hc => ⟨0, hc.symm⟩⟩
    rw [hImg, Finset.card_singleton]
  have hTree : IsStrictTree initSupp gs := hTreeEq (by omega)
  have hRO : WireRO (suppFold initSupp gs) (fun x => wiresFold (List.ofFn x) gs) :=
    wireRO_fold gs initSupp (fun x => List.ofFn x)
      (fun x => by simp [initSupp]) init_agree wireRO_init hTree
  have hCardD := hRO o (bitsOf 34) (bitsOf 192)
    (by change (Circuit.mk gs o).eval (List.ofFn (bitsOf 34)) = true; rw [hEval]; decide +kernel)
    (by change (Circuit.mk gs o).eval (List.ofFn (bitsOf 192)) = false; rw [hEval]; decide +kernel)
    (by
      intro i hi
      rw [hFull] at hi
      change (Circuit.mk gs o).eval (List.ofFn (Function.update (bitsOf 34) i false)) = false
      rw [hEval]
      fin_cases i <;> revert hi <;> decide +kernel)
    (by
      intro i hi
      rw [hFull] at hi
      change (Circuit.mk gs o).eval (List.ofFn (Function.update (bitsOf 192) i true)) = true
      rw [hEval]
      fin_cases i <;> revert hi <;> decide +kernel)
  rw [hFull] at hCardD
  have hTwo : (Finset.univ.filter (fun i : Fin 8 => bitsOf 34 i = true ∧ bitsOf 192 i = false)).card = 2 := by
    decide +kernel
  omega

end PEqualNP.Outside.V_meta_110422__k8

theorem PEqualNP.Outside.V_meta_110422__k8 : (PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFFFFFFFFFFFEFFFFFFFFFFFFFAFAFFFFFFFEFFFFFFFEFFFFFEFEFFFFFAFA : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => (0xFFFFFFFFFFFFFFFEFFFFFFFFFFFFFAFAFFFFFFFEFFFFFFFEFFFFFEFEFFFFFAFA : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_110422__k8.upper, PEqualNP.Outside.V_meta_110422__k8.lower⟩
