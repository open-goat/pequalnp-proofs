import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1756

private def Cover {V : Type} (R : V → V → Prop) (D : Finset V) (f : V → V) :=
  Function.Involutive f ∧ (∀ x ∈ D, R x (f x)) ∧ ∀ x ∉ D, f x = x

private theorem in_cover {V : Type} {R : V → V → Prop} {D : Finset V} {f : V → V}
    (hf : Cover R D f) {x : V} (hx : x ∈ D) : f x ∈ D := by
  by_contra hn
  have := hf.2.2 (f x) hn
  rw [hf.1] at this
  exact hn (this ▸ hx)

private theorem move_hole {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop)
    (sym : ∀ x y, R x y → R y x) (irr : ∀ x, ¬R x x)
    (U B : Finset V) (sub : U ⊆ B) (g : V → V) (hg : Cover R B g)
    (x : V) (hx : x ∈ U) (f : V → V) (hf : Cover R (U.erase x) f) :
    ∃ w ∈ B, w ∉ U ∧ ∃ k, Cover R (insert w U) k := by
  classical
  let score := fun (k : V → V) => (Finset.univ.filter (fun a => k a = g a)).card
  let opts := Finset.univ.filter (fun k : V → V => ∃ i ∈ U, Cover R (U.erase i) k)
  have mem : f ∈ opts := by simpa [opts] using (show ∃ i ∈ U, Cover R (U.erase i) f from ⟨x,hx,hf⟩)
  obtain ⟨k, hk, best⟩ := opts.exists_max_image score ⟨f,mem⟩
  obtain ⟨i, hi, hc⟩ : ∃ i ∈ U, Cover R (U.erase i) k := (Finset.mem_filter.mp hk).2
  let y := g i
  have hey : R i y := hg.2.1 i (sub hi)
  have hyi : y ≠ i := fun e => irr i (e ▸ hey)
  have hki : k i = i := hc.2.2 _ (Finset.notMem_erase _ _)
  have hgy : g y = i := hg.1 i
  by_cases hy : y ∈ U
  · have hyD : y ∈ U.erase i := Finset.mem_erase.mpr ⟨hyi,hy⟩
    let z := k y
    have hzD : z ∈ U.erase i := in_cover hc hyD
    obtain ⟨hzi,hz⟩ := Finset.mem_erase.mp hzD
    have hzy : z ≠ y := by
      intro e
      have hr : R y z := hc.2.1 y hyD
      rw [e] at hr
      exact irr y hr
    have hkz : k z = y := hc.1 y
    let t := fun a => if a = i then y else if a = y then i else if a = z then z else k a
    have unchanged (a : V) (ai : a ≠ i) (ay : a ≠ y) (az : a ≠ z) :
        k a ≠ i ∧ k a ≠ y ∧ k a ≠ z := by
      have hinj := hc.1.injective
      exact ⟨fun e => ai (hinj (e.trans hki.symm)), fun e => az (hinj (e.trans hkz.symm)),
        fun e => ay (hinj e)⟩
    have ht : Cover R (U.erase z) t := by
      refine ⟨?_, ?_, ?_⟩
      · intro a
        by_cases ai : a = i <;> by_cases ay : a = y <;> by_cases az : a = z <;>
          simp_all [t]
        exact hc.1 a
      · intro a ha
        obtain ⟨az, au⟩ := Finset.mem_erase.mp ha
        by_cases ai : a = i
        · simpa [ai,t] using hey
        by_cases ay : a = y
        · simpa [ay,t,hyi] using sym i y hey
        simpa [t, ai, ay, az] using hc.2.1 a (Finset.mem_erase.mpr ⟨ai,au⟩)
      · intro a ha
        by_cases az : a = z
        · simp [az,t,hzi,hzy]
        have au : a ∉ U := fun e => ha (Finset.mem_erase.mpr ⟨az,e⟩)
        have ai : a ≠ i := fun e => au (e ▸ hi)
        have ay : a ≠ y := fun e => au (e ▸ hy)
        simp [t,ai,ay,az,hc.2.2 a (fun e => au (Finset.mem_of_mem_erase e))]
    have le := best t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,hz,ht⟩)
    have lt : score k < score t := by
      apply Finset.card_lt_card
      apply lt_of_le_of_ne
      · intro a ha
        have e := (Finset.mem_filter.mp ha).2
        have az : a ≠ z := by
          intro he
          subst a
          have eq : g z = y := e.symm.trans hkz
          exact hzi (hg.1.injective eq)
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        by_cases ai : a = i
        · simp [ai,t,y]
        by_cases ay : a = y
        · simp [ay,t,hyi,hgy]
        simp [t,ai,ay,az,e]
      · intro eq
        have h : i ∈ Finset.univ.filter (fun a => t a = g a) := by simp [t,y]
        rw [← eq] at h
        exact hyi ((Finset.mem_filter.mp h).2.symm.trans hki)
    omega
  · have hky : k y = y := hc.2.2 y (fun e => hy (Finset.mem_of_mem_erase e))
    let t := fun a => if a = i then y else if a = y then i else k a
    refine ⟨y,in_cover hg (sub hi),hy,t,?_,?_,?_⟩
    · intro a
      by_cases ai : a = i
      · simp [ai,t,hyi]
      by_cases ay : a = y
      · simp [ay,t,hyi]
      have aki : k a ≠ i := fun e => ai (hc.1.injective (e.trans hki.symm))
      have aky : k a ≠ y := fun e => ay (hc.1.injective (e.trans hky.symm))
      simpa [t,ai,ay,aki,aky] using hc.1 a
    · intro a ha
      by_cases ai : a = i
      · simpa [ai,t] using hey
      by_cases ay : a = y
      · simpa [ay,t,hyi] using sym i y hey
      simpa [t,ai,ay] using hc.2.1 a (Finset.mem_erase.mpr ⟨ai,(Finset.mem_insert.mp ha).resolve_left ay⟩)
    · intro a ha
      have ay : a ≠ y := fun e => ha (e ▸ Finset.mem_insert_self _ _)
      have au : a ∉ U := fun e => ha (Finset.mem_insert_of_mem e)
      have ai : a ≠ i := fun e => au (e ▸ hi)
      simp [t,ai,ay,hc.2.2 a (fun e => au (Finset.mem_of_mem_erase e))]

private abbrev V (d h : Nat) := Fin d ⊕ Fin h

private def active {d h} (S : Finset (Fin d)) (x : V d h) :=
  Sum.elim (fun i => i ∈ S) (fun _ => True) x

private instance {d h} (S : Finset (Fin d)) : DecidablePred (active (h := h) S) :=
  fun x => match x with
    | .inl i => inferInstanceAs (Decidable (i ∈ S))
    | .inr _ => isTrue trivial

private def dom {d h} (S : Finset (Fin d)) : Finset (V d h) := Finset.univ.filter (active S)

private theorem dom_mem {d h S} {x : V d h} : x ∈ dom S ↔ active S x := by simp [dom]

private def okEdge (L : Fin 3 → Bool) (b : Fin 5) : Bool :=
  (List.ofFn L ++ [true,false]).getD b.val false

private abbrev T {d} (h) (S : Finset (Fin d)) := {x : V d h // active S x}

private noncomputable def cnt {d h} (lab : V d h → V d h → Fin 5) (L : Fin 3 → Bool) (S : Finset (Fin d)) :=
  Nat.card {f : T h S → T h S // ∀ x, f (f x) = x ∧ okEdge L (lab x.val (f x).val) = true}

private theorem cnt_pos {d h lab L S} :
    0 < cnt (d := d) (h := h) lab L S ↔ ∃ f, Cover (fun a b => okEdge L (lab a b) = true) (dom S) f := by
  classical
  rw [cnt, Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨⟨f,hf⟩⟩,_⟩
    let k (a : V d h) := if ha : active S a then (f ⟨a,ha⟩).val else a
    refine ⟨k,?_,?_,?_⟩
    · intro a
      by_cases ha : active S a
      · simpa [k,ha,(f ⟨a,ha⟩).property] using congrArg Subtype.val (hf ⟨a,ha⟩).1
      · simp [k,ha]
    · intro a ha
      simpa [k,dom_mem.mp ha] using (hf ⟨a,dom_mem.mp ha⟩).2
    · intro a ha
      simp [k,mt dom_mem.mpr ha]
  · rintro ⟨f,hf⟩
    let k (a : T h S) : T h S := ⟨f a.val,dom_mem.mp (in_cover hf (dom_mem.mpr a.property))⟩
    exact ⟨⟨⟨k,fun x => ⟨Subtype.ext (hf.1 x.val),hf.2.1 x.val (dom_mem.mpr x.property)⟩⟩⟩,inferInstance⟩

private def color (d t : Nat) := Fin.ofNat 3 (2*t) - Fin.ofNat 3 d

private theorem upper {d h : Nat} {p : Fin 2} (lab : V d h → V d h → Fin 5)
    (hs : ∀ a b, lab a b = lab b a) (hd : ∀ a, lab a a = 4)
    (hc : ∀ L S, cnt lab L S = if S.card % 2 = p.val ∧ L (color d S.card) = true then 1 else 0) :
    d ≤ p.val + 3 := by
  classical
  by_contra! hn
  obtain ⟨B,_,cb⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin d)))
    (n := p.val+4) (by simp; omega)
  obtain ⟨U,hu,cu⟩ := Finset.exists_subset_card_eq (s := B) (n := p.val+1) (by omega)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < U.card by omega)
  let A := U.erase i
  have ca : A.card = p.val := by simp [A,Finset.card_erase_of_mem hi,cu]
  let L := fun c => decide (c ≠ color d (p.val+2))
  have diff (a b : Nat) (hab : (2*a)%3 ≠ (2*b)%3) : color d a ≠ color d b := by
    intro e
    exact hab (congrArg Fin.val (sub_left_inj.mp e : Fin.ofNat 3 (2*a) = Fin.ofNat 3 (2*b)))
  have hp := p.isLt
  have hA : 0 < cnt lab L A := by
    rw [hc, ca, if_pos ?_]
    · decide
    · exact ⟨by omega, by simpa [L] using diff _ _ (by omega : (2*p.val)%3 ≠ (2*(p.val+2))%3)⟩
  have hB : 0 < cnt lab L B := by
    rw [hc, cb, if_pos ?_]
    · decide
    · exact ⟨by omega, by simpa [L] using diff _ _ (by omega : (2*(p.val+4))%3 ≠ (2*(p.val+2))%3)⟩
  obtain ⟨f,hf⟩ := cnt_pos.mp hA
  obtain ⟨g,hg⟩ := cnt_pos.mp hB
  have sub : dom (h := h) U ⊆ dom B := by
    rintro (j|j) hj
    · exact dom_mem.mpr (hu (dom_mem.mp hj : j ∈ U))
    · exact dom_mem.mpr trivial
  have era : dom (h := h) A = (dom U).erase (.inl i) := by
    ext x
    cases x <;> simp [dom,active,A]
  rw [era] at hf
  obtain ⟨w,wb,wu,k,hk⟩ := move_hole _ (fun x y e => by rwa [hs y x]) (fun x => by simp [hd,okEdge])
    _ _ sub g hg (.inl i) (dom_mem.mpr hi) f hf
  cases w with
  | inr j => exact wu (dom_mem.mpr trivial)
  | inl j =>
    have hj : j ∉ U := fun e => wu (dom_mem.mpr e)
    have ins : insert (Sum.inl j) (dom (h := h) U) = dom (insert j U) := by
      ext x
      cases x <;> simp [dom,active]
    rw [ins] at hk
    have pos := cnt_pos.mpr ⟨k,hk⟩
    have cc : (insert j U).card = p.val+2 := by rw [Finset.card_insert_of_notMem hj,cu]
    simp [hc,cc,L] at pos

private def enum {d h} (lab : V d h → V d h → Fin 5) (L : Fin 3 → Bool) (S : Finset (Fin d)) :=
  (Fintype.piFinset (fun x : T h S => Finset.univ.filter (fun y : T h S =>
    okEdge L (lab x.val y.val) = true))).filter (fun f => ∀ x, f (f x) = x)

private theorem count_enum {d h lab L S} : cnt (d := d) (h := h) lab L S = (enum lab L S).card := by
  classical
  apply Nat.subtype_card
  intro f
  simp only [enum, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_univ, true_and]
  exact ⟨fun h x => ⟨h.2 x,h.1 x⟩, fun h => ⟨fun x => (h x).2, fun x => (h x).1⟩⟩

private def edge (d p a b : Nat) : Fin 5 :=
  let x := min a b
  let y := max a b
  if (x ≤ 1 ∧ y = 4) ∨ (2 ≤ x ∧ x ≤ 3 ∧ y = 6) then 3
  else if (x = 1 ∨ x = 2) ∧ y = 5 then (color d (p+2)).castLE (by decide)
  else if (x = 4 ∧ y = 5) ∨ (x = 5 ∧ y = 6) then (color d p).castLE (by decide)
  else 4

private def node {d h} : V d h → Nat
  | .inl i => i.val
  | .inr j => if j.val < 3 then j.val+4 else 3

private def gadget (d h p : Nat) (a b : V d h) := edge d p (node a) (node b)

private def cert (d h p : Nat) :=
  ∀ (L : Fin 3 → Bool) (S : Finset (Fin d)),
    (enum (gadget d h p) L S).card = if S.card % 2 = p ∧ L (color d S.card) = true then 1 else 0

private instance (d h p : Nat) : Decidable (cert d h p) := by unfold cert; infer_instance

set_option maxHeartbeats 2000000 in
private theorem certificates (d : Nat) (p : Fin 2) (hb : d ≤ p.val+3) :
    cert d (if p.val = 0 then 4 else 3) p.val := by
  fin_cases p <;> norm_num at hb ⊢ <;> interval_cases d <;> decide +kernel

end PEqualNP.Outside.L_lib_1756

open PEqualNP.Outside.L_lib_1756 in
theorem PEqualNP.Outside.L_lib_1756 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d : Nat) (p : Fin 2),
  let col := fun t : Nat => Fin.ofNat 3 (2*t) - Fin.ofNat 3 d
  let works := fun (h : Nat) =>
    let N := Fin d ⊕ Fin h
    ∃ lab : N → N → Fin 5,
      (∀ u v, lab u v = lab v u) ∧ (∀ u, lab u u = 4) ∧
      (∀ i j : Fin d, lab (Sum.inl i) (Sum.inl j) = 4) ∧
      ∀ (L : Fin 3 → Bool) (S : Finset (Fin d)),
        let active := fun x : N => Sum.elim (fun i => i ∈ S) (fun _ => True) x
        let T := {x : N // active x}
        let bits := List.ofFn L ++ [true, false]
        let pm := fun (f : T → T) => ∀ x, f (f x) = x ∧
          bits.getD (lab x.val (f x).val).val false = true
        Nat.card {f // pm f} =
          if S.card % 2 = p.val ∧ L (col S.card) = true then 1 else 0
  (d ≤ p.val+3 → ∃ h ≤ 5, works h) ∧ ((∃ h, works h) → d ≤ p.val+3)) := by
  intro d p
  dsimp only
  constructor
  · intro hb
    let h := if p.val = 0 then 4 else 3
    refine ⟨h,by dsimp [h]; split <;> decide,gadget d h p.val,?_,?_,?_,?_⟩
    · intro a b
      simp only [gadget,edge,min_comm (node a),max_comm (node a)]
    · intro a
      simp [gadget,edge]; split_ifs <;> omega
    · intro i j
      have := i.isLt
      have := j.isLt
      have := p.isLt
      have hm : max i.val j.val < 4 := by omega
      simp [gadget,edge,node,show max i.val j.val ≠ 4 by omega,
        show max i.val j.val ≠ 5 by omega,show max i.val j.val ≠ 6 by omega]
    · intro L S
      change cnt _ L S = _
      rw [count_enum,certificates d p hb L S]
      unfold color
      split_ifs <;> rfl
  · rintro ⟨h,lab,hs,hd,_,hc⟩
    apply upper lab hs hd
    intro L S
    specialize hc L S
    unfold color
    split_ifs at * <;> assumption
