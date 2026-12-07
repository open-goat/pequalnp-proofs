import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30872

private inductive Node where
  | win (maskA maskB packP packQ : ℕ)
  | branch (v : ℕ) (children : List (ℕ × ℕ))

private inductive CTree where
  | leaf (val : Node)
  | node (sz : ℕ) (l r : CTree)

private def CTree.get : CTree → ℕ → Node
  | CTree.leaf v, _ => v
  | CTree.node sz l r, i => if i < sz then l.get i else r.get (i - sz)

private def nextOf (pack u : ℕ) : ℕ := (pack >>> (5 * u)) &&& 31

private def hasEdge (N : List (List ℕ)) (added : List (ℕ × ℕ)) (u y : ℕ) : Bool :=
  (N.getD u []).contains y || added.contains (u, y)

private def checkMask (N : List (List ℕ)) (n : ℕ) (added : List (ℕ × ℕ)) (mask pack : ℕ) : Bool :=
  (List.range n).all fun u =>
    if mask.testBit u then
      let y := nextOf pack u
      decide (y < n) && mask.testBit y && hasEdge N added u y
    else true

private def checkDAG (N : List (List ℕ)) (n s t : ℕ) (dag : CTree) : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, added, idx =>
    match dag.get idx with
    | Node.win maskA maskB packP packQ =>
        (maskA &&& maskB == 0) &&
        maskA.testBit s && maskB.testBit t &&
        checkMask N n added maskA packP &&
        checkMask N n added maskB packQ
    | Node.branch v children =>
        decide (v < n) && decide ((N.getD v []).length ≤ 2) &&
        (List.range n).all fun w =>
          if w == v || (N.getD v []).contains w then true
          else match children.lookup w with
            | none => false
            | some cid => checkDAG N n s t dag fuel ((v, w) :: added) cid

private lemma hasEdge_sound {N M : List (List ℕ)} {added : List (ℕ × ℕ)} {u y : ℕ}
    (hN : ∀ w ∈ N.getD u [], w ∈ M.getD u [])
    (hAdd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    (h : hasEdge N added u y = true) : y ∈ M.getD u [] := by
  unfold hasEdge at h
  rw [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact hN y (by simpa [List.contains_iff_mem] using h1)
  · exact hAdd (u, y) (by simpa [List.contains_iff_mem] using h2)

private lemma checkMask_step {N M : List (List ℕ)} {n : ℕ} {added : List (ℕ × ℕ)} {mask pack : ℕ}
    (hNM : ∀ v < n, ∀ w ∈ N.getD v [], w ∈ M.getD v [])
    (hAdd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    (hchk : checkMask N n added mask pack = true)
    {u : ℕ} (hu_lt : u < n) (hu_bit : mask.testBit u = true) :
    nextOf pack u < n ∧ mask.testBit (nextOf pack u) = true ∧ nextOf pack u ∈ M.getD u [] := by
  unfold checkMask at hchk
  rw [List.all_eq_true] at hchk
  have h1 := hchk u (List.mem_range.mpr hu_lt)
  simp only [hu_bit, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
  exact ⟨h1.1.1, h1.1.2, hasEdge_sound (hNM u hu_lt) hAdd h1.2⟩

private lemma bit_disjoint_ne {a b x y : ℕ} (hd : (a &&& b) = 0)
    (hx : a.testBit x = true) (hy : b.testBit y = true) : x ≠ y := by
  intro hxy; subst hxy
  have h0 : (a &&& b).testBit x = false := by rw [hd]; simp
  rw [Nat.testBit_and, hx, hy] at h0
  exact Bool.noConfusion h0

private lemma checkDAG_sound {N M : List (List ℕ)} {n s t : ℕ} {dag : CTree}
    (hs : s < n) (ht : t < n)
    (hM : ∀ v < n, (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < n ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card)
    (fuel : ℕ) (added : List (ℕ × ℕ)) (idx : ℕ)
    (hAdd : ∀ p ∈ added, p.2 ∈ M.getD p.1 [])
    (hchk : checkDAG N n s t dag fuel added idx = true) :
    ∃ p q : ℕ → ℕ, p 0 = s ∧ q 0 = t ∧
      (∀ i : ℕ, p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) []) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  induction fuel generalizing added idx with
  | zero => exact Bool.noConfusion hchk
  | succ fuel ih =>
    unfold checkDAG at hchk
    cases hnd : dag.get idx with
    | win maskA maskB packP packQ =>
      rw [hnd] at hchk
      simp only [Bool.and_eq_true, beq_iff_eq] at hchk
      obtain ⟨⟨⟨⟨hd, hsA⟩, htB⟩, hchkA⟩, hchkB⟩ := hchk
      let p : ℕ → ℕ := fun i => (nextOf packP)^[i] s
      let q : ℕ → ℕ := fun i => (nextOf packQ)^[i] t
      have hNM : ∀ v < n, ∀ w ∈ N.getD v [], w ∈ M.getD v [] := fun v hv => (hM v hv).1
      have hp : ∀ i, p i < n ∧ maskA.testBit (p i) = true := by
        intro i; induction i with
        | zero => exact ⟨hs, hsA⟩
        | succ i ihp =>
          have hstep := checkMask_step hNM hAdd hchkA ihp.1 ihp.2
          simpa [p, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      have hq : ∀ i, q i < n ∧ maskB.testBit (q i) = true := by
        intro i; induction i with
        | zero => exact ⟨ht, htB⟩
        | succ i ihq =>
          have hstep := checkMask_step hNM hAdd hchkB ihq.1 ihq.2
          simpa [q, Function.iterate_succ_apply'] using ⟨hstep.1, hstep.2.1⟩
      refine ⟨p, q, rfl, rfl, fun i => ?_, fun i j => bit_disjoint_ne hd (hp i).2 (hq j).2⟩
      have hpS := checkMask_step hNM hAdd hchkA (hp i).1 (hp i).2
      have hqS := checkMask_step hNM hAdd hchkB (hq i).1 (hq i).2
      exact ⟨by simpa [p, Function.iterate_succ_apply'] using hpS.2.2, by simpa [q, Function.iterate_succ_apply'] using hqS.2.2⟩
    | branch v children =>
      rw [hnd] at hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
      obtain ⟨⟨hv_lt, hv_len⟩, hall⟩ := hchk
      have hcardN : (N.getD v []).toFinset.card < 3 := by
        exact lt_of_le_of_lt (List.toFinset_card_le (l := N.getD v [])) (by omega)
      have hcardM : 3 ≤ (M.getD v []).toFinset.card := (hM v hv_lt).2.2
      have hlt : (N.getD v []).toFinset.card < (M.getD v []).toFinset.card := by omega
      obtain ⟨w, hwM, hwN⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [List.mem_toFinset] at hwM hwN
      obtain ⟨hw_lt, hw_ne⟩ := (hM v hv_lt).2.1 w hwM
      have hbranch := hall w (List.mem_range.mpr hw_lt)
      have hcond : (w == v || (N.getD v []).contains w) = false := by
        rw [Bool.or_eq_false_iff]
        refine ⟨beq_false_of_ne hw_ne, ?_⟩
        cases hc : (N.getD v []).contains w with
        | false => rfl
        | true => exact False.elim (hwN (List.contains_iff_mem.mp hc))
      rw [hcond] at hbranch
      simp only [Bool.false_eq_true, ↓reduceIte] at hbranch
      cases hlu : children.lookup w with
      | none => rw [hlu] at hbranch; exact Bool.noConfusion hbranch
      | some cid =>
        rw [hlu] at hbranch
        have hAdd' : ∀ p ∈ (v, w) :: added, p.2 ∈ M.getD p.1 [] := by
          intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
          · exact hwM
          · exact hAdd p hp'
        exact ih ((v, w) :: added) cid hAdd' hbranch

private def baseN : List (List ℕ) := [[1, 11], [2, 12], [3, 4], [4, 5, 17], [5, 6, 17], [13, 14], [7, 8], [8, 15], [9, 10], [10, 16], [0, 1], [1, 2], [2, 3], [6, 7, 14], [6, 7], [8, 9], [0, 10], [13, 14]]

private def proofDAG : CTree :=
  CTree.node 68 (CTree.node 34 (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 8 [(0, 1), (1, 2), (2, 93), (3, 94), (4, 95), (5, 96), (6, 97), (7, 98), (11, 114), (12, 115), (13, 116), (14, 117), (15, 118), (16, 134), (17, 135)])) (CTree.leaf (Node.win 46762 2389 340272101426419669827968 72057602634158091))) (CTree.node 1 (CTree.leaf (Node.branch 10 [(2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 24), (9, 25), (11, 41), (12, 42), (13, 43), (14, 44), (15, 45), (16, 61), (17, 92)])) (CTree.leaf (Node.win 111275 1364 340272100511625995518337 2262803526193152)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 107191 148808 340268641747112180060225 541605850740466878163484672)) (CTree.leaf (Node.win 107183 1360 340268641747112174980161 4514603339874304))) (CTree.node 1 (CTree.leaf (Node.win 238223 17760 503253409601432848416934977 7083555364808178008064)) (CTree.leaf (Node.win 107183 1344 340268641747112174980161 6766403147268096))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 6 [(0, 9), (1, 10), (2, 11), (3, 12), (4, 13), (5, 14), (9, 15), (10, 16), (11, 17), (12, 18), (13, 19), (14, 20), (15, 21), (16, 22), (17, 23)])) (CTree.leaf (Node.win 87 1408 6295617 7892569342083072))) (CTree.node 1 (CTree.leaf (Node.win 86 1408 1080037440 7892569342083072)) (CTree.leaf (Node.win 86 1408 2153779264 7892569342083072)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 94 1408 3227651136 7892569342083072)) (CTree.leaf (Node.win 86 1408 4301262912 7892569342083072))) (CTree.node 1 (CTree.leaf (Node.win 8302 1408 221360928890319703104 7892569342083072)) (CTree.node 1 (CTree.leaf (Node.win 66135 1408 562959623393345 7892569342083072)) (CTree.leaf (Node.win 13418 215957 224820819309415793024 541607031401329606639226891))))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 2134 1408 36028808836419648 7892569342083072)) (CTree.leaf (Node.win 4182 1408 2305843022104891456 7892569342083072))) (CTree.node 1 (CTree.leaf (Node.win 8278 1408 221360928898479558720 7892569342083072)) (CTree.leaf (Node.win 16470 1408 7083549724319506501696 7892569342083072)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 98903 1408 340010387329580521230401 7892569342083072)) (CTree.leaf (Node.win 65623 1408 17186164801 7892569342083072))) (CTree.node 1 (CTree.leaf (Node.win 139342 1408 502913362320614639446559808 7892569342083072)) (CTree.leaf (Node.win 99031 1280 340010387330087327371329 9018194371018752))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.branch 15 [(0, 26), (1, 27), (2, 28), (3, 29), (4, 30), (5, 31), (6, 32), (7, 33), (10, 34), (11, 35), (12, 36), (13, 37), (14, 38), (16, 39), (17, 40)])) (CTree.leaf (Node.win 32983 1792 522918563905 10494838487121920))) (CTree.node 1 (CTree.leaf (Node.win 32982 1792 37778931863480080273472 10494838487121920)) (CTree.leaf (Node.win 32982 1792 75557863726437241983040 10494838487121920)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 32990 1792 113336795589394403822656 10494838487121920)) (CTree.leaf (Node.win 32982 1792 151115727452351565402176 10494838487121920))) (CTree.node 1 (CTree.leaf (Node.win 41134 1792 189152913732333574720576 10494838487121920)) (CTree.node 1 (CTree.leaf (Node.win 32982 1792 226673591178265888821312 10494838487121920)) (CTree.leaf (Node.win 32982 1792 264452523041223050530880 10494838487121920)))))))) (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 46250 68437 378051032937533110649216 72630448192229387)) (CTree.leaf (Node.win 35030 1792 415568286521848716333120 10494838487121920))) (CTree.node 1 (CTree.leaf (Node.win 37078 1792 453349488199018072772672 10494838487121920)) (CTree.leaf (Node.win 41134 1792 491384368635990868397120 10494838487121920)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 49326 1792 537169187426938009062464 10494838487121920)) (CTree.leaf (Node.win 98519 1792 604462909807837505916993 10494838487121920))) (CTree.node 1 (CTree.leaf (Node.win 172174 1792 503555641055773555757190208 10494838487121920)) (CTree.leaf (Node.win 111275 3412 340272100511625995518337 84453496725704704))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 107191 152904 340268641747112180060225 541605854209364491145609216)) (CTree.leaf (Node.win 115375 9536 348274528675102153935937 221375576587009785856))) (CTree.node 1 (CTree.leaf (Node.win 107183 17728 340268641747112174980161 7083565497906869829632)) (CTree.leaf (Node.branch 7 [(0, 46), (1, 47), (2, 48), (3, 49), (4, 50), (5, 51), (6, 52), (9, 53), (10, 54), (11, 55), (12, 56), (13, 57), (14, 58), (16, 59), (17, 60)])))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 215 34048 7522488385 302231471803151012593664)) (CTree.leaf (Node.win 214 34048 41882226752 302231471803151012593664))) (CTree.node 1 (CTree.leaf (Node.win 214 34048 76241965120 302231471803151012593664)) (CTree.node 1 (CTree.leaf (Node.win 222 34048 110601833536 302231471803151012593664)) (CTree.leaf (Node.win 214 34048 144961441856 302231471803151012593664))))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 8366 34048 258254417204168789056 302231471803151012593664)) (CTree.leaf (Node.win 214 34048 213680918592 302231471803151012593664))) (CTree.node 1 (CTree.leaf (Node.win 66263 34048 563266713555009 302231471803151012593664)) (CTree.leaf (Node.win 13482 68437 261714307789694861696 72630448192229387)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 2262 34048 36029182498574400 302231471803151012593664)) (CTree.leaf (Node.win 4310 34048 2305843429053042752 302231471803151012593664))) (CTree.node 1 (CTree.leaf (Node.win 8366 34048 258254417479046696000 302231471803151012593664)) (CTree.leaf (Node.win 16558 34048 8264141345503385390144 302231471803151012593664))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 65751 34048 557278302273 302231471803151012593664)) (CTree.leaf (Node.win 139406 34048 502913399214103352727604288 302231471803151012593664))) (CTree.node 1 (CTree.leaf (Node.branch 9 [(0, 62), (1, 63), (2, 64), (3, 65), (4, 66), (5, 67), (6, 68), (7, 69), (8, 70), (11, 86), (12, 87), (13, 88), (14, 89), (15, 90), (17, 91)])) (CTree.leaf (Node.win 33495 66816 340010386767137373950017 12089258214171685372821504)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 33494 66816 340010386802321746038848 12089258214171685372821504)) (CTree.leaf (Node.win 33494 66816 340010386837506118127680 12089258214171685372821504))) (CTree.node 1 (CTree.leaf (Node.win 33502 66816 340010386872690490346560 12089258214171685372821504)) (CTree.node 1 (CTree.leaf (Node.win 33494 66816 340010386907874862305344 12089258214171685372821504)) (CTree.leaf (Node.win 41646 66816 340268641360084082003008 12089258214171685372821504))))))))) (CTree.node 34 (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 33494 66816 340010386978243606483008 12089258214171685372821504)) (CTree.leaf (Node.win 33494 66816 340010387013427978571840 12089258214171685372821504))) (CTree.node 1 (CTree.leaf (Node.branch 15 [(0, 71), (1, 72), (2, 73), (3, 74), (4, 75), (5, 76), (6, 77), (7, 78), (10, 79), (11, 80), (12, 81), (13, 82), (14, 83), (16, 84), (17, 85)])) (CTree.leaf (Node.win 32983 768 522918563905 291370581360640)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 32982 768 37778931863480080273472 291370581360640)) (CTree.leaf (Node.win 32982 768 75557863726437241983040 291370581360640))) (CTree.node 1 (CTree.leaf (Node.win 32990 768 113336795589394403822656 291370581360640)) (CTree.leaf (Node.win 32982 768 151115727452351565402176 291370581360640))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 41134 768 189152913732333574720576 291370581360640)) (CTree.leaf (Node.win 32982 768 226673591178265888821312 291370581360640))) (CTree.node 1 (CTree.leaf (Node.win 32982 768 264452523041223050530880 291370581360640)) (CTree.leaf (Node.win 34006 768 377789319755994442502208 291370581360640)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 35030 768 415568286521848716333120 291370581360640)) (CTree.leaf (Node.win 37078 768 453349488199018072772672 291370581360640))) (CTree.node 1 (CTree.leaf (Node.win 41134 768 491384368635990868397120 291370581360640)) (CTree.node 1 (CTree.leaf (Node.win 49326 768 537169187426938009062464 291370581360640)) (CTree.leaf (Node.win 98519 768 604462909807837505916993 291370581360640))))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 172174 768 503555641055773555757190208 291370581360640)) (CTree.leaf (Node.win 35542 66816 340010423182962485891136 12089258214171685372821504))) (CTree.node 1 (CTree.leaf (Node.win 37590 66816 340012693032359052709952 12089258214171685372821504)) (CTree.leaf (Node.win 41646 66816 340268641641559058713664 12089258214171685372821504)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 49838 66816 348274528604733409758272 12089258214171685372821504)) (CTree.leaf (Node.win 33494 66816 340010387294902955282496 12089258214171685372821504))) (CTree.node 1 (CTree.leaf (Node.win 172686 66816 503253409601468032789023808 12089258214171685372821504)) (CTree.leaf (Node.win 107183 148800 340268641747112174980161 541605850756229476858724352))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 46762 340 340272101426419669827968 2207619485696)) (CTree.leaf (Node.win 42678 147784 340268642661905854369856 541605850737081481861562368))) (CTree.node 1 (CTree.leaf (Node.win 42670 336 340268642661905849289792 4406642737152)) (CTree.leaf (Node.win 173710 16736 503253409602347642091244608 7083549729811085656064)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 42670 320 340268642661905849289792 6605659701248)) (CTree.leaf (Node.branch 6 [(0, 99), (1, 100), (2, 101), (3, 102), (4, 103), (5, 104), (9, 105), (10, 106), (11, 107), (12, 108), (13, 109), (14, 110), (15, 111), (16, 112), (17, 113)]))) (CTree.node 1 (CTree.leaf (Node.win 87 384 6295617 7971459301376)) (CTree.node 1 (CTree.leaf (Node.win 86 384 1080037440 7971459301376)) (CTree.leaf (Node.win 86 384 2153779264 7971459301376)))))))) (CTree.node 17 (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 94 384 3227651136 7971459301376)) (CTree.leaf (Node.win 86 384 4301262912 7971459301376))) (CTree.node 1 (CTree.leaf (Node.win 8302 384 221360928890319703104 7971459301376)) (CTree.leaf (Node.win 1622 384 1477753297702976 7971459301376)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1110 384 1125910650556480 7971459301376)) (CTree.leaf (Node.win 2134 384 36028808836419648 7971459301376))) (CTree.node 1 (CTree.leaf (Node.win 4182 384 2305843022104891456 7971459301376)) (CTree.leaf (Node.win 8278 384 221360928898479558720 7971459301376))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 16470 384 7083549724319506501696 7971459301376)) (CTree.leaf (Node.win 34390 384 340010388244374195540032 7971459301376))) (CTree.node 1 (CTree.leaf (Node.win 65623 384 17186164801 7971459301376)) (CTree.leaf (Node.win 139342 384 502913362320614639446559808 7971459301376)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 46762 2388 340272101426419669827968 72069697262063616)) (CTree.leaf (Node.win 42678 151880 340268642661905854369856 541605854195855891286753280))) (CTree.node 1 (CTree.leaf (Node.win 50862 8512 348274529589895828245568 221360943186755715072)) (CTree.node 1 (CTree.leaf (Node.win 42670 16704 340268642661905849289792 7083549739706220544000)) (CTree.leaf (Node.branch 7 [(0, 119), (1, 120), (2, 121), (3, 122), (4, 123), (5, 124), (6, 125), (9, 126), (10, 127), (11, 128), (12, 129), (13, 130), (14, 131), (16, 132), (17, 133)]))))))) (CTree.node 8 (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 215 33024 7522488385 302231454920149968093184)) (CTree.leaf (Node.win 214 33024 41882226752 302231454920149968093184))) (CTree.node 1 (CTree.leaf (Node.win 214 33024 76241965120 302231454920149968093184)) (CTree.leaf (Node.win 222 33024 110601833536 302231454920149968093184)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 214 33024 144961441856 302231454920149968093184)) (CTree.leaf (Node.win 8366 33024 258254417204168789056 302231454920149968093184))) (CTree.node 1 (CTree.leaf (Node.win 214 33024 213680918592 302231454920149968093184)) (CTree.leaf (Node.win 1750 33024 1478060387864640 302231454920149968093184))))) (CTree.node 4 (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 1238 33024 1126251026714688 302231454920149968093184)) (CTree.leaf (Node.win 2262 33024 36029182498574400 302231454920149968093184))) (CTree.node 1 (CTree.leaf (Node.win 4310 33024 2305843429053042752 302231454920149968093184)) (CTree.leaf (Node.win 8366 33024 258254417479046696000 302231454920149968093184)))) (CTree.node 2 (CTree.node 1 (CTree.leaf (Node.win 16558 33024 8264141345503385390144 302231454920149968093184)) (CTree.leaf (Node.win 65751 33024 557278302273 302231454920149968093184))) (CTree.node 1 (CTree.leaf (Node.win 139406 33024 502913399214103352727604288 302231454920149968093184)) (CTree.node 1 (CTree.leaf (Node.win 46762 67925 340272101426419669827968 72075194820202507)) (CTree.leaf (Node.win 42670 147776 340268642661905849289792 541605850737096875023794176)))))))))

private lemma proofDAG_ok : checkDAG baseN 18 1 8 proofDAG 10 [] 0 = true := by
  decide +kernel

private lemma baseN_card : ∀ v < 18, (baseN.getD v []).toFinset.card ≤ 3 := by
  decide

end PEqualNP.Outside.L_lib_30872

theorem PEqualNP.Outside.L_lib_30872 :
    let N : List (List ℕ) := [[1, 11], [2, 12], [3, 4], [4, 5, 17], [5, 6, 17], [13, 14], [7, 8], [8, 15], [9, 10], [10, 16], [0, 1], [1, 2], [2, 3], [6, 7, 14], [6, 7], [8, 9], [0, 10], [13, 14]]
    ∀ M : List (List ℕ), M.length = 18 →
      (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
      ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 8 ∧
        (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
        (∀ i j : ℕ, p i ≠ q j)
    := by
  intro N M _ hM
  exact PEqualNP.Outside.L_lib_30872.checkDAG_sound (by omega) (by omega) hM 10 [] 0 (by simp) PEqualNP.Outside.L_lib_30872.proofDAG_ok
