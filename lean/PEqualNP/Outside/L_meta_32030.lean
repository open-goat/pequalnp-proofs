import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_32030 : (∀ k r h : ℕ, k % 2 = 1 → k % 3 ≠ 0 → 0 < h → h ≤ k →
  let N := 2^k
  let X := Fin N
  let rot := fun (d x : ℕ) => ((x <<< (d % k)) ||| (x >>> (k-d % k))) % N
  let chi := fun (x : ℕ) => (List.range k).foldl (fun (acc i : ℕ) =>
    acc ||| ((xor (x.testBit i) (!(x.testBit ((i+1) % k)) && x.testBit ((i+2) % k))).toNat <<< i)) 0
  let run := fun (masks : ℕ → X) (col : Bool) (key name : ℕ) =>
    let gap : ℕ := if col then 2 else 1
    (List.range r).foldl (fun z j =>
      let mixed := z ^^^ rot gap z ^^^ rot (k-gap % k) z
      chi mixed ^^^ rot (if col then 3*(j+1)+1 else 2*j) key ^^^
        (masks (if col then r+j else j)).val) (rot (if col then 3 else 1) key ^^^ name)
  let bits := fun (len val : ℕ) => (List.range len).map (fun i => val.testBit i)
  let dim := 2*r*k+2*h+N*k
  let numOut := N*(3*k+1)+k+1
  ∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (out : Fin numOut → Fin (dim+C.size)),
    PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack dim C ∧
    C.output < dim+C.size ∧ C.size ≤ 1048576*(r+1)*(k+1)^3 * 2^(2*k-h) ∧
    ∀ (masks : ℕ → X) (a c : Fin (2^h)) (priority : X → X),
      let input := (List.range (2*r)).flatMap (fun j => bits k (masks j).val) ++
        bits h a.val ++ bits h c.val ++ (List.finRange N).flatMap (fun y => bits k (priority y).val)
      let best := fun (x : X) => (List.finRange N).foldl (fun acc y =>
        (List.finRange N).foldl (fun v w =>
          if run masks false w.val x.val >>> (k-h) = a.val ∧
            run masks true w.val y.val >>> (k-h) = c.val then
            min v (((priority y).val*N+y.val)*N+w.val) else v) acc) (N^3)
      let count := ((Finset.univ.filter (fun x : X => best x < N^3)).image
        (fun x => (best x / N) % N)).card
      let answer := (List.finRange N).flatMap (fun x => bits (3*k+1) (best x)) ++ bits (k+1) count
      ∀ j : Fin numOut, (C.wires input).getD (out j).val false = answer.getD j.val false) := by
  sorry
