import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24465 :
  ∀ (n m : ℕ) (ask : ℕ → Bool),
    (∀ m', ask m' = PEqualNP.UniformTemplate.threeCol n m') →
    PEqualNP.UniformTemplate.threeCol n m = true →
    let proper := fun (n m c : ℕ) => (List.range n).all fun u => (List.range n).all fun v =>
      !(PEqualNP.UniformTemplate.adj m u v &&
        PEqualNP.UniformTemplate.dig 3 c (u + 1) == PEqualNP.UniformTemplate.dig 3 c (v + 1))
    let saturate := fun (n m : ℕ) => (List.range (n * (n - 1) / 2)).foldl
      (fun acc p => if ask (acc ||| (1 <<< p)) then acc ||| (1 <<< p) else acc) m
    let rep := fun (M v : ℕ) =>
      ((List.range (v + 1)).find? fun u => !PEqualNP.UniformTemplate.adj M u v).getD v
    let colOf := fun (M v : ℕ) => ((List.range (rep M v)).filter fun u => rep M u == u).length
    let extract := fun (n m : ℕ) =>
      (List.range n).foldl (fun c v => c + (colOf (saturate n m) v % 3) * 3 ^ v) 0
    proper n m (extract n m) = true := by
  decide +kernel
