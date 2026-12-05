import PEqualNP.Defs

set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem PEqualNP.Outside.L_lib_24757 :
  ∀ (r a : ℕ) (A : List PEqualNP.UniformTemplate.Rule) (idx : Fin a → ℕ) (f : (Fin a → Bool) → Bool), A ≠ [] →
    (∀ j : Fin a, 1 ≤ idx j ∧ idx j ≤ A.length) →
    ∃ Bk : List PEqualNP.UniformTemplate.Rule, Bk ≠ [] ∧ Bk.length ≤ (2 * a + 1) * 2 ^ a + 2 ∧
      (∀ o : Bool, PEqualNP.UniformTemplate.wfAux r (A ++ Bk).length o A.length Bk = true) ∧
      ∀ (n m : ℕ) (prv : List ℕ) (t : ℕ), t < n ^ r →
        Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ Bk) prv) (A ++ Bk).length) t =
          f (fun j => Nat.testBit (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ Bk) prv) (idx j)) t) := by
  decide +kernel
