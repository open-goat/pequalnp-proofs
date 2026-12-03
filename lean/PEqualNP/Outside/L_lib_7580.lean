import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7580 :
let parallel := fun (r s : Fin 3 → Fin 3 → Bool) (a b : Fin 3) => r a b && s a b;
∀ (r s : (Fin 3 → Fin 3 → Bool)) (a b : (Fin 3)), parallel r s a b = parallel s r a b := by
  intro parallel r s a b
  exact Bool.and_comm (r a b) (s a b)
