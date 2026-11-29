import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74971_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
def ckt : Circuit := ⟨[⟨GateOp.or, [4, 5]⟩], 10⟩
lemma fan : FanInTwo ckt := by
  intro g hg
  simp only [ckt, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl <;> simp
lemma rb : ReadsBack 10 ckt := by
  unfold ReadsBack gateAt
  decide +kernel
lemma sz : ckt.size ≤ 4 := by
  decide +kernel
set_option maxRecDepth 100000 in
lemma rep : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32539681 (5 * i.val + j.val)) ckt := by
  unfold PEqualNP.Represents.Represents
  decide +kernel
end PEqualNP.Outside.L_meta_74971_aux

theorem PEqualNP.Outside.L_meta_74971 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 4 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32539681 (5 * i.val + j.val)) C) :=
  ⟨PEqualNP.Outside.L_meta_74971_aux.ckt, PEqualNP.Outside.L_meta_74971_aux.fan, PEqualNP.Outside.L_meta_74971_aux.rb, PEqualNP.Outside.L_meta_74971_aux.sz, PEqualNP.Outside.L_meta_74971_aux.rep⟩
