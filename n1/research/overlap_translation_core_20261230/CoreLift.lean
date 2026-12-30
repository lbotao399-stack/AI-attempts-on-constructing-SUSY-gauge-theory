import CoreMonomial

/-!
# Wordwise convergence implies convergence in every polynomial graph
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

def WordZero (U : PoincareRep H) (z : ℕ → U.smooth) : Prop :=
  ∀ l, Tendsto (fun n => (monomial U l (z n) : H)) atTop (𝓝 0)

omit [CompleteSpace H] in
theorem lift_zero (U : PoincareRep H) (A : Module.End ℂ U.smooth)
    (h : A ∈ Algebra.adjoin ℂ (Set.range U.P))
    (z : ℕ → U.smooth) (e : WordZero U z) :
    WordZero U (fun n => A (z n)) := by
  induction h using Algebra.adjoin_induction generalizing z with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    intro l
    simpa only [monomial,List.map_append,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,mul_one,Module.End.mul_apply] using e (l ++ [i])
  | algebraMap c =>
    intro l
    change Tendsto (fun n => (monomial U l (c • z n) : H)) _ _
    simp only [map_smul,Submodule.coe_smul_of_tower]
    simpa only [smul_zero] using (e l).const_smul c
  | add x y _ _ hx hy =>
    intro l
    simp only [LinearMap.add_apply,map_add,Submodule.coe_add]
    simpa only [zero_add] using (hx z e l).add (hy z e l)
  | mul x y _ _ hx hy =>
    exact hx _ (hy z e)

#print axioms LocalCore.WordZero
#print axioms LocalCore.lift_zero
end LocalCore
