import GoT.Lib.Energy

/-!
# Moving any polynomial of the translation generators to a single test
-/
noncomputable section
open scoped Convolution ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix Filter Topology MeasureTheory
open GoT GoT.Theory
namespace LocalCore
variable {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type} [Fintype ι]

open Band

theorem push (U : PoincareRep H) (A : Module.End ℂ U.smooth)
    (h : A ∈ Algebra.adjoin ℂ (Set.range U.P)) (f : Test) :
    ∃ g : Test, ∀ v : U.smooth, smear U f (A v) = smear U g v := by
  induction h using Algebra.adjoin_induction generalizing f with
  | mem x hx =>
    obtain ⟨μ,rfl⟩ := hx
    refine ⟨mom μ f,fun v => ?_⟩
    rw [← P_smear U μ f v (Energy.act U f v) rfl, Energy.P_act]
    rfl
  | algebraMap c =>
    refine ⟨c • f, fun v => ?_⟩
    change smear U f (c • (v : H)) = _
    rw [map_smul,smear_smul]
  | add x y _ _ hx hy =>
    obtain ⟨g,e⟩ := hx f
    obtain ⟨k,d⟩ := hy f
    refine ⟨g+k,fun v => ?_⟩
    rw [LinearMap.add_apply,Submodule.coe_add,map_add,e,d,smear_add]
  | mul x y _ _ hx hy =>
    obtain ⟨g,e⟩ := hx f
    obtain ⟨k,d⟩ := hy g
    refine ⟨k,fun v => ?_⟩
    rw [Module.End.mul_apply,e,d]

#print axioms LocalCore.push
end LocalCore
