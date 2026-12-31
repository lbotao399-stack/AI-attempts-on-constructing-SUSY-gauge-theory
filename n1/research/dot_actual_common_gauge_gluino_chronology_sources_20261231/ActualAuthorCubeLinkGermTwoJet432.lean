import ActualAuthorCubeLinkTwoJet432

/-! Local germ version: actual Gold stationary chart is smooth near
zero only, not asserted differentiable for every parameter. -/
noncomputable section
set_option autoImplicit false
namespace YM.CF.Cube
open YM Lattice Lat SU Filter
open scoped Matrix.Norms.L2Operator Topology
attribute [local instance] opCStarAlgebra

variable {n : Side}

theorem actualAuthorCubeLinkSecondGerm432
    (V : ℝ → RLink (More n) SU.E) (x : Site n) (i : Axis)
    (a₁ b₁ : ℝ → Op SU.F) (a₂ b₂ : Op SU.F)
    (h₀ : SU.fund (V 0 (node x,i)) = 1)
    (h₁ : SU.fund (V 0 (node x+step i,i)) = 1)
    (ha : ∀ᶠ t in 𝓝 (0:ℝ),
      HasDerivAt (fun t' => SU.fund (V t' (node x,i))) (a₁ t) t)
    (hb : ∀ᶠ t in 𝓝 (0:ℝ),
      HasDerivAt (fun t' => SU.fund (V t' (node x+step i,i))) (b₁ t) t)
    (haa : HasDerivAt a₁ a₂ 0) (hbb : HasDerivAt b₁ b₂ 0) :
    HasDerivAt (deriv (fun t => SU.fund (links (V t) (x,i))))
      (a₂ + b₂ + (2:ℕ) • (a₁ 0 * b₁ 0)) 0 := by
  have he : deriv (fun t => SU.fund (links (V t) (x,i))) =ᶠ[𝓝 (0:ℝ)]
      fun t => a₁ t * SU.fund (V t (node x+step i,i)) +
        SU.fund (V t (node x,i)) * b₁ t := by
    filter_upwards [ha,hb] with t ht hu
    simpa [links,SU.fund_mul] using (ht.mul hu).deriv
  have hd := (haa.mul hb.self_of_nhds).add (ha.self_of_nhds.mul hbb)
  have hh := hd.congr_of_eventuallyEq he
  simp only [h₀,h₁,mul_one,one_mul] at hh
  convert hh using 1 <;> abel

end YM.CF.Cube
#print axioms YM.CF.Cube.actualAuthorCubeLinkSecondGerm432
