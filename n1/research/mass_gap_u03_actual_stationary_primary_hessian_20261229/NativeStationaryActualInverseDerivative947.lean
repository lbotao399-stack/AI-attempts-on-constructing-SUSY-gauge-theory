import XuGap.NativeStationaryInverseJets947
import Mathlib.Analysis.Calculus.Deriv.Mul
namespace XuGap.NativeStationaryActualInverseDerivative947
noncomputable section
open Filter Topology
open XuGap.NativeStationaryInverseJets947
variable {R:Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- First mark is the actual derivative of the original inverse
identity in a same local real link chart. -/
theorem actual_inverse_deriv (A B:ℝ→R) (t:ℝ) (A₁ B₁:R)
    (hAB:∀ᶠ u in 𝓝 t,A u*B u=1)
    (hBA:B t*A t=1)
    (hA:HasDerivAt A A₁ t) (hB:HasDerivAt B B₁ t):
    B₁= -(B t*A₁*B t):=by
  have hProd:HasDerivAt (fun u=>A u*B u) (A₁*B t+A t*B₁) t:=hA.mul hB
  have hConst:HasDerivAt (fun u=>A u*B u) 0 t:=
    (hasDerivAt_const t (1:R)).congr_of_eventuallyEq hAB
  have hj:A t*B₁+A₁*B t=0:=by rw [add_comm];exact hProd.unique hConst
  exact inverse_first_jet _ _ _ _ hBA hj

/-- Same two independently marked actual derivative paths.
hInner is the literal first differentiated identity along the
outer source path (not just at its center). Differentiating it
generates the two orderings in the second inverse formula. -/
theorem actual_inverse_mixed_deriv (A B A₁ B₁:ℝ→R) (t:ℝ)
    (A₂ B₂ A₁₂ B₁₂:R)
    (hAB:∀ᶠ u in 𝓝 t,A u*B u=1) (hBA:B t*A t=1)
    (hInner:∀ᶠ u in 𝓝 t,A u*B₁ u+A₁ u*B u=0)
    (hA:HasDerivAt A A₂ t) (hB:HasDerivAt B B₂ t)
    (hA₁:HasDerivAt A₁ A₁₂ t) (hB₁:HasDerivAt B₁ B₁₂ t):
    B₁₂=B t*A₁ t*B t*A₂*B t+B t*A₂*B t*A₁ t*B t-B t*A₁₂*B t:=by
  have h1:A t*B₁ t+A₁ t*B t=0:=hInner.self_of_nhds
  have hprod:=hA.mul hB
  have hconst:HasDerivAt (fun u=>A u*B u) 0 t:=(hasDerivAt_const t (1:R)).congr_of_eventuallyEq hAB
  have h2:A t*B₂+A₂*B t=0:=by rw [add_comm];exact hprod.unique hconst
  have hD:= (hA.mul hB₁).add (hA₁.mul hB)
  have hD0:HasDerivAt (fun u=>A u*B₁ u+A₁ u*B u) 0 t:=
    (hasDerivAt_const t (0:R)).congr_of_eventuallyEq hInner
  have h3:A t*B₁₂+A₁ t*B₂+A₂*B₁ t+A₁₂*B t=0:=by
    have h:=hD.unique hD0
    simpa only [add_assoc,add_left_comm,add_comm] using h
  exact inverse_second_jet _ _ _ _ _ _ _ _ hBA h1 h2 h3

end
end XuGap.NativeStationaryActualInverseDerivative947
#print axioms XuGap.NativeStationaryActualInverseDerivative947.actual_inverse_deriv
#print axioms XuGap.NativeStationaryActualInverseDerivative947.actual_inverse_mixed_deriv
