import HeldChart.Density
import KernelJets.Reading

/-! The signed integral on the moving region is the returned integral on the original Gaussian slice. The test can include hard held decisions and need only agree on that slice. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

variable {J ι : Type} [Fintype J] [Fintype ι] (coord : J × Fin 3 ≃ ι)

variable [DecidableEq J] {E : Type}
    (s : Finset J) (u : E) (U : E → J → SU2) (a : E → J → Fin 3 → ℝ) {g : ℝ}
    {S : Set (ι → ℝ)}

variable (hg : 0 < g) (bound : domain coord s u a g S)

open MagneticGrid GroupedPaths
variable [DecidableEq ι] (A : E → Matrix ι ι ℝ) (β : ℂ) (hp : (A u).PosDef) (hb : 0 < β.re)

include hg bound hp hb in
theorem integral (hS : MeasurableSet S) (w : E)
    (protection : ∀ z ∈ S, active coord s g (a u) (relative u U w) z)
    (f : (ι → ℝ) → ℂ) (r : S → ℂ)
    (eq : ∀ z : S, f (argument coord s u U a g z w) = r z) :
    (∫ y in moving coord s u U a g w '' S, originalJoinedDensity944 (A w)⁻¹ β y * f y) =
    ∫ z, originalJoinedDensity944 (A u)⁻¹ β z *
      clipped S (fun _ : Unit => fun x =>
        KernelJets.change A u β (argument coord s u U a g) (haar coord s u U a g)
          g (3*s.card) x w * r x) () z := by
  classical
  rw [moving,change_integral coord s _ _ _ hg protection hS]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_forall_compl_eq_zero (s := S) ?_)
  · apply setIntegral_congr_fun hS
    intro z hz
    simp only [clipped,dif_pos hz,← mul_assoc,← eq ⟨z,hz⟩]
    exact congrArg (fun c => c * f (argument coord s u U a g ⟨z,hz⟩ w))
      (pullback coord s u U a hg bound A β hp hb ⟨z,hz⟩ w).symm
  intro z hz
  rw [clipped,dif_neg hz,mul_zero]

include hg bound hp hb in
theorem common [NormedAddCommGroup E] (hc : ∀ i, ContinuousAt (fun w => U w i) u)
    (hS : MeasurableSet S) :
    ∀ᶠ w in 𝓝 u, ∀ f : (ι → ℝ) → ℂ,
    (∫ y in moving coord s u U a g w '' S, originalJoinedDensity944 (A w)⁻¹ β y * f y) =
    ∫ z, originalJoinedDensity944 (A u)⁻¹ β z *
      clipped S (fun _ : Unit => fun x =>
        KernelJets.change A u β (argument coord s u U a g) (haar coord s u U a g)
          g (3*s.card) x w * f (argument coord s u U a g x w)) () z := by
  filter_upwards [simultaneous coord s u U a g hc bound] with w hw f
  exact integral coord s u U a hg bound A β hp hb hS w hw f _ (fun _ => rfl)

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.integral
#print axioms XuGap.HeldChart.common
