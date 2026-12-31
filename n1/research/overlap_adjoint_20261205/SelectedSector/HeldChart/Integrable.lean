import HeldChart.Law

/-! Transfer absolute integrability back to the original moving domain. The equality of integrals can then be used for complex signed tests without relying on a default value. -/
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
theorem integrable (hS : MeasurableSet S) (w : E)
    (protection : ∀ z ∈ S, active coord s g (a u) (relative u U w) z)
    (f : (ι → ℝ) → ℂ) (r : S → ℂ)
    (eq : ∀ z : S, f (argument coord s u U a g z w) = r z) :
    IntegrableOn (fun y => originalJoinedDensity944 (A w)⁻¹ β y * f y)
      (moving coord s u U a g w '' S) ↔
    Integrable (fun z => originalJoinedDensity944 (A u)⁻¹ β z *
      clipped S (fun _ : Unit => fun x =>
        KernelJets.change A u β (argument coord s u U a g) (haar coord s u U a g)
          g (3*s.card) x w * r x) () z) := by
  classical
  rw [moving,integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS
    (fun x _ => (change_diff coord s _ _ _ hg x).hasFDerivAt.hasFDerivWithinAt)
    (change_inj coord s _ _ _ hg protection),← integrable_indicator_iff hS]
  apply iff_of_eq
  congr 1
  funext z
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz,change_det coord s _ _ _ hg z (protection z hz),
      abs_of_pos (Finset.prod_pos fun i _ => factor_pos coord _ _ z i),Complex.real_smul]
    simp only [clipped,dif_pos hz,← mul_assoc,← eq ⟨z,hz⟩]
    exact congrArg (fun c => c * f (argument coord s u U a g ⟨z,hz⟩ w))
      (pullback coord s u U a hg bound A β hp hb ⟨z,hz⟩ w).symm
  rw [indicator_of_notMem hz,clipped,dif_neg hz,mul_zero]

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.integrable
