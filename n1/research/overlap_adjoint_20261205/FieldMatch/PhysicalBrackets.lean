import PhysicalFrame
import LocalBounds.BarePair

/-!
# The physical momentum and dotted brackets of a null ray

The lower-index Pauli convention determines every sign in the real
direction. The dotted action includes the same descent phase on both
presentations of the cut.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5700

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z₀ : ContinuumSector J L ι} {s : Sector J.resolution.smooth} {m : Motion s}
    {g : Generators m} {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {e : ℝ}

omit [CompleteSpace H] in
theorem ray_component (J : JointSpectrum H) (z : Z) (e : ℝ) :
    (∑ i, components (bar z) i • polar_moment J i (components z) e) =
      ∑ i, (direction z i : ℂ) • J.axisMoment i e := by
  simp only [direction,ray_real,Fin.sum_univ_two,Fin.sum_univ_four]
  simp [ray,symbol,UniformGradient.axis,EuclideanSpace.single_apply,
    polar_moment,spinEval,components,JointSpectrum.pauli,pauliEntry]
  module

omit [CompleteSpace H] in
theorem translation_sum {ι₀ : Type} [Fintype ι₀] (a : ι₀ → ℂ) (R : ι₀ → Op H) (x : Op H) :
    (∑ i, a i • bandTranslate (R i) x) = bandTranslate (∑ i, a i • R i) x := by
  change (∑ i, a i • (Complex.I • (R i * x - x * R i))) =
    Complex.I • ((∑ i, a i • R i) * x - x * (∑ i, a i • R i))
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
    ← Finset.sum_sub_distrib,Finset.smul_sum,smul_sub]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_comm (a i) Complex.I,smul_comm (a i) Complex.I]

theorem bare_moment (same : q.physical = Z₀.fields.susy)
    (he : 0 < e) (z : Z) (x : Op H) :
    (∑ i, components (bar z) i • bandTranslate (polar_moment J i (components z) e) x) =
      bareP g he.le z x := by
  rw [translation_sum _ (fun i => polar_moment J i (components z) e),ray_component,← translation_sum]
  change _ = ∑ i, rayWeights z i • (s.right he.le (g.π i) * x - x * s.right he.le (g.π i))
  apply Finset.sum_congr rfl
  intro i _
  rw [← generator_eq (P := P) q same he i,Generators.omega,dif_pos he,rayWeights,mul_smul]
  rfl

theorem same_bar_cut (same : q.physical = Z₀.fields.susy) (he : 0 ≤ e) (i : Fin 2) :
    q.physical.cutBar q.cut he i = Z₀.fields.susy.bandBar Z₀.energy i e := by
  rw [Superalgebra.bandBar,dif_pos he]
  apply ContinuousLinearMap.ext
  intro v
  change (q.physical.bar i (s.cut.core he v) : H) =
    (Z₀.fields.susy.bar i (Z₀.energy.core he v) : H)
  rw [shared_cut (P := P) q same he,same]
  rfl

theorem bare_dotted (same : q.physical = Z₀.fields.susy)
    (he : 0 ≤ e) (z : Z) (x : Op H) :
    bandAct (Z₀.spinBandBar e (conj (components (perp z)))) false x =
      bareQ q he z x := by
  change _ = ∑ i, dottedWeights z i •
    (q.physical.cutBar q.cut he i * x - x * q.physical.cutBar q.cut he i)
  rw [ContinuumSector.spinBandBar,starRingEnd_self_apply,bandAct_spin,Fin.sum_univ_two]
  simp only [dottedWeights,same_bar_cut (P := P) q same he,mul_smul]
  rfl

#print axioms XuGap.EnergyUnits.ray_component
#print axioms XuGap.EnergyUnits.translation_sum
#print axioms XuGap.EnergyUnits.bare_moment
#print axioms XuGap.EnergyUnits.same_bar_cut
#print axioms XuGap.EnergyUnits.bare_dotted
end EnergyUnits
end XuGap
