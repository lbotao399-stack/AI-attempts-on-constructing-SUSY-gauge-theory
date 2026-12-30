import PairObserver.Record

/-! Aggregate displacement outside the unobserved low residual, including a tag-dependent event. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix
open scoped Matrix.L2OpNorm InnerProductSpace
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GWAlgebra
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
variable {n : ℕ} [NeZero n] {β m : ℝ} {U : Config n}
open XuGap.PositiveHistory XuGap.OriginalMeasure
open MeasureTheory Finset Filter
variable {L μ γ : Type} [Fintype L] [DecidableEq L] [Fintype μ] [Fintype γ] [DecidableEq γ]

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {p v χ : Ω → Finset L → ℝ} {w : Ω → Finset L → μ → ℝ}
  {R s u' V' z : ℝ} {b : Bool} (links : Ω → Config n)


theorem view_law (hm : 0 < m)
    (hp : ∀ᵐ ω ∂ν, ∀ I, 0 ≤ p ω I)
    (hw : ∀ᵐ ω ∂ν, 0 ≤ extras b (w ω))
    (hv : AEStronglyMeasurable (fun ω => sumSq b (p ω) (v ω)) ν)
    (hi : ∀ j, Integrable (fun ω => total (p ω) j) ν)
    (hj : Integrable (fun ω => extras b (w ω)) ν)
    (h : ∀ᵐ ω ∂ν, sumSq b (p ω) (v ω) = 0 ∨
      Nonempty (Reading γ β (links ω) b (p ω) (v ω) (w ω) m R s u' V' z))
    (hc : Integrable (fun ω => sumSq b (p ω) (χ ω)) ν)
    (hd : AEStronglyMeasurable (fun ω => sumMix b (p ω) (χ ω) (v ω)) ν) :
    let A := 12*s^2 * pay 1 z u' V' (m * (∫ ω, total (p ω) b ∂ν))
      (Fintype.card L * (∫ ω, total (p ω) (!b) ∂ν)) (∫ ω, extras b (w ω) ∂ν)
    Integrable (fun ω => sumSq b (p ω) (v ω)) ν ∧
    m * (∫ ω, sumSq b (p ω) (v ω) ∂ν) ≤ A ∧
    Integrable (fun ω => sumMix b (p ω) (χ ω) (v ω)) ν ∧
    m * (∫ ω, sumMix b (p ω) (χ ω) (v ω) ∂ν)^2 ≤
      (∫ ω, sumSq b (p ω) (χ ω) ∂ν) * A := by
  obtain ⟨a,c⟩ := moments (a:=1) (z:=z) (s:=s) (u:=u') (V:=V') b hp hv hi hj hm (by
    filter_upwards [hp,hw,h] with ω e r d
    exact Reading.or_zero e r hm d)
  obtain ⟨i,k⟩ := marked_estimate b hp hc hd a
  refine ⟨a,c,i,(mul_le_mul_of_nonneg_left k hm.le).trans ?_⟩
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left c
  exact integral_nonneg_of_ae (hp.mono fun _ u =>
    sum_nonneg fun i _ => mul_nonneg (u i) (sq_nonneg _))

#print axioms PairObserver.view_law

end PairObserver
end
