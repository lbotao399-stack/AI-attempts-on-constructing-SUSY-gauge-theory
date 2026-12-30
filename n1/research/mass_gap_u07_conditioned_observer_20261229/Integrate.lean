import PairObserver.NativeCost
import PairObserver.Events

/-! Integrate on the original law, allowing all matrices, sectors, thresholds and observations to vary measurably by draw. -/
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
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  {L : Type} [Fintype L] [DecidableEq L] {s u V R : ℝ}
  {p v : Ω → Finset L → ℝ} (links : Ω → Config n)

theorem integrated_joint (b : Bool) (hm : 0 < m) (hu : 0 ≤ u)
    (hv : AEStronglyMeasurable (fun ω => sumSq b (p ω) (v ω)) ν)
    (hi : ∀ j, Integrable (fun ω => total (p ω) j) ν)
    (h : ∀ᵐ ω ∂ν, gaugeDensity β (links ω) ≠ 0 ∧
      ∃ (C : Catalog (centered (links ω) m) (p ω) m R)
        (T : (I : Finset L) → Matrix (↥I × Fin 2) (Slot n) ℂ)
        (x y : vec (Slot n)),
        ‖x‖*‖y‖ ≤ s ∧
        (∀ I, 0 < p ω I → u*‖T I‖ + hs ((C.U I-T I)*centered (links ω) m) ≤ V) ∧
        (∀ I ∈ classOfSize L b, 0 < p ω I → |v ω I| ≤
          weightedVariation (native (links ω)) (C.cell I) x y (clipped u (level (links ω))))) :
    Integrable (fun ω => sumSq b (p ω) (v ω)) ν ∧
    m * (∫ ω, sumSq b (p ω) (v ω) ∂ν) ≤ 8 * s^2 *
      (u^2 * (m*(∫ ω, total (p ω) b ∂ν)) +
        2*V^2 * (Fintype.card L*(∫ ω, total (p ω) (!b) ∂ν))) := by
  obtain ⟨j,k⟩ := integral_pay (8*s^2) 1 0 u V ((hi b).const_mul m)
    ((hi (!b)).const_mul (Fintype.card L : ℝ)) (integrable_zero Ω ℝ ν)
  simp only [pay,one_pow,one_mul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,zero_mul,add_zero] at j k
  have w : ∀ᵐ ω ∂ν, 0 ≤ m * sumSq b (p ω) (v ω) ∧
      m * sumSq b (p ω) (v ω) ≤ 8*s^2 *
        (u^2*(m*total (p ω) b) + 2*V^2*(Fintype.card L*total (p ω) (!b))) := by
    filter_upwards [h] with ω d
    obtain ⟨ha,C,T,x,y,g,l,r⟩ := d
    exact ⟨mul_nonneg hm.le (sum_nonneg fun I _ =>
        mul_nonneg (C.pos I) (sq_nonneg _)),C.native_joint ha T hu l x y g b _ r⟩
  have e : Integrable (fun ω => m * sumSq b (p ω) (v ω)) ν := by
    refine j.mono' (aestronglyMeasurable_const.mul hv) ?_
    exact w.mono fun ω i => (Real.norm_of_nonneg i.1).trans_le i.2
  have t := (integral_mono_ae e j (w.mono fun _ i => i.2)).trans_eq k
  rw [integral_const_mul,integral_const_mul,integral_const_mul] at t
  refine ⟨?_,t⟩
  simpa only [← mul_assoc,inv_mul_cancel₀ hm.ne',one_mul] using e.const_mul m⁻¹

#print axioms PairObserver.integrated_joint

end PairObserver
end
