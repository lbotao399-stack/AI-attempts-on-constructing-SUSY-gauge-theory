import SpinDensity
import LocalBounds.Kinematics

/-! # A common neighborhood carrying a sharp spectral band -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}

set_option maxHeartbeats 400000
open Metric Compose Matrix UniformGradient
open scoped MatrixGroups ContDiff
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
open scoped Pointwise
variable {J : JointSpectrum H} {d e : ℝ} {x y : H}
    {T : SL2 → H ≃ₗᵢ[ℂ] H} {f : SpinGrid → ℝ} {c : ℝ → SL2}



open Spectral
theorem spin_enlarge (h : d < e) :
    ∀ᶠ g in 𝓝 (1:SL2), ∀ p : Four, ‖p.2‖ ≤ p.1 → p.1 ≤ d →
      (dualAction (spinTest g) p).1 ≤ e := by
  have k := (isCompact_Icc (a := (0:ℝ)) (b := d)).prod
    (isCompact_closedBall (0:Spatial) d)
  have c : ∀ᶠ g in 𝓝 (1:SL2), ∀ p ∈ Icc (0:ℝ) d ×ˢ closedBall (0:Spatial) d,
      (dualAction (spinTest g) p).1 < e := by
    apply k.eventually_forall_of_forall_eventually
    intro p hp
    exact continuous_spin_dual.fst.continuousAt.eventually
      (gt_mem_nhds (by change (dualAction (spinTest 1) p).1 < e; rw [spin_dual_one]; exact hp.1.2.trans_lt h))
  filter_upwards [c] with g hg p hf hd
  exact (hg p ⟨⟨(norm_nonneg _).trans hf,hd⟩,by
    rw [mem_closedBall,dist_zero_right]; exact hf.trans hd⟩).le

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} (A : Model H ν)

omit [CompleteSpace H] in
theorem spin_projected {s : Set Four} (hs : MeasurableSet s) (v : H)
    (h : ∀ᵐ p ∂A.μ v, p ∈ s) : A.proj s v = v := by
  classical
  have hz : A.proj sᶜ v = 0 := by
    have hm : A.μ v sᶜ = 0 := ae_iff.mp h
    have ht := A.mass_real v hs.compl
    rw [measureReal_def,hm,ENNReal.toReal_zero] at ht
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ht)
  have split : A.proj s v + A.proj sᶜ v = v := by
    apply A.W.injective
    rw [map_add]
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (A.W (A.proj s v)) (A.W (A.proj sᶜ v)),
      A.proj_apply hs v,A.proj_apply hs.compl v] with a ha hb hc
    rw [ha,Pi.add_apply,hb,hc]
    by_cases h : A.k a ∈ s <;> simp [h]
  rwa [hz,add_zero] at split

omit [CompleteSpace H] in
theorem spin_on_band (D : Boosts A) (h : d < e) (v : H) :
    ∀ᶠ g in 𝓝 (1:SL2),
      A.proj (dualAction (spinTest g) ⁻¹' Spectral.low e) (A.P d v) = A.P d v := by
  filter_upwards [spin_enlarge h] with g hg
  have hd : MeasurableSet (Spectral.low d) := measurableSet_le measurable_fst measurable_const
  have he : MeasurableSet (Spectral.low e) := measurableSet_le measurable_fst measurable_const
  apply spin_projected A (he.preimage (dual_action_continuous _).measurable)
  filter_upwards [A.support_ae (A.P d v),A.support_cut hd v] with p hp hpd
  exact hg p (D.future p hp) hpd

#print axioms XuGap.EnergyUnits.spin_enlarge
#print axioms XuGap.EnergyUnits.spin_projected
#print axioms XuGap.EnergyUnits.spin_on_band

end EnergyUnits
end XuGap
