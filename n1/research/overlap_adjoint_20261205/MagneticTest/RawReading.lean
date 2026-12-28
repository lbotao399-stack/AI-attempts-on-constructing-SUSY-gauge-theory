import RawOperators

/-!
# Ordered product with one gauge density on all configurations
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}
open XuGap.ActualFiniteSU2OverlapU01 (linkMeasure)
variable {S : MagneticScales} {b : Micro S}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance

set_option synthInstance.maxHeartbeats 200000
open scoped Classical
theorem raw_action (T : observables n) {v : Config n → State n} (h : StronglyMeasurable v) :
    StronglyMeasurable (fun U => T.val U (v U)) :=
  (show Continuous (fun p : (State n →L[ℂ] State n) × State n => p.1 p.2) from
    continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable ((raw_meas T).prodMk h)

def originalDensity (b : Micro S) (X Y : observables b.side) (U : Config b.side) :=
  (twistedGauge b.β U:ℂ) * ⟪plusKet b.side, X.val U (Y.val U (fineKet U))⟫_ℂ

variable (b : Micro S) (X Y : observables b.side)

theorem original_meas : StronglyMeasurable (originalDensity b X Y) :=
  (Complex.measurable_ofReal.comp (measurable_twisted b.β)).stronglyMeasurable.mul
    (stronglyMeasurable_const.inner (raw_action X (raw_action Y (ket_strong b.side))))

theorem original_point (U : Config b.side) :
    ‖originalDensity b X Y U‖ ≤ (Real.exp b.β)^(6*b.side^4)*(‖X.val U‖*‖Y.val U‖) := by
  obtain ⟨_,p,e⟩ := plus_choice b.side
  obtain ⟨_,q,h⟩ := fine_choice U
  rw [originalDensity,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (gauge_positive _ _),e,h]
  refine mul_le_mul (gauge_ceiling _ b.nonneg _) ?_ (norm_nonneg _) (by positivity)
  apply (norm_inner_le_norm _ _).trans
  rw [roster_norm,one_mul]
  apply ((X.val U).le_opNorm _).trans
  exact mul_le_mul_of_nonneg_left (((Y.val U).le_opNorm _).trans_eq
    (by rw [roster_norm,mul_one])) (norm_nonneg _)

theorem original_integrable : Integrable (originalDensity b X Y) (linkMeasure b.side) := by
  obtain ⟨C,hC,u⟩ := raw_bound X
  obtain ⟨D,_,v⟩ := raw_bound Y
  refine (integrable_const ((Real.exp b.β)^(6*b.side^4)*(C*D))).mono'
    (original_meas b X Y).aestronglyMeasurable ?_
  exact Eventually.of_forall fun U => (original_point b X Y U).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul (u U) (v U) (norm_nonneg _) hC) (by positivity))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.raw_action
#print axioms XuGap.MagneticGrid.original_meas
#print axioms XuGap.MagneticGrid.original_point
#print axioms XuGap.MagneticGrid.original_integrable
