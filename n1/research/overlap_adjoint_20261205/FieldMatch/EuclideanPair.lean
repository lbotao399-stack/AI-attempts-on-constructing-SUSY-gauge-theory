import PointClosed

/-!
# Vacuum evaluation with both point blocks on every positive-energy cut

Order the identical scalar fields in Euclidean time. The spatial argument
is the displacement in that order. At equal time either order gives the
same answer. The future spectrum removes the negative-energy extension.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

def euclidean_wave (x p : FourMomentum) : ℂ :=
  (Real.exp (-|x.1| * max p.1 0) : ℂ) * translationWave (0,x.2) p

theorem euclidean_bounded (x : FourMomentum) : BoundedSymbol (euclidean_wave x) := by
  apply BoundedSymbol.product _ (translationWave_bounded (0,x.2))
  refine ⟨by fun_prop,1,?_⟩
  intro p
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (abs_nonneg _)) (le_max_right _ _)

theorem euclidean_zero (x : FourMomentum) : euclidean_wave x 0 = 1 := by
  simp [euclidean_wave,translationWave,timePhase]

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {φ : V}

def euclidean_pair (C : MultipletChart Z F) (φ : V) (x : FourMomentum) (e : ℝ) :=
  ⟪(Z.fields.vacuum:H),
    C.full φ e (J.read (euclidean_wave x) (C.full φ e Z.fields.vacuum))⟫_ℂ

theorem euclidean_value (same : q.physical = Z.fields.susy)
    (C : MultipletChart Z F) (h : PointScalar F φ) (x : FourMomentum) {e : ℝ} (he : 0 ≤ e) :
    euclidean_pair C φ x e = (C.point φ Z.fields.vacuum Z.fields.vacuum)^2 := by
  rw [euclidean_pair,point_scalar_product (P := P) q same C h he (euclidean_bounded x),
    euclidean_zero,one_mul]

theorem euclidean_mean (same : q.physical = Z.fields.susy)
    (C : MultipletChart Z F) (h : PointScalar F φ)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → FourMomentum) (a : Ω → ℂ)
    (ha : ∀ᵐ w ∂μ, Tendsto (euclidean_pair C φ (x w)) atTop (𝓝 (a w))) :
    (∫ w, a w ∂μ) = (C.point φ Z.fields.vacuum Z.fields.vacuum)^2 := by
  have hz : a =ᵐ[μ] fun _ => (C.point φ Z.fields.vacuum Z.fields.vacuum)^2 := by
    filter_upwards [ha] with w hw
    apply tendsto_nhds_unique hw
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with e he
    exact (euclidean_value (P := P) q same C h (x w) he).symm
  rw [integral_congr_ae hz]
  simp

#print axioms XuGap.EnergyUnits.euclidean_bounded
#print axioms XuGap.EnergyUnits.euclidean_zero
#print axioms XuGap.EnergyUnits.euclidean_value
#print axioms XuGap.EnergyUnits.euclidean_mean
end EnergyUnits
end XuGap
