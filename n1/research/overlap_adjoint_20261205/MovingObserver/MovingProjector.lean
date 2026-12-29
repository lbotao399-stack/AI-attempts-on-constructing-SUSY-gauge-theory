import MovingBranch

/-! Read whole singular heights of the original massless operator on a
measurable gauge history. Use the same finite witness principle as
MeasurableProjection and SupportedHeight of mass_gap_u08_spectral_20261228.
Here the height is c, rather than its square. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

open XuGap.PositiveHistory XuGap.OriginalMeasure
open XuGap.ActualD01SpectralProjection XuGap.ActualD01NativeInverse
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU2GWAlgebra
variable {n : ℕ} [NeZero n] (U : Config n)

open scoped Matrix.L2OpNorm
open XuGap.ActualU1SourceWellDefinedU01 XuGap.ActualU1AdmittedPolarityU01
scoped instance opMeas (k : ℕ) : MeasurableSpace (Op k) := borel (Op k)
scoped instance opBorel (k : ℕ) : BorelSpace (Op k) := ⟨rfl⟩

def shifted (c : ℝ) := inverseEnergy U - ((c^2 : ℝ) : ℂ) • (1 : Op n)

theorem spectrum_shift (c : ℝ) :
    shifted U c = spec (energyFrame U) (fun i => energyEigen U i - c^2) := by
  have he : (fun i => energyEigen U i-c^2) =
      energyEigen U - (c^2) • (1 : Slot n → ℝ) := by funext i; simp
  rw [he,spec_sub,spec_smul,spec_one _ (energyFrame_unitary_right U),shifted,energy_spectral U]

theorem singular_test (c : ℝ) (hc : 0 ≤ c) :
    c ∈ heights U ↔ (shifted U c).det = 0 := by
  have hv := congrArg Matrix.det (energyFrame_unitary_right U)
  rw [Matrix.det_mul,Matrix.det_one] at hv
  rw [spectrum_shift,spec,Matrix.det_mul,Matrix.det_mul,mul_right_comm,
    hv,one_mul,Matrix.det_diagonal,Finset.prod_eq_zero_iff]
  simp only [heights,mem_image,mem_univ,true_and,Complex.ofReal_eq_zero,sub_eq_zero]
  exact exists_congr fun i => Real.sqrt_eq_iff_eq_sq (energy_eigen_nonnegative U i) hc

def Resolvent (H P R : Op n) : Prop :=
  P * H = 0 ∧ H * P = 0 ∧ H * R = 1-P ∧ R * H = 1-P

omit [NeZero n] in
theorem projector_unique {H P Q R S : Op n} (hp : Resolvent H P R) (hq : Resolvent H Q S) :
    P = Q := by
  have he : P * (1-Q) = 0 := by rw [← hq.2.2.1,← mul_assoc,hp.1,zero_mul]
  have hf : (1-P) * Q = 0 := by rw [← hp.2.2.2,mul_assoc,hq.2.1,mul_zero]
  rw [mul_sub,mul_one,sub_eq_zero] at he
  rw [sub_mul,one_mul,sub_eq_zero] at hf
  exact he.trans hf.symm

theorem projector_exists (c : ℝ) :
    ∃ R, Resolvent (shifted U c) (heightProjection U c) R := by
  let e := fun i => energyEigen U i - c^2
  let V := energyFrame U
  let a := fun i => if decide (energyEigen U i = c^2) then (1:ℝ) else 0
  let t := fun i => (e i)⁻¹
  have h1 : e*a = 0 := by
    funext i
    by_cases h : energyEigen U i = c^2 <;> simp [e,a,h]
  have h2 : e*t = 1-a := by
    funext i
    by_cases h : energyEigen U i = c^2
    · simp [e,a,t,h]
    · simp [e,a,t,h,mul_inv_cancel₀ (sub_ne_zero.mpr h)]
  refine ⟨spec V t,?_⟩
  rw [spectrum_shift]
  change Resolvent (spec V e) (spec V a) (spec V t)
  have h0 : spec V 0 = 0 := map_zero (specLinear V)
  have hV : star V * V = 1 := energyFrame_unitary_left U
  have hu : V * star V = 1 := energyFrame_unitary_right U
  unfold Resolvent
  simp only [spec_mul V hV,mul_comm a e,mul_comm t e,h1,h2,h0,spec_sub,
    spec_one V hu,and_self]

variable {Ω : Type*} [MeasurableSpace Ω] (g : Ω → Config n)

theorem measurable_original (hg : Measurable g) (β : ℝ)
    (ha : ∀ ω, gaugeDensity β (g ω) ≠ 0) : Measurable (fun ω => overlap (g ω)) := by
  let D := fun V : Config n =>
    (1/2:ℂ) • (1+chir*polarityExtension (wilsonH V))
  have hd : Continuous D := continuous_const.smul (continuous_const.add (continuous_const.mul
    (polarityExtension_continuous.comp wilsonH_continuous)))
  have he : (fun ω => overlap (g ω)) = D ∘ g := by
    funext ω
    unfold D
    rw [Function.comp_apply,polarityExtension_eq_actual β _ (actual_slack_admitted β _ (ha ω))]
    rfl
  rw [he]
  exact hd.measurable.comp hg

#print axioms XuGap.MovingObserver.spectrum_shift
#print axioms XuGap.MovingObserver.singular_test
#print axioms XuGap.MovingObserver.projector_unique
#print axioms XuGap.MovingObserver.projector_exists
#print axioms XuGap.MovingObserver.measurable_original

end XuGap.MovingObserver
