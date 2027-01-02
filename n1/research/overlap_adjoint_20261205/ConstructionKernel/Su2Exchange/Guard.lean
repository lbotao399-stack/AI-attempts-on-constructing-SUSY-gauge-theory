import Su2Exchange.Filling
import Su2Exchange.Surgery
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Four real coordinates with the original fundamental operator norm. The first two entries are the real and imaginary parts of the top left entry. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


abbrev Four := EuclideanSpace ℝ (Fin 4)

def leftPart (x : Four) : ℂ := ⟨x 0,x 1⟩
def rightPart (x : Four) : ℂ := ⟨x 2,x 3⟩

def pack (x : Four) : Mat2 :=
  !![leftPart x, rightPart x; -star (rightPart x), star (leftPart x)]

def unpack (A : Mat2) : Four :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm ![(A 0 0).re,(A 0 0).im,(A 0 1).re,(A 0 1).im]

theorem unpack_pack (x : Four) : unpack (pack x) = x := by
  apply PiLp.ext
  intro j
  fin_cases j <;> rfl

theorem pack_fundamental (u : SU2) : pack (unpack (fundamental u)) = fundamental u :=
  (fundamental_form u).symm

theorem four_sq (x : Four) :
    ‖x‖^2 = (x 0)^2 + (x 1)^2 + (x 2)^2 + (x 3)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Fin.sum_univ_four,Real.norm_eq_abs,sq_abs]

theorem det_pack (x : Four) : (pack x).det = ((‖x‖^2:ℝ):ℂ) := by
  rw [Matrix.det_fin_two,four_sq]
  apply Complex.ext <;>
    simp [pack,leftPart,rightPart,Complex.mul_re,Complex.mul_im,pow_two] <;> ring

theorem pack_star (x : Four) : star (pack x) = Matrix.adjugate (pack x) := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pack,Matrix.star_apply]

theorem pack_norm (x : Four) : ‖pack x‖ = ‖x‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (pack x)
  change ‖star (pack x)*pack x‖ = _ at h
  rw [pack_star,Matrix.adjugate_mul,det_pack,norm_smul,norm_one,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h
  nlinarith [norm_nonneg (pack x),norm_nonneg x]

def toMatrix : Four →ₗ[ℝ] Mat2 where
  toFun := pack
  map_add' := by
    intro x y
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [pack,leftPart,rightPart,add_comm]
  map_smul' := by
    intro r x
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [pack,leftPart,rightPart,Complex.real_smul]

theorem dist_pack (x y : Four) : ‖pack x - pack y‖ = ‖x-y‖ := by
  change ‖toMatrix x - toMatrix y‖ = _
  rw [← map_sub]
  exact pack_norm _

end XuGap.Su2Construction.Exchange
end

/-! The direction of a nonzero four-vector in the original fundamental SU(2) matrices. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def atGroup (a : Four) (h : ‖a‖ = 1) : SU2 := by
  have hd : (pack a).det = 1 := by rw [det_pack,h,one_pow,Complex.ofReal_one]
  exact ⟨⟨pack a,Matrix.mem_unitaryGroup_iff'.mpr (by
    rw [pack_star,Matrix.adjugate_mul,hd,one_smul])⟩,hd⟩

def asFour (a : SU2) : Four := unpack (fundamental a)

theorem asFour_norm (a : SU2) : ‖asFour a‖ = 1 := by
  rw [← pack_norm,asFour,pack_fundamental,fund_norm_one]

theorem asFour_matrix (a : SU2) : pack (asFour a) = fundamental a := pack_fundamental a

theorem asFour_inj : Function.Injective asFour := by
  intro a b h
  have hp := congrArg pack h
  rw [asFour_matrix,asFour_matrix] at hp
  exact Subtype.ext (Subtype.ext hp)

def radial (x : Four) := ‖x‖⁻¹ • x

theorem radial_norm {x : Four} (h : x ≠ 0) : ‖radial x‖ = 1 := by
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)

def direction (x : Four) : SU2 :=
  if h : x = 0 then 1 else atGroup (radial x) (radial_norm h)

theorem read_direction {x : Four} (hx : x ≠ 0) : asFour (direction x) = radial x := by
  rw [asFour,direction,dif_neg hx]
  exact unpack_pack _

theorem pack_direction {x : Four} (hx : x ≠ 0) :
    fundamental (direction x) = ‖x‖⁻¹ • pack x := by
  rw [← asFour_matrix,read_direction hx]
  exact toMatrix.map_smul _ _

theorem direction_vector (x : Four) : ‖x‖ • asFour (direction x) = x := by
  by_cases h : x = 0
  · simp [h]
  rw [read_direction h,radial,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

theorem direction_scaled (u : SU2) {r : ℝ} (hr : 0 < r) : direction (r • asFour u) = u := by
  have h : ‖r • asFour u‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,asFour_norm,mul_one]
  apply asFour_inj
  rw [read_direction (norm_ne_zero_iff.mp (by rw [h]; exact hr.ne')),radial,h,
    smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

theorem asFour_continuous : Continuous asFour := by
  have hi : Isometry pack := isometry_iff_dist_eq.mpr fun x y => by
    rw [dist_eq_norm_sub,dist_eq_norm_sub,dist_pack]
  apply hi.isEmbedding.isInducing.continuous_iff.mpr
  change Continuous (fun u => pack (asFour u))
  simp_rw [asFour_matrix]
  exact ActualU1GaugeContinuityU01.fundamental_continuous

theorem cont_dir {x : Four} (h : x ≠ 0) : ContinuousAt direction x := by
  have h₁ : ContinuousAt (fun y => ‖y‖⁻¹ • y) x :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id
  have h₂ : ContinuousAt (fun y => fundamental (direction y)) x := by
    apply (toMatrix.continuous_of_finiteDimensional.continuousAt.comp h₁).congr
    filter_upwards [isOpen_ne.mem_nhds h] with y hy
    exact (toMatrix.map_smul _ _).trans (pack_direction hy).symm
  apply Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
  apply Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
  exact h₂

end XuGap.Su2Construction.Exchange
end

/-! Every rotationally invariant, atomless-at-zero radial probability pushes forward to the prescribed normalized Haar measure. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


theorem measurable_direction : Measurable direction := by
  apply measurable_of_measurable_on_compl_singleton 0
  refine Continuous.measurable (continuous_iff_continuousAt.mpr ?_)
  intro x
  exact (cont_dir x.property).comp continuous_subtype_val.continuousAt

def fromMatrix : Mat2 →ₗ[ℝ] Four where
  toFun := unpack
  map_add' := by
    intro x y
    apply PiLp.ext
    intro j
    fin_cases j <;> rfl
  map_smul' := by
    intro r x
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [unpack,Complex.real_smul]

def leftTurn (u : SU2) : Four →ₗ[ℝ] Four :=
  fromMatrix.comp ((LinearMap.mulLeft ℝ (fundamental u)).comp toMatrix)

theorem left_unit (u v : SU2) :
    leftTurn u (asFour v) = asFour (u*v) := by
  change unpack (fundamental u * pack (asFour v)) = _
  rw [asFour_matrix]
  rfl

theorem left_turn (u : SU2) (x : Four) :
    leftTurn u x = ‖x‖ • asFour (u * direction x) :=
  calc
  _ = leftTurn u (‖x‖ • asFour (direction x)) := by rw [direction_vector]
  _ = _ := by rw [map_smul,left_unit]

def linearTurn (u : SU2) : Four →ₗᵢ[ℝ] Four where
  toLinearMap := leftTurn u
  norm_map' x := by
    rw [left_turn,norm_smul,Real.norm_eq_abs,abs_norm,asFour_norm,mul_one]

def fourRotation (u : SU2) : Four ≃ₗᵢ[ℝ] Four :=
  LinearIsometryEquiv.ofSurjective (linearTurn u)
    (LinearMap.surjective_of_injective (f:=(linearTurn u).toLinearMap) (linearTurn u).injective)

theorem rotated (u : SU2) {x : Four} (h : x ≠ 0) :
    direction (fourRotation u x) = u * direction x := by
  change direction (leftTurn u x) = _
  rw [left_turn]
  exact direction_scaled _ (norm_pos_iff.mpr h)

theorem haar_direction {μ : Measure Four} [IsProbabilityMeasure μ] (hn : μ {0} = 0)
    (h : ∀ u, MeasurePreserving (fourRotation u) μ μ) :
    MeasurePreserving direction μ gaugeHaar := by
  refine ⟨measurable_direction,?_⟩
  haveI : IsProbabilityMeasure (μ.map direction) :=
    ⟨by rw [Measure.map_apply measurable_direction MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  haveI : Measure.IsMulLeftInvariant (μ.map direction) := by
    constructor
    intro u
    rw [Measure.map_map (show Measurable (fun x : SU2 => u * x) from measurable_const.mul measurable_id) measurable_direction]
    calc
      _ = μ.map (direction ∘ fourRotation u) := by
        apply Measure.map_congr
        have hne : ∀ᵐ x ∂μ, x ≠ (0:Four) := by
          rw [ae_iff]
          simpa using hn
        filter_upwards [hne] with x hx
        exact (rotated u hx).symm
      _ = _ := by rw [← Measure.map_map measurable_direction (fourRotation u).continuous.measurable,(h u).map_eq]
  exact ActualSU2HaarU01.haar_unique _

end XuGap.Su2Construction.Exchange
end

/-! An explicit compactly supported probability on the radial variable and its exact pushforward. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


/-- A radial auxiliary variable. Its angular distribution is exactly Haar. -/
def cushion (r : ℝ) := max (1-16*(r-1)^2) 0

def shellWeight (β : ℝ) (x : Four) :=
  cushion ‖x‖ * Real.exp (-(β/4)*(‖x‖-1)^2)

def shellIntegral (β : ℝ) := ∫ x, shellWeight β x

def shellProb (β : ℝ) (x : Four) := (shellIntegral β)⁻¹ * shellWeight β x

theorem shell_support {r : ℝ} (h : cushion r ≠ 0) : 3/4 < r ∧ r < 5/4 := by
  have hp : 0 < 1-16*(r-1)^2 := by
    by_contra! h'
    exact h (max_eq_right h')
  constructor <;> nlinarith

theorem shell_domain (β : ℝ) {x : Four} (h : shellWeight β x ≠ 0) :
    3/4 < ‖x‖ ∧ ‖x‖ < 5/4 :=
  shell_support (left_ne_zero_of_mul h)

theorem shell_cont (β : ℝ) : Continuous (shellWeight β) := by
  unfold shellWeight cushion
  fun_prop

theorem shell_nonneg (β : ℝ) (x : Four) : 0 ≤ shellWeight β x :=
  mul_nonneg (le_max_right _ _) (Real.exp_pos _).le

theorem shell_compact (β : ℝ) : HasCompactSupport (shellWeight β) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Four) 2)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  linarith [(shell_domain β hx).2]

theorem shell_integrable (β : ℝ) : Integrable (shellWeight β) :=
  (shell_cont β).integrable_of_hasCompactSupport (shell_compact β)

theorem shell_pos (β : ℝ) : 0 < shellIntegral β := by
  apply (shell_cont β).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x:=asFour 1) (shell_compact β) (shell_nonneg β)
  simp [shellWeight,cushion,asFour_norm]

theorem prob_cont (β : ℝ) : Continuous (shellProb β) :=
  continuous_const.mul (shell_cont β)

theorem prob_nonneg (β : ℝ) (x : Four) : 0 ≤ shellProb β x :=
  mul_nonneg (inv_nonneg.mpr (shell_pos β).le) (shell_nonneg _ _)

theorem prob_integral (β : ℝ) :
    Integrable (shellProb β) ∧ (∫ x, shellProb β x) = 1 := by
  refine ⟨(shell_integrable β).const_mul _,?_⟩
  unfold shellProb
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (shell_pos β).ne'

def shellLaw (β : ℝ) := weighted volume (shellProb β)

instance shell_probability (β : ℝ) : IsProbabilityMeasure (shellLaw β) := by
  constructor
  rw [shellLaw,weighted,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (prob_integral β).1
      (Eventually.of_forall (prob_nonneg β)),(prob_integral β).2,ENNReal.ofReal_one]

theorem shell_invariant (β : ℝ) (u : SU2) :
    MeasurePreserving (fourRotation u) (shellLaw β) (shellLaw β) := by
  have h := (fourRotation u).measurePreserving
  refine ⟨h.measurable,?_⟩
  ext A hA
  rw [Measure.map_apply h.measurable hA,shellLaw,weighted,
    withDensity_apply _ (h.measurable hA),withDensity_apply _ hA,
    ← lintegral_indicator (h.measurable hA),← lintegral_indicator hA,
    ← h.lintegral_comp (((prob_cont β).measurable.ennreal_ofReal).indicator hA)]
  apply lintegral_congr
  intro x
  simp only [Set.indicator,Set.mem_preimage,shellProb,shellWeight,LinearIsometryEquiv.norm_map]

theorem shell_haar (β : ℝ) : MeasurePreserving direction (shellLaw β) gaugeHaar := by
  apply haar_direction _ (shell_invariant β)
  exact withDensity_absolutelyContinuous volume _ (measure_singleton _)

end XuGap.Su2Construction.Exchange
end

/-! A globally Lipschitz continuation on replica inputs, equal to the radial map near the prescribed base link. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def correction (u : SU2) (x : Four) := max (‖x-asFour u‖-1/2) 0

def project (u : SU2) (x : Four) := x + correction u x • asFour u

def chartLink (u : SU2) (x : Four) := direction (project u x)

theorem projection_same {u : SU2} {x : Four} (h : ‖x-asFour u‖ ≤ 1/2) :
    project u x = x := by
  rw [project,correction,max_eq_right (sub_nonpos.mpr h),zero_smul,add_zero]

theorem projection_min (u : SU2) (x : Four) : 1/2 ≤ ‖project u x‖ := by
  have he : (1 + correction u x) • asFour u = project u x - (x-asFour u) := by
    rw [add_smul,one_smul,project]
    abel
  have h := norm_sub_le (project u x) (x-asFour u)
  rw [← he,norm_smul,Real.norm_eq_abs,asFour_norm,mul_one] at h
  have h' := le_abs_self (1+correction u x)
  have hc : ‖x-asFour u‖-1/2 ≤ correction u x := le_max_left _ _
  linarith

theorem projection_ne (u : SU2) (x : Four) : project u x ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (projection_min u x))

theorem projection_lip (u : SU2) (x y : Four) :
    ‖project u x - project u y‖ ≤ 2*‖x-y‖ := by
  have hb : |‖x-asFour u‖-‖y-asFour u‖| ≤ ‖x-y‖ := by
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x-asFour u) (y-asFour u)
  have hv : |correction u x - correction u y| ≤ ‖x-y‖ := by
    unfold correction
    rcases abs_le.mp hb with ⟨h₁,h₂⟩
    rw [abs_le]
    rcases le_total (‖x-asFour u‖-1/2) 0 with hx|hx <;>
      rcases le_total (‖y-asFour u‖-1/2) 0 with hy|hy <;>
      simp only [max_eq_right hx,max_eq_left hx,max_eq_right hy,max_eq_left hy] <;>
      constructor <;> linarith [norm_nonneg (x-y)]
  rw [project,project,add_sub_add_comm,← sub_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs,asFour_norm,mul_one]
  linarith

theorem chartLink_continuous (u : SU2) : Continuous (chartLink u) := by
  have hp : Continuous (project u) := by
    unfold project correction
    fun_prop
  exact continuous_iff_continuousAt.mpr fun x =>
    (cont_dir (projection_ne u x)).comp hp.continuousAt

theorem dir_lip {x y : Four} (hx : 1/2 ≤ ‖x‖) :
    ‖fundamental (direction x) - fundamental (direction y)‖ ≤ 4*‖x-y‖ := by
  have he : ‖x‖ • (asFour (direction x) - asFour (direction y)) =
      x-y + (‖y‖-‖x‖) • asFour (direction y) := by
    rw [smul_sub,sub_smul,direction_vector,direction_vector]
    abel
  have h := norm_add_le (x-y) ((‖y‖-‖x‖) • asFour (direction y))
  rw [← he,norm_smul,Real.norm_eq_abs,abs_norm,norm_smul,Real.norm_eq_abs,asFour_norm,mul_one] at h
  rw [← asFour_matrix,← asFour_matrix (direction y),dist_pack]
  have hn := abs_norm_sub_norm_le y x
  rw [norm_sub_rev y] at hn
  nlinarith [norm_nonneg (asFour (direction x)-asFour (direction y))]

theorem chartLink_lip (u : SU2) (x y : Four) :
    ‖fundamental (chartLink u x) - fundamental (chartLink u y)‖ ≤ 8*‖x-y‖ :=
  (dir_lip (y:=project u y) (projection_min u x)).trans
    (by linarith [projection_lip u x y])

end XuGap.Su2Construction.Exchange
end

/-! All original admitted configurations stay in the guard. Products and arbitrary insertions agree exactly, also at every discarded point. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]

open XuGap.Su2Construction.Block XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}
open Network Fine Weighted
variable [NeZero n] {β m : ℝ} {d : Window} {V : Config n} {z : Remaining n → SU2}
variable {s : ℝ} {f : Slot (n*3) → (Remaining n → SU2) → ℝ}
variable {p : I → Site (n*3)} {J N : ℕ} {D : ℝ}
variable {Y : Type} {P : (I → Y) → Remaining n → SU2} {u : Y → ℝ} {R δ : ℝ}


def vectorField (w : Remaining n → Four) := fun e => direction (w e)

def chartField (V : Config n) (w : Remaining n → Four) :=
  fun e => chartLink (baseFree V e) (w e)

def guard (u : SU2) (x : Four) : ℝ :=
  if ‖x-asFour u‖ ≤ 1/2 then 1 else 0

def boxWeight (V : Config n) (w : Remaining n → Four) :=
  ∏ e, guard (baseFree V e) (w e)

def radialWeight (β : ℝ) (w : Remaining n → Four) :=
  ∏ e, shellProb β (w e)

theorem near_dir {u : SU2} {x : Four} (hx : shellProb β x ≠ 0)
    (h : ‖fundamental u - fundamental (direction x)‖ ≤ 3/20) :
    ‖x-asFour u‖ ≤ 1/2 := by
  have h₀ := shell_domain β (right_ne_zero_of_mul hx)
  rw [← asFour_matrix u,← asFour_matrix (direction x),dist_pack,norm_sub_rev] at h
  have hv : ‖x - asFour (direction x)‖ = |‖x‖-1| := by
    have he : x - asFour (direction x) = (‖x‖-1) • asFour (direction x) := by
      rw [sub_smul,one_smul,direction_vector]
    rw [he,norm_smul,Real.norm_eq_abs,asFour_norm,mul_one]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (asFour (direction x)) _).trans
  rw [hv]
  have h' : |‖x‖-1| ≤ 1/4 := abs_le.mpr ⟨by linarith [h₀.1],by linarith [h₀.2]⟩
  linarith

omit [NeZero n] in
theorem box_values (V : Config n) (w : Remaining n → Four) :
    boxWeight V w ≠ 0 ↔ ∀ e, ‖w e - asFour (baseFree V e)‖ ≤ 1/2 := by
  simp [boxWeight,prod_ne_zero_iff,guard]

omit [NeZero n] in
theorem guarded_fields {w : Remaining n → Four} (h : boxWeight V w ≠ 0) :
    boxWeight V w = 1 ∧ chartField V w = vectorField w := by
  have hl := (box_values V w).mp h
  refine ⟨prod_eq_one (fun e _ => if_pos (hl e)),?_⟩
  funext e
  rw [chartField,chartLink,projection_same (hl e),vectorField]

theorem physical_box {w : Remaining n → Four} (hw : radialWeight β w ≠ 0)
    (h : gaugeDensity β (slice V (vectorField w)) ≠ 0) :
    boxWeight V w ≠ 0 := by
  apply (box_values V w).mpr
  exact fun e => near_dir (prod_ne_zero_iff.mp hw e (mem_univ _)) (admitted_chart h e)

theorem guarded_law (β : ℝ) (V : Config n) (w : Remaining n → Four)
    (F : (Remaining n → SU2) → ℂ) :
    ((radialWeight β w * boxWeight V w * gaugeDensity β (slice V (chartField V w)) : ℝ):ℂ)
      * F (chartField V w) =
    ((radialWeight β w * gaugeDensity β (slice V (vectorField w)) : ℝ):ℂ) * F (vectorField w) := by
  by_cases hb : boxWeight V w = 0
  · rw [hb,mul_zero,zero_mul,Complex.ofReal_zero,zero_mul]
    by_cases hw : radialWeight β w = 0
    · simp [hw]
    have hz : gaugeDensity β (slice V (vectorField w)) = 0 :=
      by_contra fun h => physical_box hw h hb
    simp [hz]
  rw [(guarded_fields hb).1,(guarded_fields hb).2,mul_one]

omit [NeZero n] in
theorem independent_haar (β : ℝ) (n : ℕ) :
    MeasurePreserving (vectorField (n:=n)) (reference (Remaining n) (shellLaw β))
      (productHaar (Remaining n)) :=
  measurePreserving_pi (fun _ => shellLaw β) (fun _ => gaugeHaar)
    (f:=fun _ => direction) (fun _ => shell_haar β)

end XuGap.Su2Construction.Exchange
end
