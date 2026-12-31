import ChargeLimit.SpinTuples
import ChargeLimit.AngularTests
import ChargeLimit.LorentzVolume

/-! Spatial rotations are characterized inside the actual spin
group by fixing the unit time vector. They preserve each strict
chamber and each standard positive height. -/
noncomputable section
open Paper Complex Matrix
namespace ChargeLimit.Rotation
open Physical Physical.Frames Ordered
variable {k : ℕ} {A B : Spin}

def axis : X := EuclideanSpace.single 3 1
def SpatialSpin (A : Spin) : Prop := L A axis = axis

lemma axis_pair (x : X) : lorentzForm x axis = x 3 := by
  simp [axis,lorentzForm,metric]

lemma SpatialSpin.time (h : SpatialSpin A) (x : X) : L A x 3 = x 3 := by
  have he := bilinear A x axis
  rwa [show L A axis = axis from h,axis_pair,axis_pair] at he

lemma SpatialSpin.inv (h : SpatialSpin A) : SpatialSpin A⁻¹ := by
  have he := inverse A axis
  rwa [show L A axis = axis from h] at he

lemma SpatialSpin.col (h : SpatialSpin A) (μ : Fin 4) :
    lorentz A μ 3 = if μ = 3 then 1 else 0 := by
  rw [← L_col,show L A (EuclideanSpace.single 3 1) = axis from h]
  simp [axis]

lemma SpatialSpin.row (h : SpatialSpin A) (μ : Fin 4) :
    lorentz A 3 μ = if μ = 3 then 1 else 0 := by
  rw [← L_col,h.time]
  simp [eq_comm]

def spatial (A : Spin) (z : ComplexPoints k) : ComplexPoints k :=
  fun i μ => ∑ ν, (lorentz A μ ν:ℂ) * z i ν

lemma spatial_diff (A : Spin) : Differentiable ℂ (spatial (k:=k) A) := by
  unfold spatial
  fun_prop

lemma spatial_real (A : Spin) (x : X) (μ : Fin 4) :
    ∑ ν, (lorentz A μ ν:ℂ) * (x ν:ℂ) = (L A x μ:ℂ) := by
  change _ = ((∑ ν, lorentz A μ ν * x ν : ℝ):ℂ)
  push_cast
  rfl

lemma SpatialSpin.tube (h : SpatialSpin A) {z : ComplexPoints k} (hz : z ∈ Paper.tube k) :
    spatial A z ∈ Paper.tube k := by
  intro i j hij
  let x : X := WithLp.toLp 2 fun μ => (z i μ - z j μ).im
  have he (μ : Fin 4) : (spatial A z i μ - spatial A z j μ).im = L A x μ := by
    simp only [spatial,← Finset.sum_sub_distrib,← mul_sub,Complex.im_sum,Complex.mul_im,ofReal_im,ofReal_re,zero_mul,add_zero]
    rfl
  simp only [he,h.time,quadratic]
  exact hz i j hij

lemma SpatialSpin.slice (h : SpatialSpin A) (x : Points k) :
    spatial A (euclidean x) = euclidean (L A ∘ x) := by
  funext i μ
  by_cases hm : μ = 3
  · subst μ
    rw [spatial,Finset.sum_eq_single (3:Fin 4)]
    · simp [h.row,euclidean,h.time]
    · intro ν _ hν
      simp [h.row,hν]
    simp
  rw [euclidean,if_neg hm]
  change _ = (L A (x i) μ:ℂ)
  rw [← spatial_real,spatial]
  refine Finset.sum_congr rfl fun ν _ => ?_
  by_cases hv : ν = 3
  · simp [hv,h.col,hm]
  simp [euclidean,hv]

lemma SpatialSpin.height (h : SpatialSpin A) (t : ℝ) (x : Points k) :
    spatial A (shifted t x) = shifted t (L A ∘ x) := by
  funext i μ
  simp only [spatial,shifted,mul_sub,Finset.sum_sub_distrib,spatial_real,Function.comp_apply]
  by_cases hμ : μ = 3 <;> simp [mul_ite,h.col,hμ]

end ChargeLimit.Rotation
