import ChargeLimit.RealBoost
import ChargeLimit.SpinTuples
import ChargeLimit.BoostCone
import ChargeLimit.EnvelopeBoundary

/-! The rotated frequency functional, before constructing any
Hilbert space. Its transforms of outside multipliers are again
outside multipliers at the same cut. -/
noncomputable section
open Paper MeasureTheory FourierTransform
open scoped FourierTransform SchwartzMap
namespace ChargeLimit.Rotation
open Ordered Physical Frames Tubes Wedge Reconstruction
variable {k : ℕ} {F : Functional k} {D : Data}

lemma precompose_cuts (h : Restricted F) (t : ℝ) :
    Restricted (F.comp (precompose k t)) := by
  intro n g hg φ
  let f : Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (L (boost t)) g
  have hf : ∀ x ∈ allowed n, f x = 0 := fun x hx => hg _ (allowed_boost t hx)
  have he (ξ : Bundle k) :
      tailSum k n (bundle k t ξ) = L (boost t) (tailSum k n ξ) := by
    rw [tailSum_apply,tailSum_apply,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    split
    · rfl
    · exact (map_zero _).symm
  rw [ContinuousLinearMap.comp_apply,← h n f hf (precompose k t φ)]
  apply congrArg F
  ext1 ξ
  rw [precompose_apply,mult_apply,mult_apply,precompose_apply,he]
  rfl

def boosted (D : Data) (l : Fin k → Paper.Field) (t : ℝ) : Functional k :=
  ∑ m, weight t l m • (D.momentum m).comp (precompose k t)

lemma boosted_apply (D : Data) (l : Fin k → Paper.Field) (t : ℝ) (φ : 𝓢(Bundle k,ℂ)) :
    boosted D l t φ = ∑ m, weight t l m * D.momentum m (precompose k t φ) := by
  simp only [boosted,sum_apply,smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul]

lemma boosted_cuts (h : Envelope D) (l : Fin k → Paper.Field) (t : ℝ) :
    Restricted (boosted D l t) := by
  intro n g hg φ
  rw [boosted_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  exact mul_eq_zero_of_right _ (precompose_cuts (envelope_iff.mp h m).cuts t n g hg φ)

lemma boosted_value (h : Envelope D) (l : Fin k → Paper.Field) (t : ℝ)
    {z : ComplexPoints k} (hz : z ∈ tube k) :
    continuation (boosted D l t) z = expanded D l t z := by
  obtain ⟨φ,hφ⟩ := fits_exists hz
  rw [(boosted_cuts h l t).value hz hφ,boosted_apply,expanded]
  refine Finset.sum_congr rfl fun m _ => congrArg (weight t l m * ·) ?_
  have hr := envelope_iff.mp h m
  rw [hr.provides.eq (boost_tube t hz),hr.cuts.value (boost_tube t hz) (phase_boost t hφ)]

lemma Angular.realizes_boost (ha : Angular D) (hd : Envelope D)
    (l : Fin k → Paper.Field) (t : ℝ) : Realizes D l (boosted D l t) := by
  refine ⟨boosted_cuts hd l t,?_⟩
  exact (provides_congr l (hd.regular.provides l)
    (fun z hz => (boosted_value hd l t hz).trans (ha.boost hd.regular l hz t).symm)).2

lemma boost_packet (t : ℝ) (f : Fin k → Test) :
    precompose k t (𝓕⁻ (productTest f)) = 𝓕⁻ (productTest (pushTuple t f)) := by
  apply (Function.LeftInverse.injective (show Function.LeftInverse (fun f : 𝓢(Bundle k,ℂ) => 𝓕⁻ f)
    (fun f => 𝓕 f) from fourierInv_fourier_eq))
  dsimp only
  rw [← fourier_precompose,fourier_fourierInv_eq,fourier_fourierInv_eq]
  ext1 ξ
  simp only [precompose_apply,product_apply,bundle_apply,pushTuple_apply]

theorem Angular.boost_row (ha : Angular D) (h : Envelope D) (t : ℝ) :
    GNS.RowInvariant D.moment 0 (Wedge.boost t) := by
  rw [row_iff]
  intro n l f
  rw [(ha.realizes_boost h l t).moment,boosted_apply,boost_packet]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [boost_matrix,(envelope_iff.mp h m).moment]
  rfl

end ChargeLimit.Rotation
