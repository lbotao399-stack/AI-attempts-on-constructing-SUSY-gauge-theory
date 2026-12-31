import ChargeLimit.BoostCone
import ChargeLimit.BoostTuples
import ChargeLimit.FixedSpin

/-! Real-rapidity covariance of the joint holomorphic amplitudes.
Both tube memberships are explicit so that only local real
covariance is needed in the continuation argument. -/
noncomputable section
open Paper Filter FourierTransform
open scoped InnerProductSpace SchwartzMap FourierTransform
namespace ChargeLimit.Wedge
open Physical Ordered Tubes
variable {T : QuantumTheory} (W : SectorBase T) {k : ℕ}

def travel (t : ℝ) (x : Vacua.Fixed W) : Vacua.Fixed W :=
  ⟨_,Vacua.spin_fixed W (boost (-t)) x⟩

lemma travel_apply (t : ℝ) (x : Vacua.Fixed W) :
    (travel W t x:T.H) = T.poincare 0 (boost (-t)) x := rfl

lemma travel_add (s t : ℝ) (x : Vacua.Fixed W) :
    travel W (s+t) x = travel W s (travel W t x) := by
  apply Subtype.ext
  simp only [travel_apply,neg_add,boost_add,Vacua.spin_mul W]

lemma travel_zero (x : Vacua.Fixed W) : travel W 0 x = x := by
  apply Subtype.ext
  rw [travel_apply,neg_zero,boost_zero,W.poincare_one]
  rfl

lemma travel_norm (t : ℝ) (x : Vacua.Fixed W) : ‖(travel W t x:T.H)‖ = ‖(x:T.H)‖ :=
  (T.poincare _ _).norm_map _

lemma reading_covariant (t : ℝ) (x : Vacua.Fixed W) (l : Fin k → Paper.Field)
    (f : Fin k → Test) :
    reading W (travel W t x) (tuple l f) =
      ∑ m, weight t l m * reading W x (tuple m (pushTuple t f)) := by
  have hu : T.poincare 0 (boost t) (travel W t x) = x := by
    rw [travel_apply,← Vacua.spin_mul W,boost_neg,mul_inv_cancel,W.poincare_one]
    rfl
  have he := (T.poincare 0 (boost t)).inner_map_map (travel W t x:T.H)
    (vec (kinBase W) (tuple l f):T.H)
  rw [hu] at he
  rw [reading,← he,← act_val (kinBase W),tuple_action]
  simp only [Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right,reading]

lemma density_covariant (t : ℝ) (x : Vacua.Fixed W) (l : Fin k → Paper.Field) :
    density W (travel W t x) l =
      ∑ m, weight t l m • (density W x m).comp (precompose k (-t)) := by
  apply functional_ext
  intro f P _ hp
  rw [density_product W l _ f P hp,reading_covariant,sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    density_product W m _ (pushTuple t f) _]
  intro y
  simp only [precompose_apply,hp,pushTuple_apply,bundle_apply]

lemma transform_covariant (t : ℝ) (x : Vacua.Fixed W) (l : Fin k → Paper.Field)
    (φ : 𝓢(Bundle k,ℂ)) :
    transform W (travel W t x) l φ =
      ∑ m, weight t l m * transform W x m (precompose k t φ) := by
  change density W _ _ (𝓕 φ) = _
  rw [density_covariant,sum_apply]
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
    fourier_precompose]
  rfl

theorem amplitude_covariant (hs : SpectrumCondition T) (t : ℝ) (x : Vacua.Fixed W)
    (l : Fin k → Paper.Field) {z : ComplexPoints k} (hz : z ∈ tube k)
    (hz' : move t z ∈ tube k) :
    amplitude W (travel W t x) l z =
      ∑ m, weight t l m * amplitude W x m (move t z) := by
  obtain ⟨φ,hφ⟩ := fits_exists hz
  unfold amplitude
  rw [(transform_support W hs _ l).value hz hφ,transform_covariant]
  apply Finset.sum_congr rfl
  intro m _
  rw [(transform_support W hs x m).value hz' (phase_boost t hφ)]

end ChargeLimit.Wedge
