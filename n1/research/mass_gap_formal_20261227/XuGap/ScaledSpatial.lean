import XuGap.ScaledWaves
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Spatial smearing of a rescaled real point field

A positive compact profile costs no energy powers. For the input
vacuum, right translation on the unit band acts as the identity.
Only that observation and contraction on the output are needed.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H) (D : ℝ → H →L[ℂ] H) (b : ContDiffBump (0:Spatial))

theorem JointSpectrum.left_unit (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial) :
    S.cut e * S.sliceWave e j t x = if j = 0 then S.sliceWave e j t x else 0 := by
  unfold JointSpectrum.sliceWave JointSpectrum.cut
  rw [← S.mul (energySymbol_bounded _) (scaledSymbol_bounded _ _ _ _)]
  by_cases hz : j = 0
  · rw [if_pos hz]
    apply congrArg S.read
    funext p
    by_cases hp : p.1 ≤ (e:ℝ)
    · simp [energySymbol,hp]
    · simp [energySymbol,hp,scaledSymbol,sliceSymbol,rescaledMomentum,hz,
        div_le_one e.property.1]
  · rw [if_neg hz,← S.zero]
    apply congrArg S.read
    funext p
    have hj : 1 ≤ (j:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    by_cases hp : p.1 ≤ (e:ℝ)
    · have he := ((div_le_one e.property.1).mpr hp).trans hj
      simp [energySymbol,hp,scaledSymbol,sliceSymbol,rescaledMomentum,hz,not_lt.mpr he]
    · simp [energySymbol,hp]

def spatialBlock (e : GapScale) (j k : ℕ) (t : ℝ) (x : Spatial) :=
  S.sliceWave e j t x * fifth D e (1+(j:ℝ)+k) * S.sliceWave e k (-t) (-x)

theorem spatialBlock_cont (e : GapScale) (j k : ℕ) (t : ℝ) :
    Continuous (spatialBlock S D e j k t) :=
  ((S.slice_cont e j t).mul continuous_const).mul
    ((S.slice_cont e k (-t)).comp continuous_neg)

theorem spatialBlock_bound (e : GapScale) (j k : ℕ) (t : ℝ) (x : Spatial) :
    ‖spatialBlock S D e j k t x‖ ≤ ‖fifth D e (1+(j:ℝ)+k)‖ :=
  block_norm _ _ _ (S.slice_contract _ _ _ _) (S.slice_contract _ _ _ _)

def spatialAverage (e : GapScale) (j k : ℕ) (t : ℝ) :=
  ∫ x, b.normed volume x • spatialBlock S D e j k t x

theorem spatialAverage_integrable (e : GapScale) (j k : ℕ) (t : ℝ) :
    Integrable (fun x => b.normed volume x • spatialBlock S D e j k t x) :=
  (b.continuous_normed.smul (spatialBlock_cont S D e j k t)).integrable_of_hasCompactSupport
    b.hasCompactSupport_normed.smul_right

theorem bump_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Spatial → V} {K : ℝ} (h : ∀ x, ‖x‖ ≤ b.rOut → ‖U x‖ ≤ K) :
    ‖∫ x, b.normed volume x • U x‖ ≤ K := by
  have he : (∫ x, b.normed volume x * K) = K := by
    rw [integral_mul_const,b.integral_normed,one_mul]
  refine (norm_integral_le_of_norm_le (b.integrable_normed.mul_const K) ?_).trans_eq he
  filter_upwards with x
  by_cases hz : b.normed volume x = 0
  · simp [hz]
  have hs : x ∈ Function.support (b.normed volume) := hz
  rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right] at hs
  rw [norm_smul,Real.norm_of_nonneg (b.nonneg_normed _)]
  exact mul_le_mul_of_nonneg_left (h x hs.le) (b.nonneg_normed _)

variable {D} {C : ℝ} {m : ℕ} {Ω : H}

theorem FieldGrowth.spatial_point (w : FieldGrowth D 5 C m)
    (e : GapScale) (j k : ℕ) (t : ℝ) :
    ‖spatialAverage S D b e j k t‖ ≤ fifthConstant C m * (1+(j:ℝ)+k)^(5+m) :=
  (bump_norm b (U := spatialBlock S D e j k t)
    (fun x _ => spatialBlock_bound S D e j k t x)).trans (w.fifth_blocks e j k)

variable [CompleteSpace H]

omit [CompleteSpace H] in
theorem spatialAverage_vacuum (hg : S.cut 0 Ω = Ω) (e : GapScale) (j : ℕ) (t : ℝ) :
    ‖spatialAverage S D b e j 0 t Ω‖ ≤ ‖fifth D e (1+(j:ℝ)) Ω‖ := by
  rw [spatialAverage,ContinuousLinearMap.integral_apply (spatialAverage_integrable S D b e j 0 t)]
  simp only [ContinuousLinearMap.smul_apply]
  apply bump_norm
  intro x _
  simp only [spatialBlock,ContinuousLinearMap.mul_apply,S.wave_ground hg,Nat.cast_zero,add_zero]
  simpa only [one_mul] using
    (S.sliceWave e j t x).le_of_opNorm_le (S.slice_contract _ _ _ _) (fifth D e (1+(j:ℝ)) Ω)

theorem spatialAverage_band (e : GapScale) (j : ℕ) (t : ℝ) :
    S.cut e * spatialAverage S D b e j 0 t =
      if j = 0 then spatialAverage S D b e 0 0 t else 0 := by
  let L := ContinuousLinearMap.mul ℂ (H →L[ℂ] H) (S.cut e)
  change L (∫ x, b.normed volume x • spatialBlock S D e j 0 t x) = _
  rw [← L.integral_comp_comm (spatialAverage_integrable S D b e j 0 t)]
  have he (x : Spatial) : L (b.normed volume x • spatialBlock S D e j 0 t x) =
      b.normed volume x • (S.cut e * spatialBlock S D e j 0 t x) :=
    L.map_smul_of_tower (b.normed volume x) _
  simp_rw [he,spatialBlock,← mul_assoc,S.left_unit]
  by_cases hj : j = 0 <;> simp [hj,spatialAverage,spatialBlock]

#print axioms XuGap.JointSpectrum.left_unit
#print axioms XuGap.spatialBlock_cont
#print axioms XuGap.spatialBlock_bound
#print axioms XuGap.spatialAverage_integrable
#print axioms XuGap.bump_norm
#print axioms XuGap.FieldGrowth.spatial_point
#print axioms XuGap.spatialAverage_vacuum
#print axioms XuGap.spatialAverage_band

end XuGap
