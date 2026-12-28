import XuGap.RealCutoff
import XuGap.ScaledField
noncomputable section
open Filter Topology
open scoped ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:PointForm S.resolution.pieces) (Ω:H)
  (hΩ:S.cut 0 Ω=Ω)
  (e:ℕ→ℝ) (he:∀ n,0<e n) (he0:Tendsto e atTop (𝓝 0))
include he hΩ he0 in
theorem actualStrictVacuum_scaledReal (a:ℝ)
    (hStrict:Tendsto (fun E:ℝ=>‖physicalPoint F E 0 Ω‖/E^a) (𝓝[>] 0) (𝓝 0))
    (m:ℕ) :
    Tendsto (fun n=>‖(↑((e n)^(-a)):ℂ) • physicalPoint F (e n*m) 0 Ω‖) atTop (𝓝 0) := by
  have hpos (m:ℕ) (hm:0<m) :
      Tendsto (fun n=>‖(↑((e n)^(-a)):ℂ) • physicalPoint F (e n*m) 0 Ω‖) atTop (𝓝 0) := by
    have ht : Tendsto (fun n=>e n*(m:ℝ)) atTop (𝓝[>] (0:ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_,Eventually.of_forall fun n=>mul_pos (he n) (by exact_mod_cast hm)⟩
      simpa using he0.const_mul (m:ℝ) |>.congr (fun n=>mul_comm _ _)
    have h:=((hStrict.comp ht).const_mul ((m:ℝ)^a))
    rw [mul_zero] at h
    refine h.congr' (Eventually.of_forall fun n=>?_ )
    simp only [Function.comp_apply,norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (he n).le _)]
    rw [Real.mul_rpow (he n).le (by positivity),Real.rpow_neg (he n).le]
    have hn: (e n)^a≠0 := (Real.rpow_pos_of_pos (he n) _).ne'
    have hj: (m:ℝ)^a≠0 := (Real.rpow_pos_of_pos (by exact_mod_cast hm) _).ne'
    field_simp
    ring
  by_cases hm:m=0
  · subst m
    refine squeeze_zero (fun _=>norm_nonneg _) (fun n=>?_ ) (hpos 1 (by decide))
    simp only [Nat.cast_zero,mul_zero,Nat.cast_one,mul_one,norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hn := congrArg (fun A:H→L[ℂ] H=>A Ω) (physicalPoint_nested F (he n).le (0:Momentum))
    simp only [ContinuousLinearMap.mul_apply,hΩ] at hn
    rw [← hn]
    exact (S.cut_band 0).apply _
  · exact hpos m (Nat.pos_of_ne_zero hm)

#print axioms XuGap.actualStrictVacuum_scaledReal
end XuGap
