import XuGap.ActualComplexBand
noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace XuGap
def actualConeDirection (j : FourMomentum) (p : FourMomentum) : ℝ :=
  if ‖p.2‖≤p.1 then (j.1*p.1+⟪j.2,p.2⟫_ℝ) else 0

theorem actualConeDirection_measurable (j : FourMomentum) : Measurable (actualConeDirection j) :=
  Measurable.ite (measurableSet_le measurable_snd.norm measurable_fst) (by fun_prop : Continuous (fun p : FourMomentum => j.1*p.1+⟪j.2,p.2⟫_ℝ)).measurable measurable_const

theorem actualConeDirection_bound (j : FourMomentum) {E : ℝ} (he : 0≤E) (p : FourMomentum) (hp : p.1≤E) :
    ‖actualConeDirection j p‖≤(‖j.1‖+‖j.2‖)*E := by
  unfold actualConeDirection
  split
  next h =>
    have hp0 : 0≤p.1 := (norm_nonneg _).trans h
    calc
      _ ≤ ‖j.1*p.1‖+‖⟪j.2,p.2⟫_ℝ‖ := norm_add_le _ _
      _ ≤ (‖j.1‖+‖j.2‖)*E := by
        rw [norm_mul,Real.norm_of_nonneg hp0,add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hp (norm_nonneg _)) ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (h.trans hp) (norm_nonneg _)))
  next h => simp; positivity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (T : JointSpectrum H)
def actualDirectionBandWave (j : FourMomentum) (E : ℝ) (z : ℂ) := T.read (actualComplexBandSymbol E (actualConeDirection j) z)
theorem actualDirectionBandWave_entire (j : FourMomentum) (E : ℝ) (he : 0≤E) :
    Differentiable ℂ (actualDirectionBandWave T j E) :=
  actualComplexBand_entire T E _ ((‖j.1‖+‖j.2‖)*E) (actualConeDirection_measurable j) (actualConeDirection_bound j he) (by positivity)

theorem actualDirectionBandWave_real (j : FourMomentum) (E : ℝ) (he : 0≤E) (s : ℝ) :
    actualDirectionBandWave T j E (s:ℂ)=T.U (s • j)*T.cut E := by
  unfold actualDirectionBandWave JointSpectrum.U JointSpectrum.cut
  rw [← T.mul (translationWave_bounded _) (energySymbol_bounded E)]
  apply T.congr (actualComplexBandSymbol_bounded E _ ((‖j.1‖+‖j.2‖)*E) (actualConeDirection_measurable j)
    (actualConeDirection_bound j he) (by positivity) _) ((translationWave_bounded _).product (energySymbol_bounded E))
  intro p hp
  simp only [actualComplexBandSymbol,actualConeDirection,if_pos hp,translationWave,timePhase,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,real_inner_smul_left]
  congr 1
  push_cast
  ring_nf

def actualDirectionAnalyticMatrix (j : FourMomentum) (E R : ℝ) (B : H →L[ℂ] H) (x y : H) (z : ℂ) :=
  ⟪y,actualDirectionBandWave T j R z (B (actualDirectionBandWave T j E (-z) x))⟫_ℂ

theorem actualDirectionAnalyticMatrix_entire (j : FourMomentum) (E R : ℝ) (he : 0≤E) (hr : 0≤R)
    (B : H →L[ℂ] H) (x y : H) :
    Differentiable ℂ (actualDirectionAnalyticMatrix T j E R B x y) := by
  have hB : Differentiable ℂ (fun z : ℂ => B (actualDirectionBandWave T j E (-z) x)) :=
    B.differentiable.comp (((actualDirectionBandWave_entire T j E he).comp differentiable_neg).clm_apply (differentiable_const x))
  exact (innerSL ℂ y).differentiable.comp ((actualDirectionBandWave_entire T j R hr).clm_apply hB)

theorem actualDirectionAnalyticMatrix_real (j : FourMomentum) (E R : ℝ) (he : 0≤E) (hr : 0≤R)
    (B : H →L[ℂ] H) (x y : H) (hx : T.cut E x=x)
    (hTransfer : ∀ v : H, T.cut R (B (T.cut E v))=B (T.cut E v)) (s : ℝ) :
    actualDirectionAnalyticMatrix T j E R B x y (s:ℂ) =
      ⟪y,T.U (s • j) (B (T.U ((-s) • j) x))⟫_ℂ := by
  unfold actualDirectionAnalyticMatrix
  rw [actualDirectionBandWave_real T j R hr,
    show -(s:ℂ)=((-s:ℝ):ℂ) by push_cast; rfl,actualDirectionBandWave_real T j E he]
  simp only [ContinuousLinearMap.mul_apply,hx]
  have hInput : T.cut E (T.U ((-s) • j) x)=T.U ((-s) • j) x := by
    rw [← ContinuousLinearMap.mul_apply,(T.U_cut _ _).symm.eq,ContinuousLinearMap.mul_apply,hx]
  rw [← hInput,hTransfer,hInput]
#print axioms XuGap.actualConeDirection_measurable
#print axioms XuGap.actualConeDirection_bound
#print axioms XuGap.actualDirectionBandWave_entire
#print axioms XuGap.actualDirectionBandWave_real
#print axioms XuGap.actualDirectionAnalyticMatrix_entire
#print axioms XuGap.actualDirectionAnalyticMatrix_real
end XuGap
