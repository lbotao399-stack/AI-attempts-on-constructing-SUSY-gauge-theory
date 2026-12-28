import XuGap.SmoothInput

/-!
# Projecting a translated compact polynomial onto its outgoing intervals
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} (A : CoreField S.resolution.smooth)
variable (e : GapScale) (y : Spatial) (v : H)

def CoreField.movingColumn (t : ℝ) :=
  S.transport (scaledPosition e t y) (A.inputOp e) v

theorem CoreField.moving_cont : Continuous (A.movingColumn e y v) :=
  (S.transport_cont _ _).comp
    (continuous_const.smul (jointVector.continuous.comp
      (continuous_id.prodMk continuous_const)))

theorem CoreField.moving_value (t : ℝ) :
    A.movingColumn e y v t =
      S.move (scaledPosition e t y) (A.act (S.translate (-(scaledPosition e t y))
        ((S.input e).includeBand v))) := by
  rw [movingColumn,S.transport_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,A.input_value]
  have he : (S.input e).includeBand (S.move (-(scaledPosition e t y)) v) =
      S.translate (-(scaledPosition e t y)) ((S.input e).includeBand v) :=
    Subtype.ext (DFunLike.congr_fun (S.U_cut _ _).symm.eq v)
  rw [he]

variable (j : ℕ) (t : ℝ)

theorem CoreField.moving_band :
    (S.rescale e).resolution.band j (A.movingColumn e y v t) =
    (S.sliceWave e j t y * A.corner e (1+(j:ℝ)) * S.sliceWave e 0 (-t) (-y)) v := by
  have he := e.property.1
  have h : (1+((0:ℕ):ℝ))*e ≤ (1+(j:ℝ))*e :=
    mul_le_mul_of_nonneg_right (by simp) he.le
  apply ext_inner_left ℂ
  intro u
  rw [A.moving_value,← (S.rescale e).band_self,S.slice_as_left,S.slice_as_move e 0,
    scaledPosition_neg]
  simp only [ContinuousLinearMap.mul_apply]
  rw [← (S.rescale e).band_self]
  let z := scaledPosition e t y
  have hm (a b : H) : ⟪a,S.move z b⟫_ℂ = ⟪S.move (-z) a,b⟫_ℂ := by
    rw [S.move_inner,neg_neg]
  rw [hm,hm,A.corner_value,S.cut_move_band _ _ _ _ le_rfl,S.cut_move_band _ _ _ _ h,
    S.slice_origin]
  rfl

#print axioms XuGap.CoreField.moving_cont
#print axioms XuGap.CoreField.moving_value
#print axioms XuGap.CoreField.moving_band

end XuGap
