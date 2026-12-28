import XuGap.PointApprox

/-!
# Closure of the polynomial bounds and compression laws
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {D B : ℝ → H →L[ℂ] H} {m k : ℕ} {C K : ℝ}

theorem SliceGrowth.add (h : SliceGrowth D m C) (g : SliceGrowth B k K) :
    SliceGrowth (D + B) (max m k) (C + K) := by
  refine ⟨add_nonneg h.nonneg g.nonneg,fun j => ?_⟩
  have hj : 1 ≤ 1+(j:ℝ) := by simp
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((h.poly j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj (le_max_left _ _)) h.nonneg))
    ((g.poly j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hj (le_max_right _ _)) g.nonneg)))

theorem SliceGrowth.scale (h : SliceGrowth D m C) (z : ℂ) :
    SliceGrowth (z • D) m (‖z‖ * C) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.nonneg,fun j => ?_⟩
  rw [mul_assoc]
  exact (norm_smul_le z (D (1+(j:ℝ)))).trans
    (mul_le_mul_of_nonneg_left (h.poly j) (norm_nonneg _))

variable [CompleteSpace H] {S : JointSpectrum H} (e : GapScale)
    (A W : CoreField S.resolution.smooth)

theorem CoreField.corner_plus :
    (A.plus W).corner e = A.corner e + W.corner e := by
  funext b
  apply ContinuousLinearMap.ext
  intro v
  change S.cut (b*e) ((_ : H)+(_ : H)) = _
  rw [map_add]
  rfl

theorem CoreField.corner_scale (z : ℂ) :
    (A.scaled z).corner e = z • A.corner e := by
  funext b
  apply ContinuousLinearMap.ext
  intro v
  change S.cut (b*e) (z • (_ : H)) = _
  rw [map_smul]
  rfl

def JointSpectrum.coreUnit (S : JointSpectrum H) : CoreField S.resolution.smooth :=
  ⟨1,1,fun _ _ => rfl⟩

def JointSpectrum.unitSlice (S : JointSpectrum H) (e : GapScale) (b : ℝ) :=
  S.cut (b*e)

theorem JointSpectrum.corner_unit (S : JointSpectrum H) :
    S.coreUnit.corner e = S.unitSlice e := by
  funext b
  exact S.larger _ _ le_rfl

omit [CompleteSpace H] in
theorem JointSpectrum.unit_growth (S : JointSpectrum H) :
    SliceGrowth (S.unitSlice e) 0 1 := by
  refine ⟨zero_le_one,fun j => ?_⟩
  rw [pow_zero,one_mul]
  exact (S.cut_band _).contraction

#print axioms XuGap.SliceGrowth.add
#print axioms XuGap.SliceGrowth.scale
#print axioms XuGap.CoreField.corner_plus
#print axioms XuGap.CoreField.corner_scale
#print axioms XuGap.JointSpectrum.corner_unit
#print axioms XuGap.JointSpectrum.unit_growth

end XuGap
