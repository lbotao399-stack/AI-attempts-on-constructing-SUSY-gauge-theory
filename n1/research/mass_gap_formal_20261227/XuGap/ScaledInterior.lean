import XuGap.ScaledLorentz
import XuGap.PhysicalInterior

/-!
# Rescaling the open timelike part and the spatial translations
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H) (e : GapScale)

theorem rescaled_timelike (E : ℝ) (p : FourMomentum) :
    jointVector (rescaledMomentum e p) ∈ timelikeCut E ↔
      jointVector p ∈ timelikeCut ((e:ℝ)*E) := by
  have h : 0 < (e:ℝ)⁻¹ := inv_pos.mpr e.property.1
  have h0 : 0 ≤ (e:ℝ)⁻¹ * jointVector p 0 ↔ 0 ≤ jointVector p 0 :=
    (mul_nonneg_iff_of_pos_left h)
  have h1 : (e:ℝ)⁻¹ * jointVector p 0 ≤ E ↔ jointVector p 0 ≤ (e:ℝ)*E :=
    inv_mul_le_iff₀ e.property.1
  have heq (a b : ℝ) : (e:ℝ)⁻¹^2*a < (e:ℝ)⁻¹^2*b ↔ a < b :=
    ⟨fun h => lt_of_not_ge (fun k => not_le_of_gt h (mul_le_mul_of_nonneg_left k (sq_nonneg _))),
      fun k => mul_lt_mul_of_pos_left k (sq_pos_of_pos h)⟩
  simp only [rescaled_scalar,map_smul,timelikeCut,mem_setOf_eq,PiLp.smul_apply,smul_eq_mul,
    h0,h1,mul_pow,← mul_add,heq]

theorem JointSpectrum.rescale_interior (E : ℝ) :
    (S.rescale e).interiorCut E = S.interiorCut ((e:ℝ)*E) := by
  apply congrArg S.read
  funext p
  by_cases h : jointVector p ∈ timelikeCut ((e:ℝ)*E)
  · exact (if_pos ((rescaled_timelike e E p).mpr h)).trans (if_pos h).symm
  exact (if_neg (mt (rescaled_timelike e E p).mp h)).trans (if_neg h).symm

theorem JointSpectrum.rescale_ground {Ω : H} (h : S.cut 0 Ω = Ω) :
    (S.rescale e).cut 0 Ω = Ω := by rw [S.rescale_cut,mul_zero,h]

theorem JointSpectrum.scaled_spatial (x : Spatial) :
    ((S.rescale e).spatialAt 1).U x = (S.spatialAt (e:ℝ)⁻¹).U x := by
  change (S.rescale e).U (0,(1:ℝ) • x) = S.U (0,(e:ℝ)⁻¹ • x)
  rw [one_smul]
  change (S.rescale e).move (spaceVector x) = S.move (spaceVector ((e:ℝ)⁻¹ • x))
  rw [S.rescale_move,map_smul]

theorem JointSpectrum.rescale_transport (x : Momentum) (D : H →L[ℂ] H) :
    (S.rescale e).transport x D = S.transport ((e:ℝ)⁻¹ • x) D := by
  simp only [JointSpectrum.transport_apply,S.rescale_move,smul_neg]

theorem JointSpectrum.rescale_shift {E : ℝ} (he : 0 < E)
    (x : Momentum) (D : H →L[ℂ] H) :
    (S.rescale e).fullShift E x D = S.fullShift ((e:ℝ)*E) ((e:ℝ)⁻¹ • x) D := by
  rw [(S.rescale e).fullShift_apply he.le,S.rescale_transport,S.rescale_cut,
    S.fullShift_apply (mul_pos e.property.1 he).le]

#print axioms XuGap.rescaled_timelike
#print axioms XuGap.JointSpectrum.rescale_interior
#print axioms XuGap.JointSpectrum.rescale_ground
#print axioms XuGap.JointSpectrum.scaled_spatial
#print axioms XuGap.JointSpectrum.rescale_transport
#print axioms XuGap.JointSpectrum.rescale_shift

end XuGap
