import XuGap.NativeMagneticNeutralLift947
import XuGap.MagneticDiracGreen947
namespace XuGap.NativeMagneticGroundReaders947
noncomputable section
open MeasureTheory
open scoped InnerProductSpace BigOperators
open XuGap.MagneticSpin947 XuGap.MagneticGroundCover947 XuGap.MagneticGroundFrameActual947
open XuGap.MagneticGroundNull947 XuGap.MagneticDiracGreen947 XuGap.MagneticCoverDescent947
open XuGap.MagneticMixedDerivatives947 XuGap.MagneticDiracAnticommutator947
open XuGap.MagneticPhysicalSeam947 XuGap.MagneticNegativeFlux947 XuGap.MagneticLandauNormIdentity947

/-- Every original charged positive ground row annihilates each
unperturbed Dirac plane in the physical same-measure inner
product; this is the exact projected equation used for neutral lift. -/
theorem ground_reader_zero_D (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=phase 1 2 i x • f x)
    (i j:Fin 4) (hij:(i=0∧j=1)∨(i=2∧j=3)) :
    (∫ z,⟪descend (positiveGroundCover 1 2 (by norm_num) (by norm_num) (0,0)) z,
      descend (D 1 2 i j f) z⟫_ℂ ∂(magMeasure.prod magMeasure))=0 := by
  let G:=positiveGroundCover 1 2 (by norm_num) (by norm_num) (0,0)
  have hG : ContDiff ℝ 1 G:=(positiveGroundCover_contDiff_two 1 2 (by norm_num) (by norm_num) (0,0)).of_le (by norm_num)
  have hGs:=positiveGroundCover_seam 1 2 (by norm_num) (by norm_num) (0,0)
  have hGs1 (x:MagCoord):G (x+e 1)=G x:=by simpa [G,phase] using hGs 1 x
  have hGs3 (x:MagCoord):G (x+e 3)=G x:=by simpa [G,phase] using hGs 3 x
  have hs1 (x:MagCoord):f (x+e 1)=f x:=by simpa [phase] using hs 1 x
  have hs3 (x:MagCoord):f (x+e 3)=f x:=by simpa [phase] using hs 3 x
  have h:=cover_D_green 1 2 i j G f hG hf hGs1 hGs3 hs1 hs3
    (fun _ x=>hGs 0 x) (fun _ x=>hs 0 x) (fun _ x=>hGs 2 x) (fun _ x=>hs 2 x)
  have hz (x:MagCoord):D 1 2 i j G x=0:=by
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (positiveGroundCover_null 1 2 (by norm_num) (by norm_num) (0,0) x).1
    · exact (positiveGroundCover_null 1 2 (by norm_num) (by norm_num) (0,0) x).2
  have he : (D 1 2 i j G)=0:=funext hz
  rw [he] at h
  have hz' (z:HaarRect):descend (0:MagCoord→Spin) z=0:=rfl
  simpa [hz'] using h

theorem negative_ground_reader_zero_D (f:MagCoord→Spin) (hf:ContDiff ℝ 1 f)
    (hs:∀ i x,f (x+e i)=negativePhase 1 2 i x • f x)
    (i j:Fin 4) (hij:(i=0∧j=1)∨(i=2∧j=3)):
    (∫ z,⟪descend (negativeGroundCover 1 2 (by norm_num) (by norm_num) (0,0)) z,
      descend (negativeD 1 2 i j f) z⟫_ℂ ∂(magMeasure.prod magMeasure))=0:=by
  let F:=spinJ ∘ f
  let G:=positiveGroundCover 1 2 (by norm_num) (by norm_num) (0,0)
  have hF : ContDiff ℝ 1 F:=(spinJ_contDiff 1).comp hf
  have hsF:=spinJ_negative_seam 1 2 f hs
  have h0:=ground_reader_zero_D F hF hsF i j hij
  have hD (z:HaarRect):descend (D 1 2 i j F) z=spinJ (descend (negativeD 1 2 i j f) z):=by
    unfold descend F
    exact spinJ_negative_D 1 2 i j f _ ((hf.differentiable (by norm_num)) _)
  have hR (z:HaarRect):⟪descend (negativeGroundCover 1 2 (by norm_num) (by norm_num) (0,0)) z,
      descend (negativeD 1 2 i j f) z⟫_ℂ =
      -star ⟪descend G z,descend (D 1 2 i j F) z⟫_ℂ := by
    rw [hD]
    change ⟪spinJ (descend G z),descend (negativeD 1 2 i j f) z⟫_ℂ=_
    have h:=spinJ_inner (descend G z) (spinJ (descend (negativeD 1 2 i j f) z))
    rw [spinJ_sq,inner_neg_right] at h
    rw [←h,neg_neg]
  simp_rw [hR]
  rw [integral_neg]
  change -(∫ z,(starRingEnd ℂ) ⟪descend G z,descend (D 1 2 i j F) z⟫_ℂ ∂(magMeasure.prod magMeasure))=0
  rw [integral_conj]
  change (∫ z,⟪descend G z,descend (D 1 2 i j F) z⟫_ℂ ∂(magMeasure.prod magMeasure))=0 at h0
  rw [h0]
  simp

end
end XuGap.NativeMagneticGroundReaders947
#print axioms XuGap.NativeMagneticGroundReaders947.ground_reader_zero_D
#print axioms XuGap.NativeMagneticGroundReaders947.negative_ground_reader_zero_D
