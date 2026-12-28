import XuGap.BoostEvent

/-!
# The spectral identity on the entire projected vacuum vector
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E : ℝ}
variable (B : AdaptedBoost A E) (e : GapScale)

theorem AdaptedBoost.push_event (he : 0 < E) (v : H) :
    (A.motion B.g).W (S.interior (E*e) v) =
      (S.rescale e).spatialSpec.P (boostedInterior E) ((A.motion B.g).W v) := by
  change _ = S.read (fun p => spectralEvent (boostedInterior E) (rescaledMomentum e p)) _
  rw [(A.motion B.g).implement _ ((spectralEvent_bounded
    (boostedInterior_measurable he)).rescale e)]
  apply congrArg (A.motion B.g).W
  apply congrArg (fun X : H →L[ℂ] H => X v)
  apply congrArg S.read
  funext p
  by_cases h : jointVector p ∈ timelikeCut (E*e) <;>
    simp [setSymbol,spectralEvent,B.exact_event he,h]

variable [CompleteSpace H]

theorem AdaptedBoost.leg_inverse (z : H) :
    ContinuousLinearMap.adjoint (B.leg e) z =
      S.cut (E*e) ((A.motion B.g).W.symm z) := by
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right,B.leg_value,← (S.cut_band _).hermitian]
  have h := (A.motion B.g).W.inner_map_map (S.cut (E*e) u) ((A.motion B.g).W.symm z)
  rwa [LinearIsometryEquiv.apply_symm_apply] at h

theorem AdaptedBoost.interior_down (he : 0 < E) (X : H →L[ℂ] H)
    (Ω : H) (hv : S.cut 0 Ω = Ω) (hw : (A.motion B.g).W Ω = Ω) :
    (A.motion B.g).W (S.interior (E*e) (B.down e X Ω)) =
      (S.rescale e).spatialSpec.P (boostedInterior E) (X Ω) := by
  change (A.motion B.g).W (S.interior (E*e) (ContinuousLinearMap.adjoint (B.leg e)
    (X (B.leg e Ω)))) = _
  rw [B.leg_value,S.cut_ground hv (mul_pos he e.property.1).le,hw,B.leg_inverse,
    ← ContinuousLinearMap.mul_apply,S.interior_in,B.push_event e he,
    LinearIsometryEquiv.apply_symm_apply]

variable {e} {D Y : ℝ → H →L[ℂ] H}
    {P R : S.resolution.smooth → S.resolution.smooth → ℂ} {j : ℝ}

theorem AdaptedBoost.vacuum (he : 0 < E) (hh : E ≤ 1)
    (h : SliceEntry S e D P) (a' : SliceEntry S e Y R) (k : BoostEntry B j P R)
    (Ω : H) (hv : S.cut 0 Ω = Ω) (hw : (A.motion B.g).W Ω = Ω) :
    (A.motion B.g).W (S.interior (E*e) (sliceTranslate S e D E 0 Ω)) =
      (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) •
        (S.rescale e).spatialSpec.P (boostedInterior E) (Y 1 Ω) := by
  have a := a'.compress 1 one_pos
  rw [one_mul] at a
  rw [sliceTranslate,JointSpectrum.moving,smul_zero,S.transport_zero,h.compress E he,
    B.recover he hh h a' k,a,ContinuousLinearMap.smul_apply,map_smul,map_smul,
    B.interior_down e he _ Ω hv hw]

#print axioms XuGap.AdaptedBoost.push_event
#print axioms XuGap.AdaptedBoost.leg_inverse
#print axioms XuGap.AdaptedBoost.interior_down
#print axioms XuGap.AdaptedBoost.vacuum

end XuGap
