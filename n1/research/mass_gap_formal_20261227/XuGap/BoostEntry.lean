import XuGap.BoostCompression

/-!
# A boost law at one point controls the whole mixed orbit

The laboratory form P and the fixed rotated form R may be distinct.
The energy comparison justifies inserting the unit cut on each leg.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {L : Type} [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {A : LorentzAction S L} {E : ℝ}
variable [CompleteSpace H]

def SliceEntry (S : JointSpectrum H) (e : GapScale) (D : ℝ → H →L[ℂ] H)
    (P : S.resolution.smooth → S.resolution.smooth → ℂ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ u v, ⟪u,D b v⟫_ℂ =
    P ((S.input (b*e)).includeBand u) ((S.input (b*e)).includeBand v)

def BoostEntry (B : AdaptedBoost A E) (j : ℝ)
    (P R : S.resolution.smooth → S.resolution.smooth → ℂ) : Prop :=
  ∀ u v, R (A.transform B.g u) (A.transform B.g v) =
    (↑(Real.exp (Real.log (1/E)*j)) : ℂ) * P u v

variable {e : GapScale} {D Y : ℝ → H →L[ℂ] H}
    {P R : S.resolution.smooth → S.resolution.smooth → ℂ}
    {j : ℝ} (B : AdaptedBoost A E)

omit [CompleteSpace H] in
theorem SliceEntry.compress (h : SliceEntry S e D P) (b : ℝ) (hb : 0 < b) :
    compressed (S.cut (b*e)) (D b) = D b := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [compressed,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ← (S.cut_band _).hermitian,h b hb,h b hb,S.include_twice le_rfl,S.include_twice le_rfl]

theorem AdaptedBoost.recover (he : 0 < E) (hh : E ≤ 1)
    (h : SliceEntry S e D P) (a' : SliceEntry S e Y R) (k : BoostEntry B j P R) :
    D E = (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) •
      B.down e (compressed (S.cut e) (Y 1)) := by
  have a := a'.compress 1 one_pos
  rw [one_mul] at a
  rw [a]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.smul_apply,inner_smul_right,B.down_value,a' 1 one_pos,one_mul,
    B.leg_value,B.leg_value,B.input he hh,B.input he hh,k,h E he,Complex.ofReal_inv,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

def sliceTranslate (S : JointSpectrum H) (e : GapScale) (D : ℝ → H →L[ℂ] H)
    (b : ℝ) := S.moving (D b) (b*e) (e:ℝ)⁻¹

theorem AdaptedBoost.full (he : 0 < E) (hh : E ≤ 1)
    (h : SliceEntry S e D P) (a' : SliceEntry S e Y R) (k : BoostEntry B j P R) (x : Momentum) (y : Spatial) :
    sliceTranslate S e D E (x + B.pull y) = (↑((Real.exp (Real.log (1/E)*j))⁻¹) : ℂ) •
      S.transport ((e:ℝ)⁻¹ • x) (B.down e (S.spatialSlice e Y y 0)) := by
  have ha : A.position B.g ((e:ℝ)⁻¹ • B.pull y) = (e:ℝ)⁻¹ • spaceVector y := by
    rw [map_smul,pull,LinearEquiv.apply_symm_apply]
  rw [S.spatial_origin,← ha,B.slide,sliceTranslate,JointSpectrum.moving,
    smul_add,S.transport_add,h.compress E he,B.recover he hh h a' k,map_smul,map_smul]

#print axioms XuGap.SliceEntry.compress
#print axioms XuGap.AdaptedBoost.recover
#print axioms XuGap.AdaptedBoost.full

end XuGap
