import XuGap.SplitIntegral
import XuGap.SliceOrbit
import XuGap.LocalTransport
import XuGap.PhysicalLift

/-!
# Scaled waves on the actual incoming and outgoing bands

Spatial momenta in splitPosition have lower indices. Both groups
therefore use the positive Fourier phase.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)

def scaledPosition (e : GapScale) (t : ℝ) (x : Spatial) : Momentum :=
  (e:ℝ)⁻¹ • jointVector (t,x)

theorem scaledPosition_neg (e : GapScale) (t : ℝ) (x : Spatial) :
    scaledPosition e (-t) (-x) = -scaledPosition e t x := by
  change (e:ℝ)⁻¹ • jointVector (-(t,x)) = _
  rw [map_neg,smul_neg]
  rfl

theorem scaledPosition_phase (e : GapScale) (t : ℝ) (x : Spatial) (p : FourMomentum) :
    translationWave (splitPosition (scaledPosition e t x)) p =
      translationWave (t,x) (rescaledMomentum e p) := by
  change timePhase 1 ((e:ℝ)⁻¹ * t * p.1 + ⟪(e:ℝ)⁻¹ • x,p.2⟫_ℝ) =
    timePhase 1 (t * (p.1 / (e:ℝ)) + ⟪x,(e:ℝ)⁻¹ • p.2⟫_ℝ)
  rw [real_inner_smul_left,real_inner_smul_right,div_eq_inv_mul,mul_assoc,
    mul_left_comm (e:ℝ)⁻¹]

theorem JointSpectrum.band_self (j : ℕ) (u v : H) :
    ⟪S.resolution.band j u,v⟫_ℂ = ⟪u,S.resolution.band j v⟫_ℂ := by
  have e : (fun p => star (sliceSymbol j p)) = sliceSymbol j := by
    funext p
    unfold sliceSymbol
    split <;> simp
  exact (S.starLaw (slice_bounded j) u v).trans (by rw [e]; rfl)

theorem JointSpectrum.slice_as_move (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial) :
    S.sliceWave e j t x =
    S.move (scaledPosition e t x) * (S.rescale e).resolution.band j := by
  rw [JointSpectrum.sliceWave,JointSpectrum.move,JointSpectrum.U]
  change _ = _ * S.read (fun p => sliceSymbol j (rescaledMomentum e p))
  rw [← S.mul (translationWave_bounded _) ((slice_bounded j).rescale e)]
  exact congrArg S.read (funext fun p => by rw [scaledPosition_phase]; rfl)

theorem JointSpectrum.move_slice (e : GapScale) (j : ℕ) (z : Momentum) :
    Commute (S.move z) ((S.rescale e).resolution.band j) :=
  S.borel_commute (translationWave_bounded _) ((slice_bounded j).rescale e)

theorem JointSpectrum.slice_as_left (e : GapScale) (j : ℕ) (t : ℝ) (x : Spatial) :
    S.sliceWave e j t x =
    (S.rescale e).resolution.band j * S.move (scaledPosition e t x) := by
  rw [S.slice_as_move,(S.move_slice e j _).eq]

theorem JointSpectrum.slice_bound (e : GapScale) (j : ℕ) (u : H) :
    S.cut ((1+(j:ℝ)) * e) ((S.rescale e).resolution.band j u) =
      (S.rescale e).resolution.band j u := by
  have h : (1+(j:ℝ)) * e = (e:ℝ) * ↑(j+1:ℕ) := by push_cast; ring
  rw [h,← S.rescale_cut,(S.rescale e).intervals _ (Nat.succ_pos j)]
  simp [UnitResolution.slice,ContinuousLinearMap.sum_apply,UnitResolution.diagonal]

def JointSpectrum.sliceInput (e : GapScale) (j : ℕ) (u : H) : S.resolution.smooth :=
  ⟨(S.rescale e).resolution.band j u,(S.same_domain e).le
    ((S.rescale e).resolution.band_smooth j u)⟩

theorem JointSpectrum.slice_origin (e : GapScale) (u : H) :
    S.sliceInput e 0 u = S.lowInput e u :=
  Subtype.ext (congrArg (fun T : H →L[ℂ] H => T u) (S.rescale_origin e))

theorem JointSpectrum.cut_move_band (e : GapScale) (j : ℕ) (z : Momentum) (u : H)
    {E : ℝ} (hE : (1+(j:ℝ)) * e ≤ E) :
    (S.input E).includeBand (S.move z ((S.rescale e).resolution.band j u)) =
      S.translate z (S.sliceInput e j u) := by
  apply Subtype.ext
  change S.cut E (S.move z ((S.rescale e).resolution.band j u)) = S.move z _
  rw [JointSpectrum.move,← ContinuousLinearMap.mul_apply,(S.U_cut (splitPosition z) E).symm.eq,
    ContinuousLinearMap.mul_apply]
  have h := congrArg (S.cut E) (S.slice_bound e j u)
  rw [← ContinuousLinearMap.mul_apply,S.larger _ _ hE] at h
  exact congrArg (S.move z) (h.symm.trans (S.slice_bound e j u))

#print axioms XuGap.scaledPosition_neg
#print axioms XuGap.scaledPosition_phase
#print axioms XuGap.JointSpectrum.band_self
#print axioms XuGap.JointSpectrum.slice_as_move
#print axioms XuGap.JointSpectrum.move_slice
#print axioms XuGap.JointSpectrum.slice_as_left
#print axioms XuGap.JointSpectrum.slice_bound
#print axioms XuGap.JointSpectrum.slice_origin
#print axioms XuGap.JointSpectrum.cut_move_band

end XuGap
