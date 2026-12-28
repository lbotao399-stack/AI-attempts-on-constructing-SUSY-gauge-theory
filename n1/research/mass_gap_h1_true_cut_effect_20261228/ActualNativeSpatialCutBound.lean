import XuGap.ActualSpatialQuadratic
import XuGap.ActualNativeOrbitIntegral
import XuGap.ActualProbabilityTight
import XuGap.ActualFiniteBandUltralimitJointSpectrum
import XuGap.ActualFiniteBandUltralimitSpectralSandwich
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ i, 0 < e i)
theorem nativeSpatialQuadratic_embed (A : NativeBoundedMap S e)
    (u : ActualUltraPreHilbert U S e he) (μ : Measure FourMomentum) :
    actualSpatialQuadratic (actualJointSpectrum U S e he hp) (A.limit U S e he) μ (embed U S e he u) =
      ∫ z,nativeActualOrbitMatrix U S e he A u z ∂μ := by
  unfold actualSpatialQuadratic actualSpatialMatrix nativeActualOrbitMatrix
  simp_rw [actualJointSpectrum_translation U S e he hp]

theorem nativeSpatialQuadratic_cut_bound (A : NativeBoundedMap S e) (m : ℕ)
    (μ : Measure FourMomentum) [IsProbabilityMeasure μ] (c : ℝ)
    (h : ∀ u : ActualUltraPreHilbert U S e he, (∀ i, S.cut (e i*m) (u.seq.val i)=u.seq.val i) →
      (∀ᶠ i in (U : Filter ℕ), 0 ≤ (∫ z,nativeOrbitMatrix U S e he A u i z ∂μ).re) ∧
      (∀ᶠ i in (U : Filter ℕ), (∫ z,nativeOrbitMatrix U S e he A u i z ∂μ).re ≤ c*‖u.seq.val i‖^2))
    (x : Hilbert U S e he) :
    let P := scaledCut U S e he m (Nat.cast_nonneg m)
    let q := actualSpatialQuadratic (actualJointSpectrum U S e he hp) (A.limit U S e he) μ
    0 ≤ (q (P x)).re ∧ (q (P x)).re ≤ c*‖P x‖^2 := by
  let P := scaledCut U S e he m (Nat.cast_nonneg m)
  let q := actualSpatialQuadratic (actualJointSpectrum U S e he hp) (A.limit U S e he) μ
  change 0 ≤ (q (P x)).re ∧ (q (P x)).re ≤ c*‖P x‖^2
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    have hc : Continuous (fun x => (q (P x)).re) :=
      Complex.continuous_re.comp ((actualSpatialQuadratic_cont _ _ _).comp P.continuous)
    exact (isClosed_le continuous_const hc).inter
      (isClosed_le hc (continuous_const.mul (P.continuous.norm.pow 2)))
  | ih x =>
    change 0 ≤ (q (P (embed U S e he x))).re ∧
      (q (P (embed U S e he x))).re ≤ c*‖P (embed U S e he x)‖^2
    unfold P scaledCut
    rw [mapHilbert_embed]
    let w := mapPoint U S e he (fun n => S.cut (e n*(m:ℝ))) 1
      (fun n => (S.cut_band (e n*(m:ℝ))).contraction)
      (fun _ _ => ⟨m,Nat.cast_nonneg m,fun n v _ => (S.cut_band (e n*(m:ℝ))).idem v⟩) x
    change 0 ≤ (q (embed U S e he w)).re ∧ (q (embed U S e he w)).re ≤ c*‖embed U S e he w‖^2
    have hw (i : ℕ) : S.cut (e i*m) (w.seq.val i)=w.seq.val i := by
      change S.cut (e i*m) (S.cut (e i*m) (x.seq.val i)) = S.cut (e i*m) (x.seq.val i)
      rw [← ContinuousLinearMap.mul_apply,S.nested (le_rfl : e i*(m:ℝ)≤e i*m)]
    obtain ⟨hlo,hhi⟩ := h w hw
    unfold q
    rw [nativeSpatialQuadratic_embed U S e he hp A w μ]
    exact nativeOrbitIntegral_bound U S e he hp A w μ (actual_probability_tight μ) c hlo hhi

theorem actualSpatialQuadratic_auxExtend (A : Hilbert U S e he →L[ℂ] Hilbert U S e he) (m : ℕ)
    (μ : Measure FourMomentum) [IsProbabilityMeasure μ] (c : ℝ)
    (h : ∀ u : ActualUltraPreHilbert U S e he, (∀ i, S.cut (e i*m) (u.seq.val i)=u.seq.val i) →
      0 ≤ (actualSpatialQuadratic (actualJointSpectrum U S e he hp) A μ (embed U S e he u)).re ∧
      (actualSpatialQuadratic (actualJointSpectrum U S e he hp) A μ (embed U S e he u)).re ≤ c*‖embed U S e he u‖^2)
    (x : Hilbert U S e he) :
    let P := scaledCut U S e he m (Nat.cast_nonneg m)
    let q := actualSpatialQuadratic (actualJointSpectrum U S e he hp) A μ
    0 ≤ (q (P x)).re ∧ (q (P x)).re ≤ c*‖P x‖^2 := by
  let P := scaledCut U S e he m (Nat.cast_nonneg m)
  let q := actualSpatialQuadratic (actualJointSpectrum U S e he hp) A μ
  change 0 ≤ (q (P x)).re ∧ (q (P x)).re ≤ c*‖P x‖^2
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    have hc : Continuous (fun x => (q (P x)).re) :=
      Complex.continuous_re.comp ((actualSpatialQuadratic_cont _ _ _).comp P.continuous)
    exact (isClosed_le continuous_const hc).inter
      (isClosed_le hc (continuous_const.mul (P.continuous.norm.pow 2)))
  | ih x =>
    change 0 ≤ (q (P (embed U S e he x))).re ∧
      (q (P (embed U S e he x))).re ≤ c*‖P (embed U S e he x)‖^2
    unfold P scaledCut
    rw [mapHilbert_embed]
    let w := mapPoint U S e he (fun n => S.cut (e n*(m:ℝ))) 1
      (fun n => (S.cut_band (e n*(m:ℝ))).contraction)
      (fun _ _ => ⟨m,Nat.cast_nonneg m,fun n v _ => (S.cut_band (e n*(m:ℝ))).idem v⟩) x
    change 0 ≤ (q (embed U S e he w)).re ∧ (q (embed U S e he w)).re ≤ c*‖embed U S e he w‖^2
    have hw (i : ℕ) : S.cut (e i*m) (w.seq.val i)=w.seq.val i := by
      change S.cut (e i*m) (S.cut (e i*m) (x.seq.val i)) = S.cut (e i*m) (x.seq.val i)
      rw [← ContinuousLinearMap.mul_apply,S.nested (le_rfl : e i*(m:ℝ)≤e i*m)]
    exact h w hw

theorem actualSpatialQuadratic_trueCutExtend
    (A : Hilbert U S e he →L[ℂ] Hilbert U S e he) (m : ℕ)
    (μ : Measure FourMomentum) [IsProbabilityMeasure μ] (c : ℝ)
    (h : ∀ u : ActualUltraPreHilbert U S e he, (∀ i, S.cut (e i*(m+1:ℕ)) (u.seq.val i)=u.seq.val i) →
      0 ≤ (actualSpatialQuadratic (actualJointSpectrum U S e he hp) A μ (embed U S e he u)).re ∧
      (actualSpatialQuadratic (actualJointSpectrum U S e he hp) A μ (embed U S e he u)).re ≤ c*‖embed U S e he u‖^2)
    (x : Hilbert U S e he) (hx : (actualJointSpectrum U S e he hp).cut m x=x) :
    0 ≤ (actualSpatialQuadratic (actualJointSpectrum U S e he hp) A μ x).re ∧
      (actualSpatialQuadratic (actualJointSpectrum U S e he hp) A μ x).re ≤ c*‖x‖^2 := by
  let T := actualJointSpectrum U S e he hp
  have hP := actualAuxCut_right_sandwich U S e he T (actualJointSpectrum_continuous U S e he hp)
    m 1 (Nat.cast_nonneg m) (by norm_num) hp
  have hp' : scaledCut U S e he ((m+1:ℕ):ℝ) (Nat.cast_nonneg _) * T.cut m = T.cut m := by
    simpa only [Nat.cast_add,Nat.cast_one] using hP
  have hx' : scaledCut U S e he (m+1:ℕ) (Nat.cast_nonneg _) x=x := by
    rw [← hx,← ContinuousLinearMap.mul_apply,hp',hx]
  have h' := actualSpatialQuadratic_auxExtend U S e he hp A (m+1) μ c h x
  dsimp only at h'
  rw [hx'] at h'
  exact h'

#print axioms XuGap.ActualUltraPreHilbert.actualSpatialQuadratic_trueCutExtend
#print axioms XuGap.ActualUltraPreHilbert.actualSpatialQuadratic_auxExtend
#print axioms XuGap.ActualUltraPreHilbert.nativeSpatialQuadratic_embed
#print axioms XuGap.ActualUltraPreHilbert.nativeSpatialQuadratic_cut_bound
end ActualUltraPreHilbert
end XuGap
