import XuGap.ChargeJets
import XuGap.SlabWaves
import XuGap.PhysicalSmear
import XuGap.Resolution

/-!
# The measured charge between two finite energies

All sixty-four profiles use Lebesgue measure in the coordinates of
the original sector. The dilation factor is the four-dimensional
Jacobian. No field is evaluated on an unbounded-energy output.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)


def JointSpectrum.pointWave (Y : H →L[ℂ] H) (b d r : ℝ) (x : Momentum) :=
  S.bandWave b (r • x) * Y * S.bandWave d (-(r • x))

theorem JointSpectrum.pointWave_bound (Y : H →L[ℂ] H) (b d r : ℝ) (x : Momentum) :
    ‖S.pointWave Y b d r x‖ ≤ ‖Y‖ :=
  block_norm _ _ _ (S.bandWave_norm _ _) (S.bandWave_norm _ _)

theorem JointSpectrum.pointWave_cont (Y : H →L[ℂ] H) {b d : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (r : ℝ) : Continuous (S.pointWave Y b d r) :=
  (((S.bandWave_cont hb).comp (continuous_const.smul continuous_id)).mul continuous_const).mul
    ((S.bandWave_cont hd).comp (continuous_const.smul continuous_id).neg)

theorem JointSpectrum.wave_back (e : ℝ) (z : Momentum) (u v : H) :
    ⟪u,S.bandWave e z v⟫_ℂ = ⟪S.bandWave e (-z) u,v⟫_ℂ := by
  change ⟪u,S.move z (S.cut e v)⟫_ℂ = ⟪S.move (-z) (S.cut e u),v⟫_ℂ
  rw [S.move_inner,neg_neg,(S.cut_band e).hermitian,
    ← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,
    JointSpectrum.move,(S.U_cut _ _).eq]

theorem JointSpectrum.wave_include {b d : ℝ} (h : d ≤ b) (z : Momentum) (v : H) :
    (S.input b).includeBand (S.bandWave d z v) =
      S.translate z ((S.input d).includeBand v) := by
  apply Subtype.ext
  change S.cut b (S.move z (S.cut d v)) = S.move z (S.cut d v)
  rw [JointSpectrum.move,← ContinuousLinearMap.mul_apply,(S.U_cut _ _).symm.eq,
    ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply (S.cut b),S.larger _ _ h]

variable [CompleteSpace H]

theorem smear_element (f : Profiles Momentum (axis 0)) (U : Momentum → H →L[ℂ] H)
    (hc : Continuous U) {r : ℝ} (hr : 0 < r) (u v : H) :
    ⟪u,smear volume r (f.f 0) U v⟫_ℂ =
      ∫ x, f.f 0 (r⁻¹ • x) * ⟪u,U (r⁻¹ • x) v⟫_ℂ := by
  have hg : Integrable (fun x => f.f 0 x • U x) :=
    ((f.cont 0).smul hc).integrable_of_hasCompactSupport (f.supp 0).smul_right
  let g := fun x => f.f 0 x * ⟪u,U x v⟫_ℂ
  have h := (volume : Measure Momentum).integral_comp_smul_of_nonneg g r⁻¹
    (hR := by positivity)
  have hn : Module.finrank ℝ Momentum = 4 := by simp [Momentum,finrank_euclideanSpace]
  rw [hn,inv_pow,inv_inv] at h
  rw [smear,ContinuousLinearMap.smul_apply,inner_smul_right,operator_inner_integral hg]
  simp only [ContinuousLinearMap.smul_apply,inner_smul_right]
  rw [h,Complex.real_smul]

variable {S} {ι L : Type*} [Group L] [TopologicalSpace L] (X : ContinuumSector S L ι)

theorem ContinuumSector.pointWave_element (a : ι) {b d : ℝ} (h : d ≤ b)
    (r : ℝ) (x : Momentum) (u v : H) :
    ⟪u,S.pointWave (originOp (X.fields.form a) b) b d r x v⟫_ℂ =
      (X.fields.form a).read (r • x) ((S.input b).includeBand u)
        ((S.input d).includeBand v) := by
  simp only [JointSpectrum.pointWave,ContinuousLinearMap.mul_apply]
  rw [S.wave_back,originOp,physicalPoint_element,S.wave_include le_rfl,S.wave_include h,
    X.read_origin]

variable (i : TripleIndex → ι)

def ContinuumSector.boundedCharge (j : HookIdx) (b d r : ℝ) :=
  ∑ p : TripleIndex, smear volume r ((chargeProfile j p).f 0)
    (S.pointWave (originOp (X.fields.form (i p)) b) b d r)

theorem ContinuumSector.boundedCharge_apply (j : HookIdx) {b d r : ℝ}
    (hd : 0 ≤ d) (h : d ≤ b) (hr : 0 < r) (v : H) :
    X.boundedCharge i j b d r v =
      S.cut b (X.fields.localCharge i j r ((S.input d).includeBand v)) := by
  apply ext_inner_left ℂ
  intro u
  rw [← (S.cut_band b).hermitian]
  change _ = ⟪((S.input b).includeBand u : H),
    (X.fields.localCharge i j r ((S.input d).includeBand v) : H)⟫_ℂ
  rw [X.fields.charge_sample i j hr,boundedCharge,ContinuousLinearMap.sum_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [smear_element _ _ (S.pointWave_cont _ (hd.trans h) hd r) hr]
  apply integral_congr_ae
  filter_upwards with x
  rw [chargeProfile_value,X.pointWave_element _ h,smul_inv_smul₀ hr.ne']

theorem ContinuumSector.boundedCharge_bound (j : HookIdx) (b d r : ℝ)
    {M : ℝ} (hm : ∀ p, ‖originOp (X.fields.form (i p)) b‖ ≤ M) :
    ‖X.boundedCharge i j b d r‖ ≤ r^4 * chargeCost j 0 * M := by
  unfold boundedCharge chargeCost
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => smear_bound volume r (chargeProfile j p) 0 _
    (fun x => (S.pointWave_bound _ _ _ _ x).trans (hm p))

#print axioms XuGap.JointSpectrum.pointWave_bound
#print axioms XuGap.JointSpectrum.pointWave_cont
#print axioms XuGap.JointSpectrum.wave_back
#print axioms XuGap.JointSpectrum.wave_include
#print axioms XuGap.smear_element
#print axioms XuGap.ContinuumSector.pointWave_element
#print axioms XuGap.ContinuumSector.boundedCharge_apply
#print axioms XuGap.ContinuumSector.boundedCharge_bound

end XuGap
