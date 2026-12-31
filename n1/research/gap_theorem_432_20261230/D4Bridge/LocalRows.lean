import D4Bridge.PhysicalParity
import XuGap.ActualWardLocalityScaledRoster

/-! Original spacelike commutation at the exact inverse scale.
The weak Ward hypothesis is used only on a translated compact test. -/

noncomputable section

open MeasureTheory Filter Topology Set Metric

open scoped SchwartzMap InnerProductSpace FourierTransform

namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)

variable {η : ℝ} {f : SpaceTest} (hf : LocalTest η f)

theorem scaled_apart {x y : Momentum} {η s : ℝ} (hs : 0 < s)
    (h : apart (closedBall x η) (closedBall y η)) :
    apart (closedBall (s⁻¹ • y) (η / s)) (closedBall (s⁻¹ • x) (η / s)) := by
  have aux {u b : Momentum} (hu : u ∈ closedBall (s⁻¹ • b) (η/s)) :
      s • u ∈ closedBall b η := by
    rw [mem_closedBall,dist_eq_norm] at hu ⊢
    have hd : s • (u - s⁻¹ • b) = s • u - b := by rw [smul_sub,smul_inv_smul₀ hs.ne']
    rw [← hd,norm_smul,Real.norm_of_nonneg hs.le,mul_comm]
    exact (le_div_iff₀ hs).mp hu
  intro u hu v hv
  have hz := h _ (aux hv) _ (aux hu)
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg hs.le,norm_sub_rev v u,
    PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_sub,mul_pow,mul_pow,sub_sq_comm (v 0) (u 0),mul_left_comm] at hz
  exact lt_of_mul_lt_mul_left hz (sq_nonneg s)

theorem local_smear {η : ℝ} {g : SpaceTest} (hg : LocalTest η g) (y : Momentum)
    (w : WardLocality X.fields) (z : ℂ) :
    let A := S.shiftCore y (X.fields.smear a g).act
    A ∈ actualLocalLinearRow X.fields (closedBall y η) (X.fields.parity a) ∧
    gradedDiff (X.fields.susy.spin z) A (X.fields.parity a) ∈
      actualLocalLinearRow X.fields (closedBall y η) (!X.fields.parity a) := by
  have hc := compact_of_local hg
  have h1 := actualTestShift_compact g hc y
  have h2 := actualContinuumSmear_shift_tsupport g y (r := η) (by
    intro u hu
    rw [mem_closedBall,dist_zero_right]
    exact (actualCoordinate_norm u).trans (hg hu).le)
  dsimp only
  rw [← actualContinuumSmear_shift X a g hc y]
  exact ⟨Submodule.subset_span ⟨a,_,h1,h2,rfl,rfl⟩,
    actualWardLocality_localLinear X.fields w z _ _ a _ h1 h2 rfl⟩

end XuGap.NativeSchwartz
