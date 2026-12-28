import XuGap.RadialRead

/-!
# The far odd pair only needs the unit energy frame
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

open Real
variable {H L ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {X : ContinuumSector S L ι} {e : GapScale} {m : ℕ} {C : ℝ}
    {Y : ℕ → H →L[ℂ] H} {f : ContDiffBump (0:ℝ)}

variable {w : LiftGrowth (S.cut e) Y m C} {j E : ℝ}
    {D : ℝ → H →L[ℂ] H} {g : L} {R : Spatial ≃ₗᵢ[ℝ] Spatial}


omit [CompleteSpace H] in
theorem LorentzAction.unit_adapted (A : LorentzAction S L) :
    A.Adapted 1 1 (LinearIsometryEquiv.refl ℝ Spatial) := by
  intro p
  rw [A.unitMomentum,spatialAxes_joint,forward_rapidity]
  change p = rapidityMap pole 1 p
  unfold rapidityMap
  simp only [div_one,one_mul]
  ring_nf
  simp

variable (a : LocalColumns X w f) (hf : 4*1*f.rOut ≤ 1)
include a hf in
theorem LocalColumns.endpoint (B : H →L[ℂ] H) (hb : Y 0 = compressed (S.cut e) B) (j : ℝ) :
    Nonempty (OddBoost 1 j (columnBoxCost C m f)
      (fun x => (S.rescale e).fullShift 1 x B)) := by
  have h : X.localWeight e (fun _ => Y 0) Y 1 1 j := by
    intro v u
    simp only [one_div,inv_one,log_one,zero_mul,exp_zero,Complex.ofReal_one,one_mul,
      mul_one,X.action.one]
    rw [((S.cut_band e).hermitian),← ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.mul_apply,w.low]
  have k := a.boost X.action.unit_adapted h zero_lt_one hf
  have t : compressed ((S.rescale e).cut 1) B = Y 0 := by rw [S.rescale_cut,mul_one,hb]
  simpa only [(S.rescale e).fullShift_apply zero_le_one,← t,
    (S.rescale e).recompress] using k

variable {χ : CompactTransfer} {v : Momentum} {R r : ℝ} {W : ℝ → H →L[ℂ] H}

include hf in
theorem ContinuumSector.far_pair (p : TransferPatch χ v R)
    (hw : ∀ e : GapScale, ∃ (Y : ℕ → H →L[ℂ] H) (w : LiftGrowth (S.cut e) Y m C),
      LocalColumns X w f ∧
        Y 0 = compressed (S.cut e) ((↑(exp (log (e:ℝ)⁻¹)^((9:ℝ)/2)) : ℂ) • W e)) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ E : ℝ, 0 < E → E ≤ 1 → ∀ s : ℝ, 0 < s → s ≤ r →
      ‖(S.shellMotion X.ground).filterAt χ.test E s (W E)‖ ≤
        C' * E^((9:ℝ)/2) * s^((3:ℝ)/2) := by
  let F := fun E : ℝ => if h : E ∈ Ioc (0:ℝ) 1 then
    (fun x => (S.rescale ⟨E,h⟩).fullShift 1 x
      ((↑(exp (log E⁻¹)^((9:ℝ)/2)) : ℂ) • W E)) else 0
  apply far_shell_bound (F := F) (j := 3/2) (K := columnBoxCost C m f) p
  · intro E he hu
    apply Classical.choice
    obtain ⟨_,_,ha,hb⟩ := hw ⟨E,he,hu⟩
    dsimp only [F]
    rw [dif_pos (show E ∈ Ioc (0:ℝ) 1 from ⟨he,hu⟩)]
    exact ha.endpoint hf _ hb _
  intro E he hu s _ _
  dsimp only [F]
  rw [dif_pos (show E ∈ Ioc (0:ℝ) 1 from ⟨he,hu⟩)]
  simpa only [mul_one] using (S.scaled_read X.ground ⟨E,he,hu⟩ χ.test zero_lt_one s
    (↑(exp (log E⁻¹)^((9:ℝ)/2)) : ℂ) (W E)).symm

#print axioms XuGap.LorentzAction.unit_adapted
#print axioms XuGap.LocalColumns.endpoint
#print axioms XuGap.ContinuumSector.far_pair

end XuGap
