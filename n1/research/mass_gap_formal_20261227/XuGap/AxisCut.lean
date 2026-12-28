import XuGap.CutTurn
import XuGap.WilsonSupport

/-!
# The axes change at energy one preserves every energy projection

Use the inverse rotation on the two external vectors. This gives
a contraction on each cut, including for operator families that
are only known to have integer-cut polynomial growth.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {G : LorentzAction J Λ} (B : AdaptedBoost G 1) {c : ℝ}

omit [CompleteSpace H] in
theorem AdaptedBoost.axis_energy (p : FourMomentum) : (G.momentum B.g p).1 = p.1 := by
  have h := B.map (jointVector p)
  rw [split_joint] at h
  rw [h]
  change boostTime 1 _ = _
  rw [boostTime,B.time]
  change ((p.1 + _) / 1 + 1*(p.1 - _)) / 2 = p.1
  ring

omit [CompleteSpace H] in
theorem AdaptedBoost.axis_cut (c : ℝ) (x : H) :
    J.cut c ((G.motion B.g).W x) = (G.motion B.g).W (J.cut c x) := by
  have h : energySymbol c ∘ G.momentum B.g = energySymbol c := by
    funext p
    simp only [Function.comp_apply,energySymbol,B.axis_energy]
  rw [JointSpectrum.cut,(G.motion B.g).implement _ (energySymbol_bounded _),h]

def AdaptedBoost.axisLeg (c : ℝ) : H →L[ℂ] H :=
  (G.motion B.g).W.symm.toContinuousLinearEquiv.toContinuousLinearMap * J.cut c

omit [CompleteSpace H] in
theorem AdaptedBoost.axis_value (c : ℝ) (v : H) :
    (G.motion B.g).W (B.axisLeg c v) = J.cut c v :=
  (G.motion B.g).W.apply_symm_apply _

omit [CompleteSpace H] in
theorem AdaptedBoost.axis_bound (c : ℝ) : ‖B.axisLeg c‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [← (G.motion B.g).W.norm_map,B.axis_value,one_mul]
  exact (J.cut_band c).apply v

omit [CompleteSpace H] in
theorem AdaptedBoost.axis_finite (c : ℝ) (v : H) :
    FiniteLeg J physicalUnit c (B.axisLeg c v) := by
  apply (G.motion B.g).W.injective
  change (G.motion B.g).W (J.cut (c*1) (B.axisLeg c v)) = _
  rw [mul_one,← B.axis_cut,B.axis_value,← ContinuousLinearMap.mul_apply,J.nested le_rfl]

def AdaptedBoost.axesAt (c : ℝ) : (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ContinuousLinearMap.mulLeftRight ℂ _ (ContinuousLinearMap.adjoint (B.axisLeg c)) (B.axisLeg c)

theorem AdaptedBoost.axes_entry (c : ℝ) (X : H →L[ℂ] H) (u v : H) :
    ⟪u,B.axesAt c X v⟫_ℂ = ⟪B.axisLeg c u,X (B.axisLeg c v)⟫_ℂ :=
  by
    change ⟪u,ContinuousLinearMap.adjoint (B.axisLeg c) (X (B.axisLeg c v))⟫_ℂ = _
    rw [ContinuousLinearMap.adjoint_inner_right]

theorem AdaptedBoost.axes_contract (c : ℝ) (X : H →L[ℂ] H) :
    ‖B.axesAt c X‖ ≤ ‖X‖ := by
  change ‖ContinuousLinearMap.adjoint (B.axisLeg c) * X * B.axisLeg c‖ ≤ _
  apply block_norm _ _ _ _ (B.axis_bound c)
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact B.axis_bound c

theorem PolynomialCut.axes {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {cut : ℝ → E →L[ℂ] (H →L[ℂ] H)} (h : PolynomialCut cut) :
    PolynomialCut (fun c => (B.axesAt c).comp (cut c)) := by
  obtain ⟨m,K,hk,w⟩ := h
  exact ⟨m,K,hk,fun v => ⟨(w v).nonneg,
    fun n => (B.axes_contract _ _).trans ((w v).poly n)⟩⟩

#print axioms XuGap.AdaptedBoost.axis_energy
#print axioms XuGap.AdaptedBoost.axis_cut
#print axioms XuGap.AdaptedBoost.axis_value
#print axioms XuGap.AdaptedBoost.axis_bound
#print axioms XuGap.AdaptedBoost.axis_finite
#print axioms XuGap.AdaptedBoost.axes_entry
#print axioms XuGap.AdaptedBoost.axes_contract
#print axioms XuGap.PolynomialCut.axes

end XuGap
