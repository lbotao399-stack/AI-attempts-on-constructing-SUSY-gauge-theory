import D4Bridge.SquareGraph

/-! Conjugating the test in the one physical square estimate suffices
for the backward action. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (S : JointSpectrum H)
    (e : ℕ → ℝ) (D : ℕ → ℕ → ℕ → H →L[ℂ] H)
    (he : ∀ i, 0 < e i)
    {C : ℝ} {p : ℕ} (hD : Raw S e D C p)
    (U : Ultrafilter ℕ)

open scoped ComplexConjugate

theorem conjugated_local {η : ℝ} {f : SpaceTest} (hf : LocalTest η f) :
    LocalTest η (conjugated f) := by
  apply Set.Subset.trans _ hf
  apply closure_mono
  intro x hx h
  apply hx
  rw [conjugated_apply,h,map_zero]

theorem conjugated_twice (f : SpaceTest) : conjugated (conjugated f) = f := by
  ext x
  rw [conjugated_apply,conjugated_apply,starRingEnd_self_apply]

include he in
theorem opposite_order (h : SquareOrder S e D U) : SquareOrder S e (opposite D) U := by
  intro f hf
  obtain ⟨A,hA,ha⟩ := h _ (conjugated_local hf)
  refine ⟨A,hA,fun n hn => ?_⟩
  filter_upwards [ha n hn] with i hi
  have eq := sample_adjoint S e D he (conjugated f) n n i
  rw [conjugated_twice] at eq
  rw [← eq]
  exact (ContinuousLinearMap.adjoint.norm_map _).le.trans hi

theorem square_pair (h : SquareOrder S e D U) (f : SpaceTest) (hf : LocalTest 1 f)
    (F G : ℕ → Module.End ℂ S.resolution.smooth)
    (formal : ∀ (i : ℕ) (x y : S.resolution.smooth), ⟪(F i x:H),(y:H)⟫_ℂ = ⟪(x:H),(G i y:H)⟫_ℂ)
    (hF : Identifies S e D f F) :
    let P := realizedPair S e D f F he hD G formal hF
    let T := actualJointSpectrum U S e (fun i => (he i).le) he
    EnergyRegular (actualN T) (P.act U S e (fun i => (he i).le) he) ∧
      EnergyRegular (actualN T) (P.back U S e (fun i => (he i).le) he) := by
  let P := realizedPair S e D f F he hD G formal hF
  exact ⟨identified_graph S e D he hD U h f hf
    (actualOriginalNativeBlocks S e (fun i => (he i).le) F P.hF P.hFt) P.hB hF,
    identified_graph S e (opposite D) he (raw_opposite S e D hD) U
      (opposite_order S e D he U h) _ (conjugated_local hf)
      (actualOriginalNativeBlocks S e (fun i => (he i).le) G P.hG P.hGt) P.hD
      (identifies_adjoint S e D he f F hF G formal)⟩

#print axioms XuGap.NativeSchwartz.conjugated_local
#print axioms XuGap.NativeSchwartz.conjugated_twice
#print axioms XuGap.NativeSchwartz.opposite_order
#print axioms XuGap.NativeSchwartz.square_pair
end XuGap.NativeSchwartz
