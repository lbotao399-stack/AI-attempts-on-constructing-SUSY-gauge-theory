import AxialCopies.Choice

/-! The generated predictor is independent of ties throughout the protected germ. Any rule taking the minimizing branch there gives exactly its original right derivative. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
variable {n : ℕ} [NeZero n]
open Filter Topology PhysicalWindows
open scoped Matrix.Norms.Operator
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

variable (p : PatchGap.Predictor n S T J K I) (V : Config n)
    {Q : Config n → SU2} {g : Site n → SU2} {F C : ℕ} {δ : ℝ}

theorem identical (ok : p.chart V g) (h : p.branch V Q) (z : Coordinate n) :
    (fun t => fundamental (Q (PatchGap.vary V z t))) =ᶠ[𝓝 (0:ℝ)]
      (fun t => fundamental (predict p (PatchGap.vary V z t))) := by
  have h₁ := p.read_germ V z g h ok
  have h₂ := p.read_germ V z g (minimizing p V) ok
  filter_upwards [h₁.symm.trans h₂] with t e
  have k := congrArg (PatchGap.wrap (g p.start)⁻¹ (g p.finish)⁻¹) e
  simpa only [PatchGap.undo_wrap] using k

theorem value (ok : p.chart V g) (h : p.branch V Q) :
    Q V = predict p V := by
  have t := (identical p V ok h ((p.start,0),0)).self_of_nhds
  dsimp only at t
  rw [PatchGap.vary_zero] at t
  exact ActualSU2HaarU01.mat_injective t

theorem tangent (ok : p.WeakPatch V g F C δ) (h : p.branch V Q) :
    PatchGap.rightRead Q V = PatchGap.rightRead (predict p) V := by
  have u := p.ready V g ok
  funext c z
  have b : PatchGap.slope Q V z = PatchGap.slope (predict p) V z := by
    unfold PatchGap.slope
    exact (identical p V u h z).deriv_eq
  rw [PatchGap.rightRead,PatchGap.rightRead,b,value p V u h]

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.identical
#print axioms XuGap.AxialCopies.value
#print axioms XuGap.AxialCopies.tangent
