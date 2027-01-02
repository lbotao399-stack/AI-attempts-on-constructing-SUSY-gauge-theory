import PrimitiveRatios.Transport

/-! The selector quantifies over every plaquette. Beyond the inspection radius the diameter bound settles its test on both fields, including equality. -/
namespace XuGap.PrimitiveRatios
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeSignedRootedPredictor851 ActualNativeLocalGapRow851
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open PatchGap (Plaquette oriented coord)
open AxialCopies (cell copied)
open PhysicalWindows (Coordinate)
open SourceWeights (Lift Row Output Proper Source block acts)
open scoped Matrix.Norms.Operator
variable {l m n cut r : ℕ} [NeZero l] [NeZero m] [NeZero n]
    {U V : Config n} {x y : Site n} {a b ρ Z δ σ : ℝ}
open SourceWeights (radius inspect inspect_nn base_near)
variable {O : Output n} (d : Proper O l ρ Z) {p : Plaquette n} {q : Source n}
  (hδ : 0 < δ) (hσ : 0 < σ)

theorem square (w : Within U V p.1 1) : radius U p = radius V p := by
  have step (i j : Fin 4) : U (advance p.1 i,j) = V (advance p.1 i,j) :=
    w _ (by unfold SourceWeights.dist; exact_mod_cast PatchGap.one_step p.1 i)
  simp only [radius,AxialCopies.face,step,origin w zero_le_one]

omit [NeZero l] in
include d in
theorem curve (w : Within U V (O.base p) 2) (c : Fin 3) :
    O.curve U p c = O.curve V p c := by
  apply congrArg (coord c)
  refine path (p:=O.traversal p) fun e he => w e ?_
  rw [(d.loop p).set] at he
  have r : SourceWeights.dist p.1 e.1 ≤ 1 := by
    unfold SourceWeights.dist
    exact_mod_cast PatchGap.one_away (oriented p) he
  exact (SourceWeights.triangle _ p.1 _).trans (by linarith only [base_near d p,r])

omit [NeZero l] in
include d hδ hσ in
theorem test (w : Within U V (O.base p) (inspect δ σ+4)) :
    O.test δ σ U p ↔ O.test δ σ V p := by
  apply forall_congr'
  intro q
  by_cases h : inspect δ σ ≤ O.separation p q
  · have a := SourceWeights.automatic hδ hσ h
    exact iff_of_true ((SourceWeights.radius_bound U _).trans a)
      ((SourceWeights.radius_bound V _).trans a)
  have e := SourceWeights.triangle (O.base p) (O.base q) q.1
  have g : Within U V q.1 1 := move w (by linarith only [e,d.places p q,base_near d q,not_le.mp h])
  rw [square g]

omit [NeZero l] in
include d hδ hσ in
theorem mask (w : Within U V (O.base q.1) (inspect δ σ+4)) :
    O.mask δ σ U q = O.mask δ σ V q := by
  classical
  have g : Within U V q.1.1 1 := move w (by linarith [base_near d q.1,inspect_nn δ σ])
  simp only [Output.mask,test d hδ hσ w,square g]

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.square
#print axioms XuGap.PrimitiveRatios.curve
#print axioms XuGap.PrimitiveRatios.test
#print axioms XuGap.PrimitiveRatios.mask
