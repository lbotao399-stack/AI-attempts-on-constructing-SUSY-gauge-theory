import PrimitiveRatios.Selector

/-! Composition of the fine transported source with its actual coarse energy and selector. The two truncated transports are priced separately in the radius. -/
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

include d in
theorem energy (w : Within U V (O.base q.1) (cut+2)) (c : Fin 3) :
    O.energy cut U q c = O.energy cut V q c := by
  rw [Output.energy,Output.energy]
  split
  · rw [curve d (below w (by simp))]
  refine apply (d.flat _) (below w (by linarith)) c fun j h => curve d ?_
  have g := SourceWeights.prime_reach d h
  have k := Nat.cast_le (α:=ℝ) |>.mpr (Nat.div_le_self cut l)
  exact move w (by linarith)

include d hδ hσ in
theorem selected (w : Within U V (O.base q.1) (cut+inspect δ σ+4)) (c : Fin 3) :
    O.selected cut δ σ U q c = O.selected cut δ σ V q c := by
  rw [Output.selected,Output.selected,mask d hδ hσ (below w (by linarith [Nat.cast_nonneg (α:=ℝ) cut])),
    energy d (below w (by linarith [inspect_nn δ σ]))]

include d hδ hσ in
theorem pull {start : Site (l*n)} {K : Source n → List (Lift (l*n))}
    (odd : l = 2*(l/2)+1)
    (row : Row id start (fun p => AxialCopies.root l (O.base p.1)) K ρ Z)
    (w : Within U V (cell l n (AxialCopies.center l) start) (2*cut+inspect δ σ+4)) (c : Fin 3) :
    block K cut c (copied l (AxialCopies.center l) U) (O.selected cut δ σ U) =
      block K cut c (copied l (AxialCopies.center l) V) (O.selected cut δ σ V) := by
  refine apply row (lift (below w (by linarith [inspect_nn δ σ,Nat.cast_nonneg (α:=ℝ) cut]))) c ?_
  intro p h
  exact selected d hδ hσ (move w (by linarith only [SourceWeights.pull_reach odd row h]))

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.energy
#print axioms XuGap.PrimitiveRatios.selected
#print axioms XuGap.PrimitiveRatios.pull
