import PrimitiveRatios.Energy

/-! Both fitted frames and the connector depend only on their actual signed words. The same holds after any one-link variation and hence for the right derivative. -/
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
variable {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
variable (p : PatchGap.Predictor n S T J K I)
    (w : ∀ e ∈ p.links, U e = V e)

include w in
theorem predict : AxialCopies.predict p U = AxialCopies.predict p V := by
  have e (x y : S) (j : J) := path (U:=U) (V:=V) (p:=p.l.list x y j)
    (fun i h => w i (p.left_read x y j h))
  have f (x y : T) (j : K) := path (U:=U) (V:=V) (p:=p.r.list x y j)
    (fun i h => w i (p.right_read x y j h))
  have g (i : I) := path (U:=U) (V:=V) (p:=p.run i)
    (fun l h => w l (p.connector_read i h))
  simp only [AxialCopies.predict,PatchGap.Predictor.matrix,PatchGap.Fan.inputs,e,f,g]

include w in
theorem right (dir : Bool) (c : Fin 3) (z : Coordinate n) :
    PatchGap.rightRead (fun A => AxialCopies.orient dir (AxialCopies.predict p A)) U c z =
    PatchGap.rightRead (fun A => AxialCopies.orient dir (AxialCopies.predict p A)) V c z := by
  have g (t : ℝ) : AxialCopies.predict p (PatchGap.vary U z t) =
      AxialCopies.predict p (PatchGap.vary V z t) :=
    predict p (fun e h => by simp only [PatchGap.vary,w e h])
  simp only [PatchGap.rightRead,PatchGap.slope,predict p w,g]

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.predict
#print axioms XuGap.PrimitiveRatios.right
