import LocalRatios.Actual

/-! Link agreement in the actual initial-site metric. Copying from coarse links preserves the available radius in fine units. -/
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

def Within (U V : Config n) (x : Site n) (a : ℝ) :=
  ∀ e : Link n, SourceWeights.dist x e.1 ≤ a → U e = V e

theorem move (p : Within U V x a) (le : SourceWeights.dist x y + b ≤ a) : Within U V y b :=
  fun _ h => p _ ((SourceWeights.triangle _ y _).trans ((add_le_add le_rfl h).trans le))

theorem below (p : Within U V x a) (le : b ≤ a) : Within U V x b :=
  fun _ h => p _ (h.trans le)

theorem origin (p : Within U V x a) (le : 0 ≤ a) (i : Fin 4) : U (x,i) = V (x,i) :=
  p _ ((SourceWeights.dist_self _).le.trans le)

theorem lift {U V : Config m} {x : Site (l*m)}
    (p : Within U V (cell l m (AxialCopies.center l) x) a) :
    Within (copied l (AxialCopies.center l) U) (copied l (AxialCopies.center l) V) x a := by
  intro e he
  have h : SourceWeights.dist (cell l m (AxialCopies.center l) x)
      (cell l m (AxialCopies.center l) e.1) ≤ SourceWeights.dist x e.1 :=
    Nat.cast_le.mpr (SourceWeights.projection l m x e.1)
  simp only [copied,p (cell l m (AxialCopies.center l) e.1,e.2) (h.trans he)]

end
end XuGap.PrimitiveRatios
#print axioms XuGap.PrimitiveRatios.Within
#print axioms XuGap.PrimitiveRatios.move
#print axioms XuGap.PrimitiveRatios.below
#print axioms XuGap.PrimitiveRatios.origin
#print axioms XuGap.PrimitiveRatios.lift
