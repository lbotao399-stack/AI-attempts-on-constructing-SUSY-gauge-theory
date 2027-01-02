import SignedRows.RoutedMatrices

/-! The number of walks needed for an occurrence stays two at all orders of the Neumann series. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualFiniteSU2OverlapU01 ActualNativeSignedRootedPredictor851
  ActualNativePathEdit948 ActualNativeCanonicalLiftPath851 ActualNativeGroupedPathPrice851
  ActualCanonicalCovariantProduct851 ActualStoredFaceSelectorPrice851
open ActualNativeFaceSelectorBall851 hiding Site
variable {m : ℕ} [NeZero m]
variable {Ω I J K : Type} {α : ℝ} {U : Ω → Config m}
  {X : I → Site m} {Y : J → Site m} {Z : K → Site m}
  {A B : Paths Ω α I J} {C : Paths Ω α J K}

theorem routes.series [Fintype J] [Fintype K] {E : I → Paths Ω α J K} {v : I → ℝ}
    (hv : Summable v) (h : ∀ k, (E k).both (v k)) (r : ∀ k, routes U Y Z (E k)) :
    routes U Y Z (Paths.series E hv h) :=
  fun i j => routed.collect (fun k => r k i j) (Paths.series_summable E hv h i j)

variable [Fintype I] [DecidableEq I] {E : Paths Ω α I I}

theorem routes.power (r : routes U X X E) (k : ℕ) : routes U X X (E.power k) := by
  induction k with
  | zero => exact routes.unit
  | succ k ih => exact r.mul ih

theorem routes.remainder (r : routes U X X E) {q : ℝ} (hq : 0 ≤ q) (lt : q < 1)
    (hE : E.both q) (k : ℕ) : routes U X X (E.remainder hq lt hE k) :=
  routes.series (E := fun j => E.power (j+k)) (scalar_remainder hq lt k).summable
    (fun j => E.power_both hq hE (j+k)) (fun j => r.power (j+k))

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.routes.series
#print axioms XuGap.SignedRows.routes.power
#print axioms XuGap.SignedRows.routes.remainder
