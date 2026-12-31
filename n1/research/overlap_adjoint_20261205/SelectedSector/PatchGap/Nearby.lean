import PatchGap.Noise

/-! The common weak test around the active link already controls every generated square and every physical predictor input. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeSignedRootedPredictor851 ActualNativeGeneratedFlatGap851
variable {S J : Type} [Fintype S] [Fintype J]
variable {T K I : Type} [Fintype T] [Fintype K] [Fintype I]

open Sprint19 ActualNativeAxialWitnessGenerator851
open ActualNativeFaceSelectorBall851 (nativeSupDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_add distance_reverse)
variable {H X : Type} [Fintype H] {m : ℕ} {U : Config n} {data : Data H n m}
    {x : Coordinate n} {g : Site n → SU2} {B Kf Kc Kt R : ℕ}
    {a : Label H n m → Coordinate n} {A D t δ : ℝ} {Q : Config n → SU2}
    {p : Predictor n S T J K I}

def nearby (x : Coordinate n) (R : ℕ) (V : Config n) (δ : ℝ) :=
  ∀ z : Coordinate n, near R x z → ‖fundamental (V z.1)-1‖ ≤ δ

theorem nearby.square {active : Finset (Coordinate n)} {P : Finset (CurlRead n)}
    {q : Cochain n → ℝ} (h : nearby x R U δ) (s : Stencil active B Kf Kc Kt x.1 P q)
    (radius : 8*B+1 ≤ R) (y : CurlRead n) (hy : y ∈ P) : Weak U (loop y) δ := by
  intro e he
  have a : e.1 ∈ possible (loop y) := List.mem_toFinset.mpr (List.mem_map_of_mem he)
  exact h (e.1,0) ((radius_read s hy a).trans radius)

theorem nearby.bond (h : nearby x R U δ) {tree : List Step} {corner : Site n}
    (hl : lifted corner (p.crossing tree) B) (hc : x.1 ∈ p.crossing tree)
    (radius : 8*B+1 ≤ R) : closeOn U p.links δ :=
  fun e he => h (e,0) ((Predictor.reach (x := x) (z := (e,0)) hl hc he).trans (by omega))

structure SquareData (data : Data H n m) (a : Label H n m → Coordinate n)
    (U : Config n) (g : Site n → SU2) (B R : ℕ) (x : Coordinate n) (A D t δ : ℝ) where
  channel : H
  factor : directFactor data channel ≠ 0
  amount : ((directFactor data channel)⁻¹)^2 ≤ A^2
  identify : ∀ p i z, data.d channel p i z = dCurv U (oriented p) i z
  base : ∀ p i, (a (direct m channel p i)).1.1 = p.1
  radius : 8*B+1 ≤ R
  nn : 0 ≤ δ
  small : flipCost*δ ≤ 1
  charge : 0 ≤ D*t
  budget : curlCost*δ ≤ D*t
  test : nearby x R (gauge g U) δ

theorem SquareData.compare {P : Finset (CurlRead n)} {q : Cochain n → ℝ}
    (d : SquareData data a U g B R x A D t δ) (W : Windows X (Coordinate n))
    (s : Stencil W.active B Kf Kc Kt x.1 P q) (p : CurlRead n) (hp : p ∈ P) :
    Compare W (rows data) a R (fun e => rot (g e.1)) x A D t (PhysicalWindows.face p) :=
  direct_compare W s d.channel d.factor d.amount d.identify d.base d.radius d.small
    d.budget p hp (d.test.square s d.radius p hp)

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.nearby
#print axioms XuGap.PatchGap.nearby.square
#print axioms XuGap.PatchGap.nearby.bond
#print axioms XuGap.PatchGap.SquareData
#print axioms XuGap.PatchGap.SquareData.compare
