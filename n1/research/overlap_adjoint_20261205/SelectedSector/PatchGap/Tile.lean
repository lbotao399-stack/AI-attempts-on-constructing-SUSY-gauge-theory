import PatchGap.Crossing

/-! Geometric alternatives for each active link. Inputs are tree paths, a common weak chart, raw coefficient identities and numerical scale inequalities. No local comparison is a premise. -/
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
variable {W : Windows X (Coordinate n)}

inductive Tile (W : Windows X (Coordinate n)) (data : Data H n m) (a : Label H n m → Coordinate n)
    (U : Config n) (B Kf Kc Kt R : ℕ) (A D t : ℝ) (x : Coordinate n) : Prop where
  | within {g : Site n → SU2} {δ : ℝ} (d : SquareData data a U g B R x A D t δ)
      (corner root : Site n) (h k : List Step)
      (left : endSigned root h = x.1.1)
      (right : endSigned (advance x.1.1 x.1.2) k = root)
      (tree : off W.active root h) (tree' : off W.active (advance x.1.1 x.1.2) k)
      (len : (walk x.1 h k).length ≤ Kt)
      (hl : lifted corner (insideReads root x.1 h k) B) :
      Tile W data a U B Kf Kc Kt R A D t x
  | across {S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]
      {g : Site n → SU2} {δ : ℝ} {p : Predictor n S T J K I} {Q : Config n → SU2}
      (d : SquareData data a U g B R x A D t δ)
      (channel : H) (bond : Link m)
      (factor : noiseFactor data channel ≠ 0) (amount : ((noiseFactor data channel)⁻¹)^2 ≤ A^2)
      (identify : ∀ i z, data.Q channel bond i z = rightRead Q U i z)
      (branch : p.branch U Q) (length : p.Length Kf Kc)
      (inside : price (max Kf Kc)*δ < (p.b.estimate (max Kf Kc)).radius)
      (budget : p.b.cost Kf Kc*δ ≤ D*t)
      (base : ∀ i, near R x (a (noise n channel bond i)))
      (corner : Site n) (h k : List Step)
      (left : endSigned p.start h = x.1.1)
      (right : endSigned (advance x.1.1 x.1.2) k = p.finish)
      (tree : off W.active p.start h) (tree' : off W.active (advance x.1.1 x.1.2) k)
      (len : (walk x.1 h k).length ≤ Kt)
      (hl : lifted corner (p.crossing (walk x.1 h k)) B) :
      Tile W data a U B Kf Kc Kt R A D t x

theorem Tile.patch (q : Tile W data a U B Kf Kc Kt R A D t x) :
    Patch W (rows data) a B Kf Kc Kt R A D t x := by
  cases q with
  | within d c r h k l q a b m f => exact internal d c r h k l q a b m f
  | across d j z n t v b l r e y c h k u f a w i s =>
    exact crossing d j z n t v b l r e y c h k u f a w i s

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.Tile
#print axioms XuGap.PatchGap.Tile.patch
