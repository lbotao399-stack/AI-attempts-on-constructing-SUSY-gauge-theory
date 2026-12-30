import PairedWords.CloverBox

/-! Each adjoint covariant difference enlarges the required box by one lattice unit. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {S T : Set (Site n)}
open LatticeMove XuGap.ActualMicroscopicRowsU01
variable {D r : ℕ} {x y z : Site n} {U V : Config n}

theorem local_color (ds : List (Fin 4)) (h : OnLinks (patch x D) U V)
    (hd : 4 + ds.length ≤ D) (ρ σ : Fin 4) (a : Fin 3) :
    ds.foldr (colorDiff U) (fun y b => (curvatureCoord U y ρ σ b : ℂ)) x a =
    ds.foldr (colorDiff V) (fun y b => (curvatureCoord V y ρ σ b : ℂ)) x a := by
  induction ds generalizing D x a with
  | nil => simp only [List.foldr,local_curvature h hd]
  | cons μ ds ih =>
    have hs : 1 + (4 + ds.length) ≤ D := by simp at hd; omega
    have h1 : 1 ≤ D := by omega
    have f := ih (h.smaller (patch_forward _ μ) hs) le_rfl
    have b := ih (h.smaller (patch_back _ μ) hs) le_rfl
    simp only [List.foldr,colorDiff,h.out h1,h.back h1,f,b]

#print axioms PairedWords.local_color

end PairedWords
end
