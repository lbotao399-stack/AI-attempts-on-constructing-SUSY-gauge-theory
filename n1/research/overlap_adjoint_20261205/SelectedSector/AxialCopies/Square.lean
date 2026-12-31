import AxialCopies.Controls

/-! Supply the actual direct rows and one common comparison gauge at a live edge. Its physical crossing bond starts in the parent of the positive edge base. -/
namespace XuGap.AxialCopies
noncomputable section
open scoped BigOperators

open ActualU1AdjointAlgebraU01 ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 ActualNativeAdjointPathLipschitz851
open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
open ActualNativeNonabelianPathStokes948 (transport)
open ActualNativeFaceSelectorBall851 hiding Site
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (parent distance_le distance_self distance_symm distance_add distance_reverse)
variable {l m : ℕ} [NeZero l] [NeZero m] {o : Index}
    {x y : Site (l*m)} {i j : Fin 4}

open ActualNativeSignedRootedPredictor851 ActualNativeCanonicalLiftPath851
variable {z : Site m}

open PhysicalWindows (Coordinate)
open PatchGap (Label Plaquette Predictor Data oriented loop word linear coord)
variable {H S T J K I : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype K] [Fintype I]

open PhysicalWindows (activeSet liveLinks near walk)
open PatchGap (Bond price flipCost curlCost)
open Sprint19
variable {a : Geometry H l m S T J K I} {d : Terms H l m} {V : Config m}
    {tree : Finset (Link (l*m))} {seeds : Finset (ActualNativeFaceSelectorBall851.Site m)}
    {F C R B : ℕ} {t δ r A D : ℝ} {h : H}
    {e : Link (l*m)} {c : Fin 3}

variable (u : Controls a d V seeds h F C R B t δ r A D)

def Controls.square (he : e ∈ liveLinks l m (center l) seeds tree r) (c : Fin 3) :
    PatchGap.SquareData (entries a d V) a.atRow (copied l (center l) V)
      (frame l (center l) V e.1 B) (2*R) (8*(2*R)+1) (e,c) A D t (16*B*δ) where
  channel := h
  factor := u.direct
  amount := u.left
  identify p i z := by rw [direct_row a d V u.positive p]
  base p _ := u.positive.base p
  radius := le_rfl
  nn := width u.nn _
  small := u.small
  charge := u.charge
  budget := u.fine
  test := local_test u.flags u.nn he u.margin u.period u.range c

def bond (l m : ℕ) [NeZero l] [NeZero m] (e : Link (l*m)) : Link m :=
  (cell l m (center l) e.1,e.2)

include u in
theorem Controls.anchor_bond (e : Link (l*m)) (c i : Fin 3) :
    near (8*(2*R)+1) (e,c) (a.atRow (PatchGap.noise (l*m) h (bond l m e) i)) := by
  simp only [near,PatchGap.noise,Function.Embedding.coeFn_mk,Geometry.atRow,
    u.positive.forward,if_true]
  exact u.root_near _

include u in
theorem Controls.start (e : Link (l*m)) :
    (a.bond h (bond l m e)).start = source l m e.1 := u.positive.start _

include u in
theorem Controls.finish (he : crosses l m (center l) e.1 e.2) :
    (a.bond h (bond l m e)).finish = source l m (advance e.1 e.2) := by
  rw [u.positive.finish,source,cell_advance,if_pos he]
  rfl

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.Controls.square
#print axioms XuGap.AxialCopies.bond
#print axioms XuGap.AxialCopies.Controls.anchor_bond
#print axioms XuGap.AxialCopies.Controls.start
#print axioms XuGap.AxialCopies.Controls.finish
