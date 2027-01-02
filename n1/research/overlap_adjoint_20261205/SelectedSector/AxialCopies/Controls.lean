import AxialCopies.Weak
import AxialCopies.Support
import AxialCopies.Lift

/-! Numerical conditions on the block, path ceilings, channel amplitudes and the finitely many connector templates. The flag test uses the given coarse field. -/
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

structure Controls (a : Geometry H l m S T J K I) (d : Terms H l m) (V : Config m)
    (seeds : Finset (ActualNativeFaceSelectorBall851.Site m)) (h : H)
    (F C R B : ℕ) (t δ r A D : ℝ) : Prop where
  odd : l = 2*(l/2)+1
  positive : Positive a h
  lengths : ∀ b, (a.bond h b).Length F C
  size : 8*l+1 + 2*F + C ≤ R
  range : 8*(2*R)+1 ≤ B*l
  period : 2*B+1 < m
  margin : (↑(9*B):ℝ) ≤ 10*r
  flags : bad V δ ⊆ seeds
  nn : 0 ≤ δ
  small : flipCost*(16*(B:ℝ)*δ) ≤ 1
  inside : ∀ b, price (max F C)*(16*(B:ℝ)*δ) < ((a.bond h b).b.estimate (max F C)).radius
  charge : 0 ≤ D*t
  fine : curlCost*(16*(B:ℝ)*δ) ≤ D*t
  connector : ∀ b, (a.bond h b).b.cost F C*(16*(B:ℝ)*δ) ≤ D*t
  direct : d.channel h * d.fine h ≠ 0
  noise : d.channel h * d.noise h ≠ 0
  left : ((d.channel h * d.fine h)⁻¹)^2 ≤ A^2
  right : ((d.channel h * d.noise h)⁻¹)^2 ≤ A^2

variable (u : Controls a d V seeds h F C R B t δ r A D)

include u in
theorem Controls.period_fine : 2*R+1 < l*m := by
  have p := u.period
  have q := u.range
  have k := Nat.mul_lt_mul_of_pos_right (show B < m by omega) (Nat.pos_of_ne_zero (NeZero.ne l))
  rw [Nat.mul_comm m l] at k
  omega

include u in
theorem Controls.root_near (x : Site (l*m)) :
    nativeSupDist (anchor x) (anchor (source l m x)) ≤ 8*(2*R)+1 :=
  ((distance_reverse _ _).trans (root_distance u.odd x)).trans (by have := u.size; omega)

end
end XuGap.AxialCopies
#print axioms XuGap.AxialCopies.Controls
#print axioms XuGap.AxialCopies.Controls.period_fine
#print axioms XuGap.AxialCopies.Controls.root_near
