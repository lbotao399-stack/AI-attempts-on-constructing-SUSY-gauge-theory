import PatchGap.Range
import PatchGap.Return
import PatchGap.Roster

/-! The direct row of each generated square is now supplied by the actual ordered plaquette derivative. Its color weights include the original signed coefficient. -/
namespace XuGap.PatchGap
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 PhysicalWindows
open scoped Matrix.Norms.Operator
open NormedSpace
variable {n : ℕ}

open ActualNativeAdditiveAxialCurl851 ActualNativeLocalGapRow851
variable [NeZero n]

open ActualNativeAxialWitnessGenerator851 ActualNativeGeneratedFlatGap851
  ActualNativeSignedRootedPredictor851
variable {B Kf Kc Kt : ℕ} {active : Finset (Coordinate n)} {e : Link n}
    {P : Finset (CurlRead n)} {Q : Cochain n → ℝ}

open ActualNativeFaceSelectorBall851 (nativeSupDist)
open ActualStoredFaceSelectorPrice851 (anchor)
open OccupiedCover (distance_self distance_add distance_symm distance_reverse)

open Sprint19
variable {H I : Type} [Fintype H] {m : ℕ} {U : Config n} {data : Data H n m}
    {x : Coordinate n} {g : Site n → SU2} {R : ℕ}
    {a : Label H n m → Coordinate n} {A D t δ : ℝ}

theorem direct_compare (W : Windows I (Coordinate n)) (h : Stencil active B Kf Kc Kt x.1 P Q)
    (channel : H) (factor : directFactor data channel ≠ 0)
    (amount : ((directFactor data channel)⁻¹)^2 ≤ A^2)
    (identify : ∀ p i z, data.d channel p i z = dCurv U (oriented p) i z)
    (base : ∀ p i, (a (direct m channel p i)).1.1 = p.1)
    (radius : 8*B+1 ≤ R)
    (small : flipCost*δ ≤ 1) (budget : curlCost*δ ≤ D*t)
    (p : CurlRead n) (hp : p ∈ P) (localU : Weak (gauge g U) (loop p) δ) :
    Compare W (rows data) a R (fun e => rot (g e.1)) x A D t (PhysicalWindows.face p) := by
  let f := positive p (ordered_patch h _ hp)
  refine mix (direct m channel f) _ ((g x.1.1)⁻¹*g p.1) x.2 (dCurv U p) factor amount
    ?_ ?_ ?_ ?_
  · intro i
    unfold near
    rw [base]
    exact (radius_square h hp).trans (by omega)
  · intro i z
    rw [direct_entry,identify]
    rfl
  · intro z _ _
    exact (local_estimate g U z x localU small).trans budget
  intro z _ hz
  have no : z.1 ∉ possible (loop p) := fun y => hz ((radius_read h hp y).trans radius)
  rw [local_support g z x no]
  exact Finset.sum_eq_zero fun i _ => by rw [dCurv_zero _ _ _ _ no,mul_zero]

end
end XuGap.PatchGap
#print axioms XuGap.PatchGap.direct_compare
