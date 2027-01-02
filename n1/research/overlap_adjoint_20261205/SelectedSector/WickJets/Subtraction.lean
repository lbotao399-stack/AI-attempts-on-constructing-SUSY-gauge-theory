import WickJets.Transport
import WickJets.Loss

/-! The signed line through the intermediate site and the canonical line of the sum are differentiated before use of the small plaquette bound. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open GroupedPaths ActualNativeSignedRootedPredictor851 ActualNativePathEdit948
  ActualNativeCanonicalLiftPath851
open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
  ActualNativeSignedPathStokes948 ActualNativeSameLiftSeam851 ActualNativeAdjointPathLipschitz851
  ActualNativeGroupedPathPrice851 ActualCanonicalCovariantProduct851
open scoped Matrix.Norms.L2Operator
variable {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K n : ℕ} [NeZero n] {u : E} {D α β δ : ℝ} {U : Ω → Config n}
open ActualNativeSignedPathSeam948
variable (V : Links U K u D) (z : Ω) (a : E) (x : Site n)
variable (hd : 0 ≤ D) (v w : LiftVector) (f g : ℂ) (i j : Fin 3)

theorem triangle :
    steps (v+w) ≤ steps v + steps w := by
  have e : (canonicalRoute (v+w)).length ≤ (canonicalRoute v).length+(canonicalRoute w).length := by
    rw [canonicalRoute_length,canonicalRoute_length,canonicalRoute_length,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => Int.natAbs_add_le (v k) (w k)
  unfold steps
  exact_mod_cast e

include hd in
theorem Links.difference :
    priced K a (D*(steps v+steps w)) (‖f*g‖*(1+1))
      (fun t => actualProductDefect (V.field z t) x v w f g i j) := by
  have left := V.route z a x (canonicalRoute v ++ canonicalRoute w) i j
  rw [List.length_append,Nat.cast_add] at left
  have right := (V.route z a x (canonicalRoute (v+w)) i j).enlarge
    (mul_nonneg hd (steps_nn _)) (mul_le_mul_of_nonneg_left (triangle v w) hd)
    zero_le_one le_rfl
  have h := (constant K a (f*g)).mul (left.sub right)
  rw [zero_add] at h
  exact h

theorem Links.difference_measurable :
    Measurable (fun z => actualProductDefect (V.field z a) x v w f g i j) :=
  measurable_const.mul ((V.route_measurable a x (canonicalRoute v ++ canonicalRoute w) i j).sub
    (V.route_measurable a x (canonicalRoute (v+w)) i j))

end
end XuGap.WickJets
#print axioms XuGap.WickJets.triangle
#print axioms XuGap.WickJets.Links.difference
#print axioms XuGap.WickJets.Links.difference_measurable
