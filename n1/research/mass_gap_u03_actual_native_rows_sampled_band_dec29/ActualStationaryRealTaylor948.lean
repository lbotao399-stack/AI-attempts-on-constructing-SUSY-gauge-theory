import XuGap.ActualStationaryJetReality948
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Real Taylor coefficients of the actual quaternionic stationary
branch retain the SAME antiunitary. This is derivative of an exact
closed real matrix condition, not a projected fitted coefficient. -/
noncomputable section
namespace XuGap.ActualStationaryRealTaylor948
open scoped Matrix Topology
open Filter Matrix
open XuGap.ActualNativeQuaternionicMatrix
open XuGap.ActualStationaryJetReality948
open XuGap.ActualStationaryGeneratedJets948
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {I:Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

omit [DecidableEq I] in
theorem real_closed (J:M) : IsClosed {A:M | jReal J A} := by
  change IsClosed {A:M | A*J=J*A.map star}
  have c1:Continuous (fun A:M=>A*J):=by fun_prop
  have c2:Continuous (fun A:M=>J*A.map star):=by
    apply continuous_const.mul
    exact continuous_id.matrix_map continuous_star
  exact isClosed_eq c1 c2

omit [DecidableEq I] in
theorem derivative_real (J:M) (f:ℝ→M) (x:ℝ) (d:M)
    (h:HasDerivAt f d x) (hx:jReal J (f x))
    (hf:∀ᶠ t in 𝓝[≠] (0:ℝ),jReal J (f (x+t))) :
    jReal J d := by
  have hmem : ∀ᶠ t in 𝓝[≠] (0:ℝ), (t⁻¹ • (f (x+t)-f x)) ∈ {A:M | jReal J A} := by
    filter_upwards [hf] with t ht
    exact jReal_real_smul J _ _ (jReal_sub J _ _ ht hx)
  change d ∈ {A:M | jReal J A}
  exact (real_closed J).mem_of_tendsto (b:=𝓝[≠] (0:ℝ)) h.tendsto_slope_zero hmem

omit [DecidableEq I] in
theorem true_taylor_real (J:M) (f g:ℝ→M) (d:M) (x:ℝ)
    (hf:∀ t,jReal J (f t)) (hg:∀ t,HasDerivAt f (g t) t)
    (hh:HasDerivAt g d x) :
    realJet J (⟨f x,g x,((1/2:ℝ):ℂ) • d⟩:Jet (R:=M)) := by
  have gr (t:ℝ):jReal J (g t):=
    derivative_real J f t (g t) (hg t) (hf t) (Eventually.of_forall (fun s=>hf (t+s)))
  have dr:=derivative_real J g x d hh (gr x) (Eventually.of_forall (fun s=>gr (x+s)))
  exact ⟨hf x,gr x,jReal_real_smul J d (1/2) dr⟩

end XuGap.ActualStationaryRealTaylor948
end

#print axioms XuGap.ActualStationaryRealTaylor948.real_closed
#print axioms XuGap.ActualStationaryRealTaylor948.derivative_real
#print axioms XuGap.ActualStationaryRealTaylor948.true_taylor_real
