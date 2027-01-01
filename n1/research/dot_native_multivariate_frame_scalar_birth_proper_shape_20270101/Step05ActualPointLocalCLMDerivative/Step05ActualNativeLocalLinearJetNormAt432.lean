import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

/-! A local finite-occurrence field pullback pays no physical-period
factor. The exact numbered occurrences (including repeated stored-link
labels) remain in the fixed local input. This is a receiver for the
actual physical bond formula, not an assertion of its local representation. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators Topology
open Filter

theorem rawTopNativeLocalLinearJetPullbackAt432
    {Y X F:Type}[NormedAddCommGroup Y][NormedSpace ℝ Y]
    [NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup F][NormedSpace ℝ F]
    (P:Y→L[ℝ]X)(f:X→F)(x:Y)(k:ℕ)(hf:ContDiffAt ℝ k f (P x)):
    iteratedFDeriv ℝ k (f∘P) x=(iteratedFDeriv ℝ k f (P x)).compContinuousLinearMap (fun _=>P):=by
  have hfc:ContDiffWithinAt ℝ k f Set.univ (P x):=hf.contDiffWithinAt
  obtain ⟨u,hu,h0,hs⟩:=hfc.contDiffOn' (m:=k) le_rfl (by simp)
  have hOn:ContDiffOn ℝ k f u:=by simpa using hs
  have hu':IsOpen (P ⁻¹' u):=hu.preimage P.continuous
  have hp0:P x∈u:=by simpa using h0
  have hh:=P.iteratedFDerivWithin_comp_right hOn hu.uniqueDiffOn hu'.uniqueDiffOn hp0 (i:=k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hu' hp0,iteratedFDerivWithin_of_isOpen _ hu hp0] at hh
  exact hh

theorem rawTopNativeLocalLinearJetNormAt432
    {Y X F:Type}[NormedAddCommGroup Y][NormedSpace ℝ Y]
    [NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup F][NormedSpace ℝ F]
    (P:Y→L[ℝ]X)(hP:‖P‖≤1)(f:X→F)(x:Y)(k:ℕ)(hf:ContDiffAt ℝ k f (P x)):
    ‖iteratedFDeriv ℝ k (f∘P) x‖≤‖iteratedFDeriv ℝ k f (P x)‖:=by
  rw [rawTopNativeLocalLinearJetPullbackAt432 P f x k hf]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Fintype.card_fin,mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)


end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLocalLinearJetNormAt432
