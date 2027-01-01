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

theorem rawTopNativeLocalLinearJetPullback432
    {Y X F:Type}[NormedAddCommGroup Y][NormedSpace ℝ Y]
    [NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup F][NormedSpace ℝ F]
    (P:Y→L[ℝ]X)(f:X→F)(k:ℕ)(hf:ContDiffAt ℝ k f 0):
    iteratedFDeriv ℝ k (f∘P) 0=(iteratedFDeriv ℝ k f 0).compContinuousLinearMap (fun _=>P):=by
  have hfc:ContDiffWithinAt ℝ k f Set.univ 0:=hf.contDiffWithinAt
  obtain ⟨u,hu,h0,hs⟩:=hfc.contDiffOn' (m:=k) le_rfl (by simp)
  have hOn:ContDiffOn ℝ k f u:=by simpa using hs
  have hu':IsOpen (P ⁻¹' u):=hu.preimage P.continuous
  have hp0:P 0∈u:=by simpa using h0
  have hh:=P.iteratedFDerivWithin_comp_right hOn hu.uniqueDiffOn hu'.uniqueDiffOn hp0 (i:=k) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hu' hp0,iteratedFDerivWithin_of_isOpen _ hu hp0] at hh
  simpa only [map_zero] using hh

theorem rawTopNativeLocalLinearJetNorm432
    {Y X F:Type}[NormedAddCommGroup Y][NormedSpace ℝ Y]
    [NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup F][NormedSpace ℝ F]
    (P:Y→L[ℝ]X)(hP:‖P‖≤1)(f:X→F)(k:ℕ)(hf:ContDiffAt ℝ k f 0):
    ‖iteratedFDeriv ℝ k (f∘P) 0‖≤‖iteratedFDeriv ℝ k f 0‖:=by
  rw [rawTopNativeLocalLinearJetPullback432 P f k hf]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Fintype.card_fin,mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)

theorem rawTopNativeLocalLinearJetAbsent432
    {Y X F:Type}[NormedAddCommGroup Y][NormedSpace ℝ Y]
    [NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup F][NormedSpace ℝ F]
    (P:Y→L[ℝ]X)(f:X→F)(k:ℕ)(hf:ContDiffAt ℝ k f 0)
    (v:Fin k→Y)(j:Fin k)(hj:P (v j)=0):
    iteratedFDeriv ℝ k (f∘P) 0 v=0:=by
  rw [rawTopNativeLocalLinearJetPullback432 P f k hf]
  change iteratedFDeriv ℝ k f 0 (fun i=>P (v i))=0
  exact ContinuousMultilinearMap.map_coord_zero _ j hj

section
variable {S O:Type}[Fintype S][Fintype O]
/-- Exact ordered occurrence projection from the real full field.
A noninjective descriptor is intentional: repeated occurrences retain
their separate slots and the sup norm does not count multiplicity. -/
def rawTopNativeOccurrenceProjection432 (d:O→S):(S→ℝ)→L[ℝ](O→ℝ):=
  (LinearMap.toContinuousLinearMap {
    toFun := fun a o=>a (d o)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl })

theorem rawTopNativeOccurrenceProjectionNorm432(d:O→S):
    ‖rawTopNativeOccurrenceProjection432 d‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro a
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro o
  exact norm_le_pi_norm a (d o)

theorem rawTopNativeOccurrenceProjectionAbsent432 [DecidableEq S](d:O→S)(s:S)(h:∀o,d o≠s):
    rawTopNativeOccurrenceProjection432 d (Pi.single s (1:ℝ))=0:=by
  funext o
  change (Pi.single s (1:ℝ):S→ℝ) (d o)=0
  simp [Pi.single_apply,Ne.symm (h o)]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeLocalLinearJetPullback432
#print axioms Step17Source.Occupied.Marked.rawTopNativeLocalLinearJetNorm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeLocalLinearJetAbsent432
#print axioms Step17Source.Occupied.Marked.rawTopNativeOccurrenceProjectionNorm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeOccurrenceProjectionAbsent432
