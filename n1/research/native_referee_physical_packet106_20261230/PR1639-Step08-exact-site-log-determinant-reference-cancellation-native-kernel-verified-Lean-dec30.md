Exact pinned Lean v4.32 trust-zero warningsAsError exit0 two standard-three-axiom reports. Exact native kernel from author trace-power determinant identity (supplied explicit hdet) and summable site terms: exp sum site-log=κ^dim det; normalized path subtracting reference sum at K0=I gives L0=0, continuous L, exact exp L(t)=det K_t by algebraic reference cancellation. Same exact formula as author Decay.logTerm under A=1−κK. Actual author wrapper supplying det_log and norm_power summability still separate, earlier heavy import timed out. Combined with strict geometric-series continuity donor pays actual native mathematical mechanism. Exact source/log:
128a95eb233e10897570f5a08236ad039b8018dcef69f67dffede300efafe280  t06-uv20/donor/Step08SiteLogDeterminantKernel.lean
d8cb63dd1eb5a09f1627b01008683bd79c150198e938569b6118218ceb059330  t06-uv20/donor/Step08SiteLogDeterminantKernel.olean
def0389a28b07faa7f8cf11bac67a37322fed58ac1c5c07a5e69da840dadbf6e  t06-uv20/donor/step08-site-log-determinant-kernel-replay.log
import Step08SiteLogContinuityKernel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
namespace Paper
open Matrix Complex
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Finite site-log sum and exact determinant branch supplied by the author's
trace-power identity det_log; no chosen scalar logarithm involved. -/
theorem contraction_site_log_det_from_trace
    (A K : Matrix n n ℂ) (κ : ℂ)
    (hs : ∀ p, Summable fun k : ℕ => (A^(k+1)) p p/(k+1))
    (hdet : det (κ•K)=Complex.exp (-∑' k : ℕ, trace (A^(k+1))/(k+1))) :
    Complex.exp (∑ p, contractionSiteLog A p)=κ^Fintype.card n*det K := by
  have hsum : (∑ p, contractionSiteLog A p)=
      -∑' k : ℕ, trace (A^(k+1))/(k+1) := by
    unfold contractionSiteLog
    rw [Finset.sum_neg_distrib,← Summable.tsum_finsetSum fun p _ => hs p]
    congr 1
    refine tsum_congr fun k => ?_
    rw [← Finset.sum_div]
    rfl
  rw [hsum,← hdet,det_smul]

/-- Subtract the exact fixed reference site series: the determinant scalar
κ^n cancels algebraically and the branch at the identity is exactly zero. -/
theorem contraction_site_log_reference_path
    (A K : ℝ → Matrix n n ℂ) (κ : ℂ) (hκ : κ≠0)
    (S : Set ℝ) (h0 : (0:ℝ) ∈ S)
    (hK0 : K 0=1)
    (hc : ∀ p, ContinuousOn (fun t => contractionSiteLog (A t) p) S)
    (hs : ∀ t∈S, ∀ p, Summable fun k : ℕ => ((A t)^(k+1)) p p/(k+1))
    (hdet : ∀ t∈S, det (κ•K t)=Complex.exp (-∑' k : ℕ, trace ((A t)^(k+1))/(k+1))) :
    let L := fun t : ℝ => (∑ p, contractionSiteLog (A t) p) -(∑ p, contractionSiteLog (A 0) p)
    L 0=0 ∧ ContinuousOn L S ∧ ∀ t∈S, det (K t)=Complex.exp (L t) := by
  dsimp only
  refine ⟨sub_self _,(continuousOn_finsetSum _ fun p _ => hc p).sub continuousOn_const,?_⟩
  intro t ht
  rw [Complex.exp_sub,contraction_site_log_det_from_trace _ _ κ (hs t ht) (hdet t ht),
    contraction_site_log_det_from_trace _ _ κ (hs 0 h0) (hdet 0 h0),hK0,det_one,mul_one]
  exact (mul_div_cancel_left₀ (det (K t)) (pow_ne_zero _ hκ)).symm

#print axioms contraction_site_log_det_from_trace
#print axioms contraction_site_log_reference_path
end
end Paper
'Paper.contraction_site_log_det_from_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.contraction_site_log_reference_path' depends on axioms: [propext, Classical.choice, Quot.sound]
