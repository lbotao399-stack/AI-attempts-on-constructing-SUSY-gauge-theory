import ReadingFit.Regular
import ReadingFit.Aliases

/-! Isolate the central summand in the genuine finite alias sum of Bands (2). No summation over a growing infinite cover is used. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
namespace ReadingFit

variable (M j : ℕ) [NeZero M] (θ : ℝ)

def aliasTerm (q : Vector4) (μ : Fin 4) :=
  cover M q ^ (2*j) * sin (q μ) / (omegaW q + kappa q)

def uRest (p : Vector4) (μ : Fin 4) :=
  θ * ∑ r ∈ (Finset.univ : Finset (Alias M)).erase 0, aliasTerm M j (folded r p) μ

omit [NeZero M] in
def aliasSum (p : Vector4) (μ : Fin 4) :=
  θ * ∑ r : Alias M, aliasTerm M j (folded r p) μ

theorem split_sum (p : Vector4) (μ : Fin 4) :
    aliasSum M j θ p μ = uRest M j θ p μ + θ * aliasTerm M j (scale M p) μ := by
  rw [aliasSum,← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Alias M)),central,mul_add]
  rfl

omit [NeZero M] in
theorem smooth_folded (r : Alias M) (p : Vector4) :
    ContDiffAt ℝ ∞ (folded r) p := by
  unfold folded
  simp only [div_eq_mul_inv]
  exact contDiffAt_pi.mpr fun μ => ((coord p μ).add contDiffAt_const).mul contDiffAt_const

theorem smooth_rest (μ : Fin 4) :
    ContDiffAt ℝ ∞ (fun p => uRest M j θ p μ) 0 := by
  unfold uRest
  apply ContDiffAt.mul contDiffAt_const
  apply ContDiffAt.sum
  intro r hr
  have a := smooth_folded M r 0
  have b := (smooth_cover M _).comp (0 : Vector4) a
  have c := ((smooth_omega _).add (smooth_k _)).comp (0 : Vector4) a
  unfold aliasTerm
  refine ContDiffAt.div (ContDiffAt.mul (b.pow _) ?_) c ?_
  · exact (contDiffAt_pi.mp a μ).sin
  · exact (alias_ne (Finset.mem_erase.mp hr).1).ne'

end ReadingFit

#print axioms ReadingFit.split_sum
#print axioms ReadingFit.smooth_folded
#print axioms ReadingFit.smooth_rest
