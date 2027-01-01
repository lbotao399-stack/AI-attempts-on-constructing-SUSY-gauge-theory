import MagneticVacuum.Strict

/-! The periodic gauge weight as a function of the real bare coupling, with the original collar. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeGap LatticeDag

namespace RealSlopes

open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass MagneticVacuum
open LatticeDag.Periodic
open scoped Matrix

variable {n : ℕ} [NeZero n]

def plaquetteSum (U : Config n) : ℝ :=
  ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
    if μ < ν then traceReal (plaquette (Magnetic.lift U) (Magnetic.embed x) μ ν) / 2 else 0

theorem gauge_translate (U : Config n) (β t : ℝ) :
    Magnetic.gaugeDensity (β+t) U =
      Real.exp (t * plaquetteSum U) * Magnetic.gaugeDensity β U := by
  unfold Magnetic.gaugeDensity plaquetteSum
  simp only [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun μ _ =>
    Finset.prod_congr rfl fun ν _ => ?_
  split
  · rw [plaquetteWeight, plaquetteWeight, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  · simp

theorem plaquetteSum_pos : 0 < plaquetteSum (identityConfig n) := by
  unfold plaquetteSum
  rw [flat_lift]
  have hf (x : Site n) (μ ν : Fin 4) :
      traceReal (plaquette (identityConfig (2*n)) (Magnetic.embed x) μ ν) = 2 := by
    unfold plaquette identityConfig traceReal
    change (Matrix.trace ((1:Mat2)*1*star 1*star 1)).re = 2
    norm_num [Matrix.trace, Fin.sum_univ_two]
  simp only [hf]
  have hp : (0 : ℝ) < ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then (2:ℝ)/2 else 0 := by
    refine Finset.sum_pos' (fun μ _ => Finset.sum_nonneg fun ν _ => by split <;> norm_num)
      ⟨0, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun ν _ => by split <;> norm_num) ⟨1, Finset.mem_univ _, ?_⟩
    norm_num
  exact Finset.sum_pos (fun _ _ => hp) Finset.univ_nonempty

end RealSlopes

#print axioms RealSlopes.gauge_translate
#print axioms RealSlopes.plaquetteSum_pos
