import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace ActualOldMeasureUniformFiniteOverlap
variable {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ]
/-- If arbitrarily large finite Haar-translate families of a set have
    multiplicity at most K, its probability must vanish. -/
theorem vanish (K:ℝ) (S:Set X)
    (A:∀n:ℕ,Fin n→Set X)
    (hm:∀n i,MeasurableSet (A n i))
    (he:∀n i,μ (A n i)=μ S)
    (hb:∀n x, (∑ i:Fin n,(A n i).indicator (1:X→ℝ) x)≤K) :
    μ S=0 := by
  have bound (n:ℕ) : (n:ℝ)*μ.real S≤K := by
    let f (i:Fin n) : X→ℝ := (A n i).indicator 1
    have hi (i:Fin n) : Integrable (f i) μ :=
      integrable_const (1:ℝ) |>.indicator (hm n i)
    have hsum : Integrable (fun x=>∑ i:Fin n,f i x) μ :=
      integrable_finsetSum _ (fun i _=>hi i)
    have h := integral_mono hsum (integrable_const K) (hb n)
    rw [integral_finsetSum _ (fun i _=>hi i)] at h
    have hh (i:Fin n) : (∫ x,f i x ∂μ)=μ.real S := by
      rw [show f i = (A n i).indicator 1 from rfl,integral_indicator_one (hm n i)]
      unfold Measure.real
      rw [he]
    simp_rw [hh] at h
    simpa [integral_const,Measure.real,measure_univ,Finset.sum_const,smul_eq_mul] using h
  by_contra hs
  have hp : 0<μ.real S := ENNReal.toReal_pos hs (measure_ne_top μ S)
  obtain ⟨n,hn⟩ := exists_nat_gt (K/μ.real S)
  have hc : K < (n:ℝ)*μ.real S := (div_lt_iff₀ hp).mp hn
  exact (not_lt_of_ge (bound n)) hc
end ActualOldMeasureUniformFiniteOverlap
#print axioms ActualOldMeasureUniformFiniteOverlap.vanish
