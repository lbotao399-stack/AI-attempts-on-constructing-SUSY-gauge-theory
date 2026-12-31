import ChargeLimit.BornIntegral

/-! Recover the nonzero value from a finite list of actual label
readings. No positivity is assumed of the signed lattice density. -/
noncomputable section
open Paper Matrix MeasureTheory Filter Set
open scoped Matrix.Norms.L2Operator ContDiff Topology
namespace ChargeLimit.Born
open Cube Tubes
variable {g : Test} {F : Field} {G : Space → Mat} {p : Space × Space}
variable {k l α b μ : Fin 4}
open LatticeWard (euclideanRows)
open Physical.Frames (block sum_fields)
open Physical (partialTest)

def column (k l : Fin 4) (z y : ℂ) (α : Fin 4) (g : Test) :=
  ∑ μ, ∑ d, euclideanRows z y μ α d *
    pairValue k l d (reflect g) (partialTest g μ)

lemma contract_test (hg : Free.Probe g) (k l : Fin 4) (z y : ℂ) (α : Fin 4)
    (F : Field) (h : ∀ x μ, ∑ d, euclideanRows z y μ α d * freePair x k l d =
      F μ x α 0) :
    column k l z y α g = tested F α 0 g := by
  rw [column,tested]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [pairValue,← integral_const_mul]
  rw [← integral_finsetSum _ (fun d _ =>
    (pair_integrable hg μ k l d).const_mul (euclideanRows z y μ α d)),smear]
  apply integral_congr_ae
  filter_upwards with p
  change _ = _ * F μ (sep p) α 0
  rw [← h,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem column_first (hg : Free.Probe g) (h : k ≠ l) (α : Fin 4) :
    column k l 1 0 α g = 0 := by
  rw [contract_test hg _ _ _ _ _ (S k l) (fun x μ => first_contract x k l μ α),
    S_zero hg h]

theorem column_second (hg : Free.Probe g) :
    column 0 1 0 1 0 g = 16 * Complex.I * (size g:ℂ) ∧ column 0 1 0 1 0 g ≠ 0 := by
  rw [contract_test hg _ _ _ _ _ (T 0 1) (fun x μ => second_contract x 0 1 μ 0)]
  exact (reference hg).2

end ChargeLimit.Born
