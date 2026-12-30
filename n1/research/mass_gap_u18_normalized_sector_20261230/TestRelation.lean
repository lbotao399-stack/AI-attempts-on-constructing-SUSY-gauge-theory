import PhysicalSector.Moments
import PhysicalSector.FieldRank
import Recon.Proof.Boundary

/-! A field relation in the second slot implies the same relation
for the compact test, including its full two-variable integral. -/
noncomputable section
open Filter MeasureTheory GoT LatticeGap Recon
attribute [-instance] SchwartzKernel.instMeasurableSpacePts
namespace PhysicalSector

variable {T : Theory} {d : ℕ}

theorem smeared_relation {V : Fin d → T.L} {W : T.L} {c : Fin d → ℂ}
    {F : Fin d → (Fin 2 → Fin 4 → ℂ) → ℂ}
    (h : ∀ j, Continues T ![W, V j] (F j))
    (z : ∑ j, c j • T.field (V j) = 0)
    {f : Fin 2 → Test} (hf : Later f) :
    ∑ j, c j * (∫ x : Fin 2 → E4, F j (euclid x) * ∏ i, f i (x i)) = 0 := by
  have hi (j) : Integrable fun x : Fin 2 → E4 => F j (euclid x) * ∏ i, f i (x i) := by
    have e := continuous_test (a := F j) hf
      ((h j).1.continuousOn.mono fun _ hx => (mem_tubeP.mp hx).1)
    have a := e.integrable_of_hasCompactSupport (μ := volume) (compact_prod hf.1.1).smul_right
    simpa only [smul_eq_mul, mul_comm] using a
  simp only [← integral_const_mul]
  rw [← integral_finset_sum _ (fun j _ => (hi j).const_mul (c j))]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  simp only [← mul_assoc, ← Finset.sum_mul]
  by_cases hz : ∏ i, f i (x i) = 0
  · exact mul_eq_zero_of_right _ hz
  exact mul_eq_zero_of_left (relation h z (prod_later hf x hz).1) _

#print axioms PhysicalSector.smeared_relation
end PhysicalSector
