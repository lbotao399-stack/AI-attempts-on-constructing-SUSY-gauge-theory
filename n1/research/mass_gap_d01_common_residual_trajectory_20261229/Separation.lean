import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.CommonSea
set_option maxHeartbeats 1000000


/-! Keep the lower bound only on the Hermitian part. The proof applies
    on the full reference space in the ℓ¹ norm at finite cutoff. -/

open scoped BigOperators ComplexConjugate

abbrev Reference := Fin 24 → ℂ

def massSize (v : Reference) : ℝ := ∑ i, ‖v i‖

def tested (G : Reference → Reference) (v : Reference) :=
  (∑ i, conj (v i)*G v i).re

theorem basis_control {G : Reference → Reference} {v : Reference} {ε : ℝ}
    (h : ∀ i, ‖G v i‖ ≤ ε) : tested G v ≤ massSize v*ε := by
  unfold massSize tested
  rw [Finset.sum_mul]
  calc
    _ ≤ ‖∑ i, conj (v i)*G v i‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖conj (v i)*G v i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖v i‖*ε := Finset.sum_le_sum fun i _ => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem hermitian_lower {G : Reference → Reference} {v : Reference} {c ε : ℝ}
    (hc : 0 < c) (he : 0 ≤ ε) (hg : c*massSize v^2 ≤ tested G v)
    (h : ∀ i, ‖G v i‖ ≤ ε) : massSize v ≤ ε/c := by
  have a := hg.trans (basis_control h)
  by_cases b : 0 < massSize v
  · apply (le_div_iff₀ hc).2
    apply le_of_mul_le_mul_left _ b
    convert a using 1
    ring
  · exact (le_of_not_gt b).trans (div_nonneg he hc.le)

theorem recover_unsubtracted {G : Reference → Reference} {v ads raw shifts far : Reference}
    {c η : ℝ} (hc : 0 < c) (he : 0 ≤ η) (hg : c*massSize v^2 ≤ tested G v)
    (completed : ∀ i, ads i = raw i + G v i)
    (equation : ∀ i, raw i + shifts i + far i = 0)
    (sub : ∀ i, ‖ads i‖ ≤ η) (soft : ∀ i, ‖shifts i‖ ≤ η) (tail : ∀ i, ‖far i‖ ≤ η) :
    massSize v ≤ 3*η/c := by
  apply hermitian_lower hc (by positivity) hg
  intro i
  have h : G v i = ads i + shifts i + far i := by
    rw [completed]
    calc
      _ = G v i + (raw i + shifts i + far i) := by rw [equation, add_zero]
      _ = _ := by ring
  rw [h]
  exact (norm_add_le _ _).trans (by linarith [norm_add_le (ads i) (shifts i), sub i, soft i, tail i])

theorem complete_one_field {G : Reference → Reference} {v : Reference} {c : ℝ}
    (hc : 0 < c) (hg : c*massSize v^2 ≤ tested G v) (h : ∀ i, G v i = 0) : v = 0 := by
  have a := hermitian_lower hc le_rfl hg (fun i => by rw [h, norm_zero])
  rw [zero_div] at a
  funext i
  have b : ‖v i‖ ≤ massSize v :=
    Finset.single_le_sum (f := fun j => ‖v j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
  exact norm_le_zero_iff.mp (b.trans a)

#print axioms Overlap.CommonSea.Reference
#print axioms Overlap.CommonSea.massSize
#print axioms Overlap.CommonSea.tested
#print axioms Overlap.CommonSea.basis_control
#print axioms Overlap.CommonSea.hermitian_lower
#print axioms Overlap.CommonSea.recover_unsubtracted
#print axioms Overlap.CommonSea.complete_one_field

end Overlap.CommonSea
