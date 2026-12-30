import Vacuum
import Supported

/-! Source-free mass polynomial after integration against the actual corrected
probability-Haar density. No normalization of the result is imposed. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.Fock Majorana1655
open Actual1655.Physical Actual1655.Transport MeasureTheory Polynomial
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.Spectral
variable {N : Side}

abbrev Faces (N : Side) := Site N → Axis → Axis → Bool
def partition (β : ℝ) (b : Faces N) (e : Order N) (m : ℂ) :=
  ∫ U, weighted β b (fun V => vacuum e V m) U ∂linkHaar N

def rawWeight (β : ℝ) (b : Faces N) (e : Order N) (i : ℕ) :=
  weighted β b (fun V => saturation (vacuumExpansion e V) (unitAt i))

def partitionPoly (β : ℝ) (b : Faces N) (e : Order N) : ℂ[X] :=
  ∑ i ∈ Finset.range (6*N.val^4+1),
    C (∫ U, rawWeight β b e i U ∂linkHaar N) * (X^i * (1-X)^(6*N.val^4-i))

theorem partition_eval (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (m : ℂ) :
    (partitionPoly β b e).eval m = partition β b e m := by
  simp only [partitionPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_sub,eval_one]
  exact (integrated_polynomial β b sym n even e [] true _ (vacuum_size N) m).symm

theorem coeff_cont (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (j : ℕ) :
    ContinuousOn (coeffAt e j) (tsupport (gaugeDensity β b)) :=
  mass_test_on _ _ (polynomial_on β b sym n even e [] true _ (vacuum_size N)) (unitAt j)

theorem vacuum_cont (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (m : ℂ) :
    ContinuousOn (fun U => vacuum e U m) (tsupport (gaugeDensity β b)) := by
  apply (polynomial_on β b sym n even e [] true _ (vacuum_size N) m).congr
  intro U h
  exact (vacuum_eval e U (support_cap β b sym U h) n even m).symm.trans
    (expansion_eval (vacuumExpansion e U) m)

theorem partition_integrable (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (m : ℂ) :
    Integrable (weighted β b (fun U => vacuum e U m)) (linkHaar N) :=
  weighted_integrable β b _ (vacuum_cont β b sym n even e m)

theorem partition_coeff (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (j : ℕ) :
    (partitionPoly β b e).coeff j = ∫ U, weighted β b (coeffAt e j) U ∂linkHaar N := by
  let w := fun i => diffs (6*N.val^4-i) (unitAt (R:=ℂ) j) i
  have integr : ∀ i, Integrable (rawWeight β b e i) (linkHaar N) := fun i =>
    (coefficient_integrals β b sym n even e [] true _ (vacuum_size N) (unitAt i)).1.2.1
  have eq : weighted β b (coeffAt e j) =
      fun U => ∑ i ∈ Finset.range (6*N.val^4+1), rawWeight β b e i U * w i := by
    funext U
    rw [weighted,coeffAt,mass_transform complexLaws.toLaws,saturation_finite,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => (mul_assoc _ _ _).symm)
  rw [eq,integral_finsetSum _ (show ∀ i ∈ Finset.range (6*N.val^4+1),
    Integrable (fun U => rawWeight β b e i U * w i) (linkHaar N)
      from fun i _ => (integr i).mul_const _)]
  simp only [partitionPoly,finsetSum_coeff,coeff_C_mul,weight_coeff,integral_mul_const,w]

theorem partition_coeff_nonnegative (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (j : ℕ) :
    ((partitionPoly β b e).coeff j).im = 0 ∧ 0 ≤ ((partitionPoly β b e).coeff j).re := by
  rw [partition_coeff β b sym n even]
  have hc := coeff_cont β b sym n even e j
  have hn := fun U h => coeff_nonnegative e U (support_cap β b sym U h) n even j
  exact ⟨supported_real β b _ hc (fun U h => (hn U h).1),
    supported_nonneg β b _ hc (fun U h => (hn U h).2)⟩

theorem partition_one (β : ℝ) (b : Faces N) (n : ℕ) (even : N.val = 2*n) (e : Order N) :
    partition β b e 1 = ∫ U, (gaugeDensity β b U : ℂ) ∂linkHaar N := by
  simp only [partition,weighted,vacuum_one e _ n even,mul_one]

theorem partition_positive (β : ℝ) (b : Faces N) (sym : SymmetricFaces b)
    (n : ℕ) (even : N.val = 2*n) (e : Order N) (m : ℝ) (hm : 0 < m)
    (U : Bkg N) (hu : U ∈ tsupport (gaugeDensity β b)) :
    0 < (partition β b e m).re := by
  apply supported_positive β b _ (vacuum_cont β b sym n even e m) _ U hu
  · exact vacuum_positive e U (support_cap β b sym U hu) n even m hm
  · exact fun V hv => (vacuum_positive e V (support_cap β b sym V hv) n even m hm).le

#print axioms partition_eval
#print axioms coeff_cont
#print axioms vacuum_cont
#print axioms partition_integrable
#print axioms partition_coeff
#print axioms partition_coeff_nonnegative
#print axioms partition_one
#print axioms partition_positive
end Actual1655.Spectral
