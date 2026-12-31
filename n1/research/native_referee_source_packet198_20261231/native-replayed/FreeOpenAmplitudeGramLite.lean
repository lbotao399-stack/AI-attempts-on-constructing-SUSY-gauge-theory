import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Actual finite-open-amplitude Gram positivity, independent of a
global Fock-space type. For each particle sector the normal-Wick partial
matching amplitudes give integrable cross products. Summing the sector
Grams with the positive factorial measures is reflection positive. -/
namespace FreeOpenAmplitudeGramLite
open MeasureTheory
open scoped BigOperators ComplexConjugate
noncomputable section
variable {I:Type*} [Fintype I]

def gram {X:Type*} [MeasurableSpace X] (μ:Measure X) (A:I→X→ℂ) (i j:I):ℂ :=
  ∫ p,conj (A i p)*A j p ∂μ

/-- One finite particle sector: the reflected Gram is the integral of
the squared amplitude of the combined word, with all coefficients. -/
theorem gram_integral {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (A:I→X→ℂ) (c:I→ℂ)
    (h:∀ i j,Integrable (fun p=>conj (A i p)*A j p) μ) :
    (∑ i,∑ j,conj (c i)*c j*gram μ A i j)=
      ∫ p,conj (∑ i,c i*A i p)*(∑ j,c j*A j p) ∂μ := by
  classical
  let F:=fun (i j:I) p=>conj (c i)*c j*(conj (A i p)*A j p)
  have hF (i j:I):Integrable (F i j) μ:=(h i j).const_mul _
  calc
    _=∑ i,∑ j,∫ p,F i j p ∂μ := by
      simp [gram,F,integral_const_mul]
    _=∫ p,∑ i,∑ j,F i j p ∂μ := by
      simp_rw [←integral_finsetSum _ fun j _=>hF _ j]
      rw [←integral_finsetSum]
      exact fun i _=>integrable_finsetSum _ fun j _=>hF i j
    _=_:=by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro p
      change (∑ i,∑ j,F i j p)=conj (∑ i,c i*A i p)*(∑ j,c j*A j p)
      rw [map_sum,Finset.sum_mul]
      simp_rw [map_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [F]
      ring

theorem gram_nonneg {X:Type*} [MeasurableSpace X] (μ:Measure X)
    (A:I→X→ℂ) (c:I→ℂ)
    (h:∀ i j,Integrable (fun p=>conj (A i p)*A j p) μ) :
    0≤(∑ i,∑ j,conj (c i)*c j*gram μ A i j).re := by
  rw [gram_integral μ A c h]
  have hi:Integrable (fun p=>conj (∑ i,c i*A i p)*(∑ j,c j*A j p)) μ := by
    have eq : (fun p=>conj (∑ i,c i*A i p)*(∑ j,c j*A j p)) =
        (fun p=>∑ i,∑ j,conj (c i)*c j*(conj (A i p)*A j p)) := by
      funext p
      rw [map_sum,Finset.sum_mul]
      simp_rw [map_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [eq]
    exact integrable_finsetSum _ fun i _=>integrable_finsetSum _ fun j _=>(h i j).const_mul _
  change 0 ≤ RCLike.re (∫ p, conj (∑ i,c i*A i p)*(∑ j,c j*A j p) ∂μ)
  rw [←integral_re hi]
  apply integral_nonneg
  intro p
  let z:ℂ:=∑ i,c i*A i p
  change 0≤(conj z*z).re
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

/-- All (finitely many nonzero) particle sectors, with the actual
nonnegative factorial measure weights. -/
theorem reflected_gram_nonneg {J:Type*} [Fintype J]
    {X:J→Type*} [∀ a,MeasurableSpace (X a)]
    (μ:∀ a,Measure (X a)) (A:∀ a,I→X a→ℂ) (w:J→ℝ) (hw:∀ a,0≤w a) (c:I→ℂ)
    (h:∀ a i j,Integrable (fun p=>conj (A a i p)*A a j p) (μ a)) :
    0≤(∑ a,(w a:ℂ)*(∑ i,∑ j,conj (c i)*c j*gram (μ a) (A a) i j)).re := by
  change 0 ≤ Complex.reAddGroupHom (∑ a,(w a:ℂ)*(∑ i,∑ j,conj (c i)*c j*gram (μ a) (A a) i j))
  rw [map_sum]
  apply Finset.sum_nonneg
  intro a _
  change 0 ≤ ((w a:ℂ)*(∑ i,∑ j,conj (c i)*c j*gram (μ a) (A a) i j)).re
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (hw a) (gram_nonneg (μ a) (A a) c (h a))

#print axioms FreeOpenAmplitudeGramLite.gram_integral
#print axioms FreeOpenAmplitudeGramLite.gram_nonneg
#print axioms FreeOpenAmplitudeGramLite.reflected_gram_nonneg
end
end FreeOpenAmplitudeGramLite
