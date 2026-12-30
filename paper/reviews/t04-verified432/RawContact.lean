import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Standalone finite polynomial differential receiver for PR #1639 Step04.
The permutation Pfaffian here is intentionally the unnormalized sum used in
Paper.Pfaffian.  The physical native matrix/exponential adapter is separate.
-/
noncomputable section
open scoped BigOperators
namespace PaperContactDonor
open Matrix Complex Equiv

variable {ι n : Type*} [Fintype ι] [DecidableEq ι]

def rawPfaffian (e : ι × Bool ≃ n) (A : Matrix n n ℂ) : ℂ :=
  ∑ s : Perm (ι × Bool), (Perm.sign s : ℤ) * ∏ i, A (e (s (i,false))) (e (s (i,true)))

def rawDifferential (e : ι × Bool ≃ n) (A E : Matrix n n ℂ) : ℂ :=
  ∑ s : Perm (ι × Bool), ((Perm.sign s : ℤ) : ℂ) *
    ∑ i : ι, (∏ j ∈ (Finset.univ : Finset ι).erase i,
      A (e (s (j,false))) (e (s (j,true)))) * E (e (s (i,false))) (e (s (i,true)))

/-- Exact first derivative of the finite permutation polynomial, including
every zero of its constant coefficient. -/
theorem raw_hasDerivAt (e : ι × Bool ≃ n) (M : ℝ → Matrix n n ℂ)
    (E : Matrix n n ℂ) (t : ℝ)
    (h : ∀ p q, HasDerivAt (fun u => M u p q) (E p q) t) :
    HasDerivAt (fun u => rawPfaffian e (M u)) (rawDifferential e (M t) E) t := by
  unfold rawPfaffian rawDifferential
  apply HasDerivAt.fun_sum
  intro s hs
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset ι))
    (f := fun i u => M u (e (s (i,false))) (e (s (i,true))))
    (f' := fun i => E (e (s (i,false))) (e (s (i,true))))
    (fun i hi => h _ _)
  simpa only [smul_eq_mul] using hprod.const_mul (((Perm.sign s : ℤ) : ℂ))

/-- The directional contact polynomial is homogeneous in its struck source. -/
theorem rawDifferential_smul (e : ι × Bool ≃ n) (A E : Matrix n n ℂ) (c : ℂ) :
    rawDifferential e A (c • E) = c * rawDifferential e A E := by
  unfold rawDifferential
  simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro i hi
  ac_rfl

/-- Normalize by a single fixed reference coefficient, not the field's
possibly vanishing empty Pfaffian. -/
def normalizedPfaffian (e : ι × Bool ≃ n) (C A : Matrix n n ℂ) : ℂ :=
  rawPfaffian e A / rawPfaffian e C

def normalizedDifferential (e : ι × Bool ≃ n) (C A E : Matrix n n ℂ) : ℂ :=
  rawDifferential e A E / rawPfaffian e C

theorem normalized_hasDerivAt (e : ι × Bool ≃ n) (C : Matrix n n ℂ)
    (M : ℝ → Matrix n n ℂ) (E : Matrix n n ℂ) (t : ℝ)
    (h : ∀ p q, HasDerivAt (fun u => M u p q) (E p q) t) :
    HasDerivAt (fun u => normalizedPfaffian e C (M u))
      (normalizedDifferential e C (M t) E) t := by
  unfold normalizedPfaffian normalizedDifferential
  exact (raw_hasDerivAt e M E t h).div_const _

theorem normalizedDifferential_smul (e : ι × Bool ≃ n) (C A E : Matrix n n ℂ) (c : ℂ) :
    normalizedDifferential e C A (c • E) = c * normalizedDifferential e C A E := by
  unfold normalizedDifferential
  rw [rawDifferential_smul, mul_div_assoc]

/-- Differentiate the exact finite axial source transformation. The only
path hypothesis is the actual entrywise first derivative, with no use of a
fieldwise inverse or nonzero empty Pfaffian. -/
theorem axial_contact_of_phase (e : ι × Bool ≃ n) (C : Matrix n n ℂ)
    (M : ℝ → Matrix n n ℂ) (E : Matrix n n ℂ) (ν : ℂ)
    (h : ∀ p q, HasDerivAt (fun u => M u p q) ((Complex.I • E) p q) 0)
    (phase : ∀ t : ℝ,
      normalizedPfaffian e C (M t) =
        Complex.exp (Complex.I * (t : ℂ) * ν) * normalizedPfaffian e C (M 0)) :
    normalizedDifferential e C (M 0) E = ν * normalizedPfaffian e C (M 0) := by
  have hl := normalized_hasDerivAt e C M (Complex.I • E) 0 h
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hm := (hid.const_mul Complex.I).mul_const ν
  have he := hm.cexp.mul_const (normalizedPfaffian e C (M 0))
  have he' : HasDerivAt
      (fun t : ℝ => normalizedPfaffian e C (M t))
      (Complex.I * ν * normalizedPfaffian e C (M 0)) 0 := by
    rw [funext phase]
    simpa using he
  have eq := hl.unique he'
  rw [normalizedDifferential_smul] at eq
  exact mul_left_cancel₀ Complex.I_ne_zero (by simpa only [mul_assoc] using eq)

#print axioms raw_hasDerivAt
#print axioms rawDifferential_smul
#print axioms normalized_hasDerivAt
#print axioms normalizedDifferential_smul
#print axioms axial_contact_of_phase

end PaperContactDonor

