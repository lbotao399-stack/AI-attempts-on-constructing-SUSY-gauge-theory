import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The *full-diagonal* correction to the actual separated physical
source is a singleton scalar exponential. Do not average full
expectations and do not multiply the volume factor once per label.
The finite powerset below is the literal subset expansion. -/
namespace TargetReconstruction.Periodic.ActualTranslated
open scoped BigOperators
noncomputable section
variable {ι : Type} [DecidableEq ι]

/-- Each original subword is bounded using the same extensive
factor, so the entire deterministic singleton correction has
exactly one extensive factor. -/
theorem actualSingletonCorrectionMany
    (s : Finset ι) (Z : Finset ι→ℂ) (D : ι→ℂ)
    (E A : ℝ) (hE : 0≤E) (hA : 0<A)
    (old : ∀ J⊆s, ‖Z J‖≤E*A^J.card) :
    ‖∑ J∈s.powerset, Z J * ∏ i∈s\J,D i‖ ≤
      E*A^s.card*Real.exp ((∑ i∈s,‖D i‖)/A) := by
  have hsingle (i : ι) : A+‖D i‖ ≤ A*Real.exp (‖D i‖/A) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (‖D i‖/A)) hA.le
    have hleft : A*(‖D i‖/A+1)=A+‖D i‖ := by
      field_simp [hA.ne'] <;> ring
    rwa [hleft] at h
  calc
    _ ≤ ∑ J∈s.powerset, ‖Z J * ∏ i∈s\J,D i‖ := norm_sum_le _ _
    _ ≤ ∑ J∈s.powerset, E*(A^J.card * ∏ i∈s\J,‖D i‖) := by
      apply Finset.sum_le_sum
      intro J hJ
      rw [norm_mul,norm_prod]
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (old J (Finset.mem_powerset.mp hJ)) (by positivity)
    _ = E * ∏ i∈s,(A+‖D i‖) := by
      rw [Finset.prod_add,Finset.mul_sum]
      simp
    _ ≤ E * ∏ i∈s,(A*Real.exp (‖D i‖/A)) := by
      apply mul_le_mul_of_nonneg_left _ hE
      exact Finset.prod_le_prod (fun i _=>by positivity) (fun i _=>hsingle i)
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,←Real.exp_sum,Finset.sum_div]; ring

/-- Actual spatial support packing pays the aggregate singleton
price ≤ B V ε^-4, and the original distance exponent K≥4 pays
that price inside the same extensive exp((C+B)V) factor. -/
theorem actualTranslatedManyVolume
    (s : Finset ι) (Z : Finset ι→ℂ) (D : ι→ℂ)
    (A C B V ε : ℝ) (K : ℕ)
    (hV : 0≤V) (hB : 0≤B) (he : 0<ε) (he1 : ε≤1) (hK : 4≤K)
    (hA : ε⁻¹ ^ K ≤ A)
    (old : ∀ J⊆s, ‖Z J‖≤Real.exp (C*V)*A^J.card)
    (packing : (∑ i∈s,‖D i‖)≤B*V*(ε⁻¹)^4) :
    ‖∑ J∈s.powerset,Z J*∏ i∈s\J,D i‖≤
      Real.exp ((C+B)*V)*A^s.card := by
  have hInv : 1≤ε⁻¹ := by
    exact (one_le_inv₀ he).2 he1
  have ha : 0<A := lt_of_lt_of_le (pow_pos (inv_pos.mpr he) _) hA
  have hpow : ε⁻¹^4 ≤ ε⁻¹^K := pow_le_pow_right₀ hInv hK
  have hsum : (∑ i∈s,‖D i‖)/A ≤ B*V := by
    apply (div_le_iff₀ ha).2
    exact packing.trans (mul_le_mul_of_nonneg_left (hpow.trans hA) (mul_nonneg hB hV))
  calc
    _ ≤ Real.exp (C*V)*A^s.card*Real.exp ((∑ i∈s,‖D i‖)/A) :=
      actualSingletonCorrectionMany s Z D _ A (Real.exp_nonneg _) ha old
    _ ≤ Real.exp (C*V)*A^s.card*Real.exp (B*V) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (by positivity)
    _ = _ := by rw [add_mul,Real.exp_add]; ring
end
end TargetReconstruction.Periodic.ActualTranslated
#print axioms TargetReconstruction.Periodic.ActualTranslated.actualSingletonCorrectionMany
#print axioms TargetReconstruction.Periodic.ActualTranslated.actualTranslatedManyVolume
