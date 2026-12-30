import XuGap.WardResolventSea
import XuGap.WardResolventIntegral

/-!
# A two-sided test on one normalized massive law

Every center is allowed if the deterministic factor is retained.
The true mean identifies a response of the original partition.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram
namespace XuGap.WardResolvent

variable {n : ℕ} [NeZero n] (β m : ℝ) (j : ℕ) (t : ℝ)

def center (n : ℕ) [NeZero n] :=
  ∫ U, reading m j t U ∂shifted β m t n

def fluctuation (c : ℝ) (n : ℕ) [NeZero n] :=
  ∫ U, Real.exp (c - reading m j t U) ∂shifted β m t n

def prefactor (c : ℝ) (n : ℕ) [NeZero n] :=
  comparison β m 1 t n * Real.exp (-c)

theorem factorization (e : Even n) (ht : 0 < t) (c : ℝ) :
    value β m j t n = prefactor β m t c n * fluctuation β m j t c n := by
  unfold value adjusted
  rw [sea_integral β m t e ht (fun U => Real.exp (-reading m j t U)),
    prefactor,mul_assoc,fluctuation]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun U => ?_
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

theorem two_sided (e : Even n) (ht : 0 < t) (c : ℝ) :
    comparison β m (j+1) (shrink j * t) n ≤
      prefactor β m t c n * fluctuation β m j t c n ∧
    prefactor β m t c n * fluctuation β m j t c n ≤
      comparison β m (j+1) t n := by
  rw [← factorization _ _ _ _ e ht c]
  exact integrated _ _ _ _ ht

theorem prefactor_pos (e : Even n) (ht : 0 < t) (c : ℝ) :
    0 < prefactor β m t c n :=
  mul_pos (shift_pos _ _ _ e ht) (Real.exp_pos _)

theorem fluctuation_nn (c : ℝ) :
    0 ≤ fluctuation β m j t c n :=
  integral_nonneg fun _ => (Real.exp_pos _).le

#print axioms XuGap.WardResolvent.center
#print axioms XuGap.WardResolvent.fluctuation
#print axioms XuGap.WardResolvent.prefactor
#print axioms XuGap.WardResolvent.factorization
#print axioms XuGap.WardResolvent.two_sided
#print axioms XuGap.WardResolvent.prefactor_pos
#print axioms XuGap.WardResolvent.fluctuation_nn

end XuGap.WardResolvent
