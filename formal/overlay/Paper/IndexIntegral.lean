import Paper.IndexFourier

/-! # Which indices are present after the gauge integral?

The index need not be controlled off the support of the density.
Finite rotation gives integrability of each restricted coefficient
at the same time as its value. -/

namespace Paper.Axial
open Matrix Complex MeasureTheory Occupied Finset
open scoped Matrix.Norms.L2Operator SchwartzMap
attribute [local instance] YM.CF.opCStarAlgebra
noncomputable section
variable {N : ℕ+} {k : ℕ}
variable (a : ℝ) (Z : Matrix Field Field ℂ) (l : Fin k → Field)
  (f : 𝓢(Fin k → Space, ℂ)) (hf : TimeOrdered f)
  (w : GaugeField (N*2) → ℝ) (hw : Measurable w) (d : ∃ C, ∀ U, ‖w U‖ ≤ C)
  (s : ∀ U, w U ≠ 0 → Regular (fermionLinks U) ∧
    ∃ j : ℤ, latticeIndex (opposite N) (fermionLinks U) = 4*j)
include hf hw d s

theorem restricted_integral (q : ℤ) (b : 2*|q| ≤ (k:ℤ)) :
    let B := fun U => gaussian (onSpin (N:=N) chargeConj * overlap (opposite N) (fermionLinks U))
    let X := fun (W : Matrix Field Field ℂ) U =>
      (w U : ℂ) * berezin (B U * smearedFields N a W l f U)
    let R := fun U => if latticeIndex (opposite N) (fermionLinks U) = 4*q then X Z U else 0
    let α := fun r : ℕ => Real.pi * r / (2 * ((k+1:ℕ):ℝ))
    let W := fun r => Matrix.of fun i m => Z i m * Complex.exp (I*α r*(fieldChirality m : ℂ))
    Integrable R (gaugeMeasure (N*2)) ∧
      (∫ U, R U ∂gaugeMeasure (N*2)) =
      (∑ r ∈ range (k+1), Complex.exp (-I*α r*(4*q)) *
        ∫ U, X (W r) U ∂gaugeMeasure (N*2)) / ((k+1:ℕ):ℂ) := by
  intro B X R α W
  let u := fun r => Complex.exp (-I*α r*(4*q))
  have p (r : ℕ) : Integrable (fun U => u r * X (W r) U) (gaugeMeasure (N*2)) :=
    (masked_integrable w hw d (fun U h => (s U h).1)
      (smeared_smooth a (W r) l f).tame).const_mul (u r)
  have e : R = (fun U => (∑ r ∈ range (k+1), u r * X (W r) U) / ((k+1:ℕ):ℂ)) := by
    funext U
    by_cases h : w U = 0
    · simp [X,R,h]
    obtain ⟨g,t⟩ := s U h
    have i := index_projection a Z l f hf q b U g t
    have j := congrArg ((w U:ℂ) * ·) i.symm
    dsimp only at j
    rw [← mul_div_assoc,Finset.mul_sum,mul_ite,mul_zero] at j
    refine j.trans (congrArg (· / ((k+1:ℕ):ℂ)) (Finset.sum_congr rfl ?_))
    exact fun r _ => mul_left_comm _ _ _
  rw [e]
  refine ⟨(integrable_finsetSum _ (fun r _ => p r)).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ fun r _ => p r]
  simp_rw [integral_const_mul]
  rfl

/-- The full numerator equals a finite sum. The denominator always
uses the order-zero identity, for which only q = 0 is possible. -/
theorem finite_indices :
    let B := fun U => gaussian (onSpin (N:=N) chargeConj * overlap (opposite N) (fermionLinks U))
    let X := fun U => (w U : ℂ) * berezin (B U * smearedFields N a Z l f U)
    (∫ U, X U ∂gaugeMeasure (N*2)) =
      ∑ q ∈ Icc (-((k/2:ℕ):ℤ)) ((k/2:ℕ):ℤ),
        ∫ U, if latticeIndex (opposite N) (fermionLinks U) = 4*q then X U else 0
          ∂gaugeMeasure (N*2) := by
  intro B X
  rw [← integral_finsetSum]
  · refine integral_congr_ae (ae_of_all _ fun U => ?_)
    by_cases h : X U = 0
    · simp [h]
    obtain ⟨g,j,t⟩ := s U (fun e => h (by simp [X,e]))
    obtain ⟨m,z,i⟩ := index_bound a Z l f hf U g (right_ne_zero_of_mul h)
    have x : m = 4*j := by exact_mod_cast i.symm.trans t
    rw [abs_le] at z
    dsimp only
    rw [Finset.sum_eq_single j]
    · rw [if_pos t]
    · intro q _ n
      apply if_neg
      intro y
      have a' := mul_left_cancel₀ (show (4:ℂ) ≠ 0 by norm_num) (y.symm.trans t)
      exact n (by exact_mod_cast a')
    · intro e
      exact absurd (mem_Icc.mpr (by constructor <;> omega)) e
  · intro q u
    have b : 2*|q| ≤ (k:ℤ) := by
      rw [mem_Icc] at u
      rcases le_total 0 q with h | h
      · rw [abs_of_nonneg h]; omega
      rw [abs_of_nonpos h]; omega
    exact (restricted_integral a Z l f hf w hw d s q b).1

end
end Paper.Axial
