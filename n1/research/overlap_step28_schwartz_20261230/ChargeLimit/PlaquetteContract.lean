import ChargeLimit.PlaquetteSpin
import ChargeLimit.PlaquetteGram

/-! Fixed-field contraction and integration with the original vacuum
orientation. Zero modes are allowed throughout. -/
noncomputable section
open Paper Matrix MeasureTheory Filter
open scoped Topology
namespace ChargeLimit.Plaquette
open Haar Contact ChargeLimit.Finite
variable {N : ℕ+} {c : SU2 → ℝ}

variable {α γ : Fin 4} {cut : Lattice N} {V : GaugeField N} {j : ℤ}

theorem contract (hr : Paper.Regular V) (hj : latticeIndex cut V = 4*j)
    (h : Same α γ) (p q : Square N) (U : GaugeField (N*2)) :
    reading cut V (pair p q α γ U) = (entry p q (retain U) : ℂ) *
      (-chargeConj γ α * reading cut V 1) := by
  simp only [pair,letter_field,Finset.sum_mul,Finset.mul_sum,read_sum,smul_mul_smul_comm,
    read_smul,generator hr hj h]
  rw [entry_formula]
  by_cases he : p.1 = q.1
  · rw [if_pos he,Complex.ofReal_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_eq_single a]
    · rw [if_pos ⟨he,rfl⟩,Complex.ofReal_mul]
    · intro b _ hb
      rw [if_neg (fun hs => hb hs.2),mul_zero]
    exact fun hn => absurd (Finset.mem_univ a) hn
  simp [he]

theorem pair_integral (hc : IsCutoff c) (hw : IndexWindow N c) (β : ℝ)
    (h : Same α γ) (p q : Square N) :
    latticeIntegral β c (pair p q α γ) =
      (↑(∫ X, entry p q X * vacuum β c X ∂product N) : ℂ) *
        (-chargeConj γ α * massIntegral N) := by
  rw [← transfer (entry_cont p q) β hc,← integral_complex_ofReal,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change (wilsonWeight β c U : ℂ) *
    reading (opposite N) (fermionLinks U) (pair p q α γ U) = _
  dsimp only
  by_cases he : wilsonWeight β c U = 0
  · simp [density,he]
  obtain ⟨hr,j,hj⟩ := hw β U he
  rw [contract hr hj h,Complex.ofReal_mul]
  have hy : (wilsonWeight β c U : ℂ) * reading (opposite N) (fermionLinks U) 1 =
      (density β c U : ℂ) * massIntegral N := weighted_one β hc U
  linear_combination (entry p q (retain U) : ℂ) * (-chargeConj γ α) * hy

theorem expectation_pair (hc : IsCutoff c) (hw : IndexWindow N c) (β : ℝ)
    (h : Same α γ) (p q : Square N) :
    expectation β c (pair p q α γ) = (gram N β c p q : ℂ) * (-chargeConj γ α) := by
  rw [expectation,pair_integral hc hw β h,vacuum_eq _ _ hc,Haar.mass_eq _ _ hc,
    ← mul_assoc,mul_div_mul_right _ _ mass_ne,gram_apply,mean,Complex.ofReal_div]
  ring

end ChargeLimit.Plaquette
