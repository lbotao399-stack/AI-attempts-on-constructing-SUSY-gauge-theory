import ExactContacts.CoverNorm

/-!
# Comparing the entire test family to one fixed positive pair on the same history
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure LatticeGap LatticeGap.Xi ExactContacts.Marked MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N d : ℕ} {f g F G : GoT.Test} {q ε : ℝ}

theorem budget_ratio {C : ℝ} (b : 2*X.d ≤ P.tr.side i)
    (p : ExactContacts.Marked.Profiles X.d F G)
    (a : gaugeIntegral (X.size N) (P.tr.β i N) ≤ C^((X.size N)^4) * Marked.total X i N F G)
    (f g : GoT.Test) :
    budget X i N f g / (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤
      ((96*96)*C)^((X.size N)^4) * (sizeBound f g * ‖X.pair i N F G‖) := by
  have z := original_pos X i N
  rw [norm_re (pair_nonnegative N (aligned_pair X b) p),pair_value N (aligned_pair X b) p,
    Complex.ofReal_re,budget,mul_pow (96*96:ℝ) C]
  have r := size_nonneg f g
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a
      (show 0 ≤ sizeBound f g * (96*96)^((X.size N)^4) by positivity))
      (sq_nonneg (X.Z i N * P.tr.a N))) z.le).trans_eq
  ring

theorem budget_change {C : ℝ} (c : 1 ≤ C) (u : 0 ≤ ε) (v : C^((X.size N)^4)*ε ≤ 1/2)
    (a : gaugeIntegral (X.size N) (P.tr.β i N) ≤ C^((X.size N)^4) *
      (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re)
    (e : |finiteVacuum (X.size N) d (P.tr.β i N) -
      (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re| ≤
        gaugeIntegral (X.size N) (P.tr.β i N) * ε)
    (w : ∀ x y : Point (X.size N),
      |finiteGrid d (P.tr.β i N) x y - exactGrid (P.tr.β i N) x y| ≤
        gaugeIntegral (X.size N) (P.tr.β i N) * ε)
    (s : SepP X.d [f,g]) (b : 2*X.d ≤ P.tr.side i) :
    ‖finitePair X i N f g d - X.pair i N f g‖ ≤
      4*(C^((X.size N)^4)*ε) *
        (budget X i N f g / (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re) := by
  have z := original_pos X i N
  have B := budget_nonneg X i N f g
  have h : ε ≤ C^((X.size N)^4)*ε :=
    le_mul_of_one_le_left u (one_le_pow₀ c)
  have l := (uniform_cost s b u w).trans (mul_le_mul_of_nonneg_right h B)
  have k := e.trans ((mul_le_mul_of_nonneg_right a u).trans_eq (mul_right_comm _ _ _))
  have g₀ : ‖numerator X i N (f,g) / ((Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re:ℂ)‖ ≤
      budget X i N f g / (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re := by
    rw [norm_div,Complex.norm_of_nonneg z.le]
    exact div_le_div_of_nonneg_right (budget_bound s b N) z.le
  have r := (quotient_error z B (u.trans h) v k l g₀).2
  rw [←divisor X i N] at r
  exact r

end ExactContacts.Sampling
