import HiddenPenalty

/-! # Exact cancellation of the common sixth moment

Each normalized star takes values in the unit interval. No division by
a configuration-dependent quantity is needed to use these weights. -/

namespace Paper.Occupied
open ConnectedCutoff MeasureTheory
open scoped ContDiff
noncomputable section
variable {N : ℕ+} {β : ℝ} {w : SU2 → ℝ}

def factoredWeight (β : ℝ) (w : SU2 → ℝ) (U : GaugeField (N*2)) : ℝ :=
  hiddenBulk β w U * ∏ x : Lattice N, starRatio β w x U

theorem hiddenMarginal_factor (hp : 0 < ∫ g, hiddenWeight β w g ^ 6 ∂haar)
    (U : GaugeField (N*2)) :
    hiddenMarginal β w U = (∫ g, hiddenWeight β w g ^ 6 ∂haar)^(N.val^4) *
      factoredWeight β w U := by
  unfold hiddenMarginal factoredWeight starRatio
  rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,
    show Fintype.card (Lattice N) = N.val^4 from YM.Lattice.site_card N,
    mul_left_comm,mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]

def factoredIntegral (β : ℝ) (w : SU2 → ℝ) (O : GaugeField (N*2) → Grassmann N) : ℂ :=
  ∫ U, (factoredWeight β w U : ℂ) * berezin
    (gaussian (onSpin chargeConj * overlap (opposite N) (fermionLinks U)) * O U)
      ∂gaugeMeasure (N*2)

theorem marginalIntegral_factor (hp : 0 < ∫ g, hiddenWeight β w g ^ 6 ∂haar)
    (O : GaugeField (N*2) → Grassmann N) :
    marginalIntegral β w O = ((∫ g, hiddenWeight β w g ^ 6 ∂haar : ℝ) : ℂ)^(N.val^4) *
      factoredIntegral β w O := by
  unfold marginalIntegral factoredIntegral
  simp only [hiddenMarginal_factor hp,Complex.ofReal_mul,Complex.ofReal_pow,mul_assoc,
    integral_const_mul]

theorem marginalIntegral_ratio (hp : 0 < ∫ g, hiddenWeight β w g ^ 6 ∂haar)
    (O : GaugeField (N*2) → Grassmann N) :
    marginalIntegral β w O / marginalIntegral (N:=N) β w (fun _ => 1) =
      factoredIntegral β w O / factoredIntegral (N:=N) β w (fun _ => 1) := by
  rw [marginalIntegral_factor hp,marginalIntegral_factor hp,
    mul_div_mul_left _ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne'))]

def factoredCorrelation (N : ℕ+) (a β : ℝ) (w : SU2 → ℝ) (Z : Matrix Field Field ℂ)
    {k : ℕ} (l : Fin k → Field) (f : (Fin k → Space) → ℂ) : ℂ :=
  ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) * f (fun j => position a (x j)) *
    (factoredIntegral β w (column x l Z) / factoredIntegral (N:=N) β w (fun _ => 1))

variable {k : ℕ} (a : ℝ) (Z : Matrix Field Field ℂ) (l : Fin k → Field)
    (f : (Fin k → Space) → ℂ)

theorem factoredCorrelation_eq (hp : 0 < ∫ g, hiddenWeight β w g ^ 6 ∂haar) :
    factoredCorrelation N a β w Z l f = marginalCorrelation N a β w Z l f := by
  simp only [marginalCorrelation,factoredCorrelation,marginalIntegral_ratio hp]

theorem factoredCorrelation_smooth (N : ℕ+) (β : ℝ) (hw : IsCutoff w) :
    factoredCorrelation N a β w Z l f = latticeCorrelation (N:=N) a β w Z l f :=
  (factoredCorrelation_eq a Z l f (hiddenSix_smooth β hw).2).trans
    (marginalCorrelation_smooth a Z l f N β hw)

theorem factoredCorrelation_sharp (N : ℕ+) (b : ℝ) {t : ℝ} (ht : 0 < t)
    (hs : t ≤ 1/2000) {p : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) :
    factoredCorrelation N a 0 (actionCutoff t b p) Z l f =
      latticeCorrelation (N:=N) a 0 (actionCutoff t b p) Z l f :=
  (factoredCorrelation_eq a Z l f (hiddenSix_sharp b hp ht).2).trans
    (marginalCorrelation_sharp a Z l f N b ht hs hp)

end
end Paper.Occupied
