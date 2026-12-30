import Step08GaussianPfaffianNonnormal
namespace Paper
open Matrix Complex
noncomputable section
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- The actual author's Berezin integral, with its fixed charge orientation,
has the globally normalized local-determinant branch on the chosen accretive
selfdual path. No normality of the fluctuation matrix is required. -/
theorem actual_nonnormal_gaussian_normalized_path
    (e : ι × Bool ≃ n) (C : Matrix n n ℂ)
    (K : ℝ → Matrix n n ℂ) (L : ℝ → ℂ)
    (hCr : C.map star=C) (hC2 : C*C= -1) (hC : pfaffian e C≠0)
    (hK : ContinuousOn K (Set.Icc 0 1)) (hL : ContinuousOn L (Set.Icc 0 1))
    (hK0 : K 0=1) (hL0 : L 0=0)
    (hdet : ∀ t ∈ Set.Icc (0:ℝ) 1, det (K t)=Complex.exp (L t))
    (hdual : ∀ t ∈ Set.Icc (0:ℝ) 1, (K t)ᵀ*C=C*K t) :
    ∀ t ∈ Set.Icc (0:ℝ) 1,
      berezinOn (gaussianOn (C*K t)) =
      berezinOn (gaussianOn C)*Complex.exp (L t/2) := by
  intro t ht
  have hpf := pfaffian_real_charge_normalized_path e C K L hCr hC2 hC hK hL hK0 hL0 hdet hdual t ht
  have hnorm := gaussian_pfaffian_real_charge_nonnormal e C (K t) hCr hC2 (hdual t ht)
  rw [hpf] at hnorm
  apply mul_right_cancel₀ hC
  calc
    _ = _ := hnorm
    _ = _ := by ring

#print axioms actual_nonnormal_gaussian_normalized_path
end
end Paper
