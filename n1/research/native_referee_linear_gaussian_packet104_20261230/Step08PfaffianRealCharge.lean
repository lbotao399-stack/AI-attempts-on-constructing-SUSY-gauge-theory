import Step08PfaffianPolynomialLine
import Step08SelfdualDecomposition
namespace Paper
open Matrix Complex
noncomputable section
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- Actual author's Pfaffian-square identity without normality, for the
real charge-conjugation matrix C²=-1 and C-selfdual D. -/
theorem pfaffian_sq_real_charge_nonnormal (e : ι × Bool ≃ n)
    (C D : Matrix n n ℂ) (hCr : C.map star = C) (hC2 : C*C = -1)
    (h : Dᵀ*C=C*D) :
    pfaffian e (C*D)^2=det D*pfaffian e C^2 := by
  obtain ⟨H,G,hH,hG,hHC,hGC,hD⟩ :=
    real_charge_selfdual_hermitian_parts C D hCr hC2 h
  rw [hD]
  exact pfaffian_sq_complex_selfdual_line e C H G hH hG hHC hGC I

/-- Exact normalized branch for an actual real-charge selfdual matrix path,
provided the actual determinant logarithm is continuously chosen as in Decay.logTerm. -/
theorem pfaffian_real_charge_normalized_path (e : ι × Bool ≃ n)
    (C : Matrix n n ℂ) (K : ℝ → Matrix n n ℂ) (L : ℝ → ℂ)
    (hCr : C.map star=C) (hC2 : C*C= -1) (hC : pfaffian e C≠0)
    (hK : ContinuousOn K (Set.Icc 0 1)) (hL : ContinuousOn L (Set.Icc 0 1))
    (hK0 : K 0=1) (hL0 : L 0=0)
    (hdet : ∀ t ∈ Set.Icc (0:ℝ) 1, det (K t)=Complex.exp (L t))
    (hdual : ∀ t ∈ Set.Icc (0:ℝ) 1, (K t)ᵀ*C=C*K t) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, pfaffian e (C*K t)=pfaffian e C*Complex.exp (L t/2) := by
  exact actual_pfaffian_normalized_branch e C K L hC hK hL hK0 hL0 hdet
    (fun t ht => pfaffian_sq_real_charge_nonnormal e C (K t) hCr hC2 (hdual t ht))

#print axioms pfaffian_sq_real_charge_nonnormal
#print axioms pfaffian_real_charge_normalized_path
end
end Paper
