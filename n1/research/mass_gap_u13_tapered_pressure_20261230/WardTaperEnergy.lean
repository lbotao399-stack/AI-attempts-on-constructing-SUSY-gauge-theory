import XuGap.WardGramEnergy

/-!
# Determinant cost above the identity, including singular operators
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.WardGram
namespace XuGap.WardTaper

variable {I : Type*} [Fintype I]

theorem energy_nn (A : Matrix I I ℂ) : 0 ≤ energy A := by
  rw [energy_eq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_null {A : Matrix I I ℂ} (h : energy A ≤ 0) : A = 0 := by
  rw [energy_eq] at h
  ext i j
  have hs : ‖A i j‖ ^ 2 ≤ 0 :=
    (Finset.single_le_sum (f := fun k => ‖A i k‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun k => ∑ l, ‖A k l‖^2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A i j)])

variable [DecidableEq I]

theorem det_exp (G : Matrix I I ℂ) (hG : G.PosSemidef) :
    ‖G.det‖ ≤ Real.exp (G.trace.re - Fintype.card I) := by
  cases isEmpty_or_nonempty I with
  | inl => simp
  | inr =>
    let x := hG.isHermitian.eigenvalues
    have hx : ∀ i, 0 ≤ x i := hG.eigenvalues_nonneg
    rw [hG.isHermitian.det_eq_prod_eigenvalues,norm_prod]
    calc
      _ = ∏ i, x i := by
        refine Finset.prod_congr rfl ?_
        intro i _
        change ‖(x i : ℂ)‖ = x i
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hx i)]
      _ ≤ ∏ i, Real.exp (x i - 1) := by
        refine Finset.prod_le_prod (fun i _ => hx i) ?_
        intro i _
        simpa only [sub_add_cancel] using Real.add_one_le_exp (x i - 1)
      _ = _ := by
        rw [← Real.exp_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, XuGap.ActualU1MatrixSpectralU01.trace_eigenvalues G hG.isHermitian]

theorem volume (A : Matrix I I ℂ) :
    ‖A.det‖ ^ 2 ≤ Real.exp (energy A - Fintype.card I) := by
  have h := det_exp _ (Matrix.posSemidef_self_mul_conjTranspose A)
  rw [Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star,← pow_two] at h
  exact h

#print axioms XuGap.WardTaper.energy_nn
#print axioms XuGap.WardTaper.energy_null
#print axioms XuGap.WardTaper.det_exp
#print axioms XuGap.WardTaper.volume

end XuGap.WardTaper
