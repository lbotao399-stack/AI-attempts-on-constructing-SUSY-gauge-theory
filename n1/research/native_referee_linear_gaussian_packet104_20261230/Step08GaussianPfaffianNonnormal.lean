import Paper.Average
import Paper.Partition
import Step08PfaffianRealCharge
namespace Paper
open Matrix Complex Equiv
noncomputable section
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- Actual exterior quadratic form is complex-linear in its skew coefficient. -/
theorem form_complex_smul_actual (z : ℂ) (M : Matrix n n ℂ) :
    form (z • M)=z • form M := by
  unfold form
  simp only [Matrix.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  simp only [smul_smul]
  congr 1
  ring

/-- Explicit scalar polynomial for the author's finite Gaussian top coefficient
along the exact complex affine matrix line. -/
def gaussianBerezinAffinePolynomial (A B : Matrix n n ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (Fintype.card n+1),
    Polynomial.C ((k.factorial:ℂ)⁻¹ * berezinOn (gaussianOn A * form B^k)) *
      Polynomial.X^k

theorem eval_gaussianBerezinAffinePolynomial (A B : Matrix n n ℂ) (z : ℂ) :
    Polynomial.eval z (gaussianBerezinAffinePolynomial A B) =
      berezinOn (gaussianOn (A+z•B)) := by
  change _ = berezinOn (grassExp (form (A+z•B)))
  rw [form_add, exp_add (form_even A) (form_even (z•B)) (form_body A) (form_body (z•B)),
    form_complex_smul_actual]
  change _ = berezinOn (gaussianOn A *
    ∑ k ∈ Finset.range (Fintype.card n+1), (k.factorial:ℂ)⁻¹ • (z•form B)^k)
  rw [Finset.mul_sum,map_sum]
  unfold gaussianBerezinAffinePolynomial
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    smul_pow,smul_smul,mul_smul_comm,map_smul,smul_eq_mul]
  ring

/-- Extend the author's normal-only Gaussian/Pfaffian equality to the full
complex Hermitian selfdual line without assuming normality of its complex sum. -/
theorem gaussian_pfaffian_complex_selfdual_line (e : ι × Bool ≃ n)
    (C H G : Matrix n n ℂ) (hH : IsSelfAdjoint H) (hG : IsSelfAdjoint G)
    (hHC : Hᵀ*C=C*H) (hGC : Gᵀ*C=C*G) (z : ℂ) :
    berezinOn (gaussianOn (C*(H+z•G)))*pfaffian e C =
      pfaffian e (C*(H+z•G))*berezinOn (gaussianOn C) := by
  let P := gaussianBerezinAffinePolynomial (C*H) (C*G) * Polynomial.C (pfaffian e C) -
    pfaffianPolynomial e (affinePolyMatrix (C*H) (C*G)) * Polynomial.C (berezinOn (gaussianOn C))
  have evalP (z : ℂ) : Polynomial.eval z P =
      berezinOn (gaussianOn (C*(H+z•G)))*pfaffian e C -
      pfaffian e (C*(H+z•G))*berezinOn (gaussianOn C) := by
    dsimp [P]
    rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_C,eval_gaussianBerezinAffinePolynomial,eval_pfaffianPolynomial,
      eval_affinePolyMatrix,mul_add,Matrix.mul_smul]
  have root (t : ℝ) : P.IsRoot (t:ℂ) := by
    rw [Polynomial.IsRoot,evalP]
    have hh : IsSelfAdjoint (H+(t:ℂ)•G) := by
      unfold IsSelfAdjoint
      rw [star_add,star_smul,hH,hG]
      simp
    have hn : IsStarNormal (H+(t:ℂ)•G) := hh.isStarNormal
    have hC : (H+(t:ℂ)•G)ᵀ*C=C*(H+(t:ℂ)•G) := by
      rw [transpose_add,transpose_smul,add_mul,Matrix.smul_mul,mul_add,
        Matrix.mul_smul,hHC,hGC]
    exact sub_eq_zero.mpr (gaussian_pfaffian e C _ hn hC)
  have hi : Set.Infinite {x : ℂ | P.IsRoot x} := by
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro x ⟨t,rfl⟩
    exact root t
  have hP : P=0 := Polynomial.eq_zero_of_infinite_isRoot P hi
  have ev := evalP z
  rw [hP,Polynomial.eval_zero] at ev
  exact sub_eq_zero.mp ev.symm

/-- Actual nonnormal finite normalized Berezin/Pfaffian equality, not a change
of the fixed orientation or a normal-matrix substitution. -/
theorem gaussian_pfaffian_real_charge_nonnormal (e : ι × Bool ≃ n)
    (C D : Matrix n n ℂ) (hCr : C.map star=C) (hC2 : C*C= -1)
    (h : Dᵀ*C=C*D) :
    berezinOn (gaussianOn (C*D))*pfaffian e C =
      pfaffian e (C*D)*berezinOn (gaussianOn C) := by
  obtain ⟨H,G,hH,hG,hHC,hGC,hD⟩ :=
    real_charge_selfdual_hermitian_parts C D hCr hC2 h
  rw [hD]
  exact gaussian_pfaffian_complex_selfdual_line e C H G hH hG hHC hGC I

#print axioms form_complex_smul_actual
#print axioms eval_gaussianBerezinAffinePolynomial
#print axioms gaussian_pfaffian_complex_selfdual_line
#print axioms gaussian_pfaffian_real_charge_nonnormal
end
end Paper
