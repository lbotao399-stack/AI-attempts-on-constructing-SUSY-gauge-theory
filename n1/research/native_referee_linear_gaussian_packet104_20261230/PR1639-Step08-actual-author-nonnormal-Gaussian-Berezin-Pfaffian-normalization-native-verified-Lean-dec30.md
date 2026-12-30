Exact strict native actual author 27e9295f imports Paper.Average, Paper.Partition, prior verified Step08PfaffianRealCharge; pinned Lean4.32 shared exact overlay priority, trust0 warningsAsError exit0. Four standard-three-axiom theorem reports. Uses actual Grassmann.form linearity, exp_add, explicit finite Gaussian Berezin polynomial along affine matrix line, author normal-only Partition.gaussian_pfaffian for every real parameter then actual complex polynomial identity, hence full finite Berezin/Pfaffian normalization for real-charge C²=−1, C-selfdual D without normality. Fixed author orientation unchanged. This is exact native finite normalization for the chosen linear fluctuation Gaussian, together with already verified nonnormal Pf branch. Actual raw/center contact conversion and all-history nonlinear RG still separate. Exact hashes source/log:
2308242e7cf3021ea3cc78a5171189b44750bbd9a1cea77fd13b914d83d66675  t06-uv20/donor/Step08GaussianPfaffianNonnormal.lean
4f494eac85365c4c58faa8222c57afcc63de3fbf9285d040e8505ac4455b401b  t06-uv20/donor/Step08GaussianPfaffianNonnormal.olean
7571be0256b2d07455a54e68e5261480144b41ddba9f1c77685cddf26863ba3a  t06-uv20/donor/step08-gaussian-pfaffian-nonnormal-replay.log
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
'Paper.form_complex_smul_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.eval_gaussianBerezinAffinePolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.gaussian_pfaffian_complex_selfdual_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.gaussian_pfaffian_real_charge_nonnormal' depends on axioms: [propext, Classical.choice, Quot.sound]
