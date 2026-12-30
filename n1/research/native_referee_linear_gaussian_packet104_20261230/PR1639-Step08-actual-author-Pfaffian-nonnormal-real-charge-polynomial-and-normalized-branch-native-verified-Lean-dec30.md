EXACT strict actual author 27e9295f Paper.Pfaffian dependency, priority exact overlay + pinned v4.32 libraries; trust0 warningsAsError exit0 both sequential modules. Eight declarations standard three axioms only. Native exact complex polynomial extension of author's normal-only Pfaffian square, by Hermitian selfdual real line and infinitely many real roots, then exact real charge C.map star=C, C²=−1 selfdual decomposition; no normality assumption. Actual normalized continuous matrix-path Pf branch, exact same native unnormalized Pf convention, no assumed sign selection; continuous determinant logarithm and selfduality are explicit path inputs. Actual positive linear fluctuation mathematical suppliers separately verified. No full Step08 nonlinear or all-history source claim. Exact source/log hashes and files:
f54f6b74fa06b80002d4cd64dc891f8d39aad9b3c9732a1d328f35f7a7dc2892  t06-uv20/donor/Step08PfaffianPolynomialLine.lean
9cddd01b1017e70b00c1d1189742c428f3d94787b5cad9b30cad0ed80e03e03f  t06-uv20/donor/Step08PfaffianPolynomialLine.olean
b69abf02cd1ccbd3f887b3863303a9012baa5f02d97b665e43db0b1a2f5d2519  t06-uv20/donor/Step08PfaffianRealCharge.lean
5947353b7849fa6015947ef1606ee0ed1b1e16ee62ef00f075fd1dda1bbb74a6  t06-uv20/donor/Step08PfaffianRealCharge.olean
57c820684193463ed58e914a89c5a0c886c94c16f1a15cfed4d3aa30ab2c6d9b  t06-uv20/donor/step08-pfaffian-polynomial-line-replay.log
aca38e4a31c69c40186128ef56aa2d035b63f15e243340d2dd2af314024e8096  t06-uv20/donor/step08-pfaffian-real-charge-replay.log
import Paper.Pfaffian
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Complex.Log

namespace Paper
open Matrix Complex Equiv
noncomputable section
variable {ι n : Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]

/-- The author's exact unnormalized Pfaffian polynomial over complex polynomials. -/
def pfaffianPolynomial (e : ι × Bool ≃ n) (A : Matrix n n (Polynomial ℂ)) :
    Polynomial ℂ :=
  ∑ s : Perm (ι × Bool), (Perm.sign s : ℤ) *
    ∏ i, A (e (s (i,false))) (e (s (i,true)))

omit [Fintype n] [DecidableEq n] in
theorem eval_pfaffianPolynomial (e : ι × Bool ≃ n) (A : Matrix n n (Polynomial ℂ))
    (z : ℂ) :
    Polynomial.eval z (pfaffianPolynomial e A)=
      pfaffian e (A.map (Polynomial.eval z)) := by
  unfold pfaffianPolynomial pfaffian
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_intCast,
    Polynomial.eval_prod, Matrix.map_apply]

def affinePolyMatrix (H G : Matrix n n ℂ) : Matrix n n (Polynomial ℂ) :=
  fun i j => Polynomial.C (H i j)+Polynomial.X*Polynomial.C (G i j)

omit [Fintype n] [DecidableEq n] in
theorem eval_affinePolyMatrix (H G : Matrix n n ℂ) (z : ℂ) :
    (affinePolyMatrix H G).map (Polynomial.eval z)=H+z • G := by
  ext i j
  simp [affinePolyMatrix]
  exact mul_comm _ _

theorem eval_detPolyMatrix (A : Matrix n n (Polynomial ℂ)) (z : ℂ) :
    Polynomial.eval z (det A)=det (A.map (Polynomial.eval z)) :=
  (Polynomial.evalRingHom z).map_det A

/-- Existing author's normal-matrix Pfaffian-square identity extends to the
complex span of two Hermitian C-selfdual matrices, by a genuine polynomial
identity (normality is NOT assumed for their complex combination). -/
theorem pfaffian_sq_complex_selfdual_line (e : ι × Bool ≃ n)
    (C H G : Matrix n n ℂ) (hH : IsSelfAdjoint H) (hG : IsSelfAdjoint G)
    (hHC : Hᵀ*C=C*H) (hGC : Gᵀ*C=C*G) (z : ℂ) :
    pfaffian e (C*(H+z•G))^2=det (H+z•G)*pfaffian e C^2 := by
  let P : Polynomial ℂ :=
    (pfaffianPolynomial e (affinePolyMatrix (C*H) (C*G)))^2 -
    det (affinePolyMatrix H G)*Polynomial.C (pfaffian e C^2)
  have evalP (z : ℂ) : P.eval z =
      pfaffian e (C*(H+z•G))^2-det (H+z•G)*pfaffian e C^2 := by
    dsimp [P]
    rw [Polynomial.eval_sub, Polynomial.eval_pow, eval_pfaffianPolynomial,
      eval_affinePolyMatrix, Polynomial.eval_mul, eval_detPolyMatrix,
      eval_affinePolyMatrix, Polynomial.eval_C, mul_add, Matrix.mul_smul]
  have root (t : ℝ) : P.IsRoot (t:ℂ) := by
    rw [Polynomial.IsRoot,evalP]
    have hh : IsSelfAdjoint (H+(t:ℂ)•G) := by
      unfold IsSelfAdjoint
      rw [star_add,star_smul, hH, hG]
      simp
    have hn : IsStarNormal (H+(t:ℂ)•G) := hh.isStarNormal
    have hC : (H+(t:ℂ)•G)ᵀ*C=C*(H+(t:ℂ)•G) := by
      rw [transpose_add,transpose_smul,add_mul,Matrix.smul_mul,mul_add,
        Matrix.mul_smul,hHC,hGC]
    exact sub_eq_zero.mpr (pfaffian_sq e C _ hn hC)
  have hi : Set.Infinite {x : ℂ | P.IsRoot x} := by
    refine (Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_
    rintro x ⟨t,rfl⟩
    exact root t
  have hP : P=0 := Polynomial.eq_zero_of_infinite_isRoot P hi
  have ev := evalP z
  rw [hP,Polynomial.eval_zero] at ev
  exact sub_eq_zero.mp ev.symm

#print axioms eval_pfaffianPolynomial
#print axioms eval_affinePolyMatrix
#print axioms eval_detPolyMatrix
#print axioms pfaffian_sq_complex_selfdual_line
/-- No normality is needed once a polynomial square root has been supplied. -/
theorem pfaffian_sq_of_polynomial_square_root (e : ι × Bool ≃ n)
    (C D : Matrix n n ℂ) (h : Dᵀ*C=C*D)
    (p : Polynomial ℂ) (hp : Polynomial.aeval D p*Polynomial.aeval D p=D) :
    pfaffian e (C*D)^2=det D*pfaffian e C^2 := by
  have a : C*D=(Polynomial.aeval D p)ᵀ*C*Polynomial.aeval D p := by
    rw [transpose_aeval,intertwine_aeval h,mul_assoc,hp]
  have d : det D=det (Polynomial.aeval D p)^2 := by rw [sq,← det_mul,hp]
  rw [a,pfaffian_congr,d]; ring

omit [Fintype n] [DecidableEq n] in
theorem pfaffian_continuous_explicit (e : ι × Bool ≃ n) :
    Continuous fun A : Matrix n n ℂ => pfaffian e A := by
  unfold pfaffian
  exact continuous_finsetSum _ fun s _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ => continuous_id.matrix_elem _ _)

/-- A unit-normalized continuous square root on an interval has no sign jump. -/
theorem actual_pfaffian_normalized_branch
    (e : ι × Bool ≃ n) (C : Matrix n n ℂ)
    (K : ℝ → Matrix n n ℂ) (L : ℝ → ℂ)
    (hC : pfaffian e C ≠ 0)
    (hK : ContinuousOn K (Set.Icc 0 1))
    (hL : ContinuousOn L (Set.Icc 0 1))
    (hK0 : K 0 = 1) (hL0 : L 0 = 0)
    (hdet : ∀ t ∈ Set.Icc (0:ℝ) 1, det (K t) = Complex.exp (L t))
    (hpf : ∀ t ∈ Set.Icc (0:ℝ) 1,
      pfaffian e (C*K t)^2 = det (K t)*pfaffian e C^2) :
    ∀ t ∈ Set.Icc (0:ℝ) 1,
      pfaffian e (C*K t) = pfaffian e C * Complex.exp (L t/2) := by
  let f : ℝ → ℂ := fun t => pfaffian e (C*K t) /
    (pfaffian e C * Complex.exp (L t/2))
  have hf : ContinuousOn f (Set.Icc 0 1) := by
    apply ContinuousOn.div
    · exact (pfaffian_continuous_explicit e).comp_continuousOn (continuousOn_const.mul hK)
    · exact continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn (hL.div_const 2))
    · intro t ht
      exact mul_ne_zero hC (Complex.exp_ne_zero _)
  have hf0 : f 0=1 := by simp [f, hK0, hL0, hC]
  have hf2 : ∀ t ∈ Set.Icc (0:ℝ) 1, f t^2=1 := by
    intro t ht
    dsimp [f]
    rw [div_pow, hpf t ht, hdet t ht, mul_pow, ← Complex.exp_nat_mul]
    norm_num
    rw [show 2*(L t/2)=L t by ring]
    field_simp [hC, Complex.exp_ne_zero]
  have hfset : ∀ t ∈ Set.Icc (0:ℝ) 1, f t=1 ∨ f t= -1 := by
    intro t ht
    have hh : (f t-1)*(f t+1)=0 := by linear_combination hf2 t ht
    rcases mul_eq_zero.mp hh with hh|hh
    · left; linear_combination hh
    · right; linear_combination hh
  -- Apply connectedness/IVT to the real part, excluding any sign switch.
  have hRe : ContinuousOn (fun t => (f t).re) (Set.Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn hf
  intro t ht
  have heq : f t=1 := by
    rcases hfset t ht with he|he
    · exact he
    · have h0 : (f 0).re=1 := by simp [hf0]
      have ht' : (f t).re= -1 := by simp [he]
      have hmid : (0:ℝ) ∈ Set.Icc ((f t).re) ((f 0).re) := by simp [h0,ht']
      obtain ⟨u,hu,hfu⟩ := intermediate_value_Icc' (a:=0) (b:=t) ht.1
        (hRe.mono (Set.Icc_subset_Icc le_rfl ht.2)) hmid
      have hu' : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans ht.2⟩
      rcases hfset u hu' with h|h <;> simp [h] at hfu
  simpa using (div_eq_iff (mul_ne_zero hC (Complex.exp_ne_zero _))).mp heq

#print axioms pfaffian_sq_of_polynomial_square_root
#print axioms actual_pfaffian_normalized_branch
end
end Paper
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
'Paper.eval_pfaffianPolynomial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.eval_affinePolyMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.eval_detPolyMatrix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.pfaffian_sq_complex_selfdual_line' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.pfaffian_sq_of_polynomial_square_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.actual_pfaffian_normalized_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.pfaffian_sq_real_charge_nonnormal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Paper.pfaffian_real_charge_normalized_path' depends on axioms: [propext, Classical.choice, Quot.sound]
