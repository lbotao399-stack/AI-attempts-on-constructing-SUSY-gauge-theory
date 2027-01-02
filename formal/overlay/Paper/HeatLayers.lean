import Paper.GluinoGap
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # From a heat bound to an eigenvalue count

The sharp split at one fourth of the eigenvalue and the layer
integrals give constants independent of the dimension of the matrix. -/

namespace Paper.LowModes
open Matrix YM.CF YM.CF.Lat MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
attribute [local instance] opCStarAlgebra
noncomputable section

section
variable {n : Type} [Fintype n]

/-- The high part integrates to one quarter. The diagonal bound 36t
for the low part integrates to 18 times the square of the potential. -/
theorem layers (V l f x : n → ℝ)
    (v : ∀ i, 0 ≤ V i) (h : ∀ i, 0 < l i)
    (p : ∑ j, x j ≤ ∑ i, V i * f i)
    (b : ∀ t > (0:ℝ),
      (∑ i, if t ≤ V i then f i else 0) ≤
        2 * (∑ i, if t ≤ V i then 36*t else 0) +
        2 * (∑ j, if t ≤ l j/4 then x j/l j else 0)) :
    ∑ j, x j ≤ 72 * ∑ i, V i ^ 2 := by
  let F := fun i => (Set.Ioc 0 (V i)).indicator (fun _ => f i)
  let G := fun i => (Set.Ioc 0 (V i)).indicator (fun t => 36*t)
  let H := fun j => (Set.Ioc 0 (l j/4)).indicator (fun _ => x j/l j)
  have a (i) : Integrable (F i) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have c (i) : Integrable (G i) :=
    ((continuous_const.mul continuous_id).integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have d (j) : Integrable (H j) :=
    (continuous_const.integrableOn_Ioc).integrable_indicator measurableSet_Ioc
  have e : ∀ t, (∑ i, F i t) ≤ 2 * (∑ i, G i t) + 2 * (∑ j, H j t) := by
    intro t
    by_cases r : 0 < t
    · simpa only [F,G,H,Set.indicator_apply,Set.mem_Ioc,r,true_and] using b t r
    simp [F,G,H,r]
  have u := integrable_finsetSum Finset.univ (fun i _ => a i)
  have w := (integrable_finsetSum Finset.univ (fun i _ => c i)).const_mul (2:ℝ)
  have y := (integrable_finsetSum Finset.univ (fun j _ => d j)).const_mul (2:ℝ)
  have q := integral_mono u (w.add y) e
  simp only [Pi.add_apply] at q
  change (∫ t, ∑ i, F i t) ≤ ∫ t, 2 * (∑ i, G i t) + 2 * (∑ j, H j t) at q
  rw [integral_add w y,integral_const_mul,integral_const_mul,integral_finsetSum _ (fun i _ => a i),
    integral_finsetSum _ (fun i _ => c i),integral_finsetSum _ (fun i _ => d i)] at q
  have r (i) : (∫ t, F i t) = V i * f i := by
    simp only [F,integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc,
      sub_zero,max_eq_left (v i),smul_eq_mul]
  have s (i) : (∫ t, G i t) = 18 * V i ^ 2 := by
    unfold G
    rw [integral_indicator measurableSet_Ioc,integral_const_mul,← intervalIntegral.integral_of_le (v i),
      integral_id]; ring
  have z (j) : (∫ t, H j t) = x j/4 := by
    have k := h j
    simp only [H,integral_indicator measurableSet_Ioc,setIntegral_const,Real.volume_real_Ioc,
      sub_zero,max_eq_left (by positivity : 0 ≤ l j/4),smul_eq_mul]
    field_simp
  simp_rw [r,s,z] at q
  rw [← Finset.mul_sum,← Finset.sum_div] at q
  linarith

theorem short_heat {l w : n → ℝ} (p : ∀ j, 0 < l j) (q : ∀ j, 0 ≤ w j)
    (b : ∀ u : ℝ, 0 < u → ∑ j, w j * Real.exp (-l j * u) ≤ 9 / (Real.exp 1 * u^2))
    {t : ℝ} (ht : 0 < t) :
    ∑ j, (if t ≤ l j / 4 then 0 else w j / l j) ≤ 36*t := by
  let z := (4*t)⁻¹
  have zp : 0 < z := by unfold z; positivity
  let μ := volume.restrict (Set.Ioi z)
  let h := fun (j : n) (u : ℝ) => w j * Real.exp (-l j * u)
  have ih (j) : Integrable (h j) μ :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos (p j)) z).const_mul _
  have m : ∀ j, (if t ≤ l j / 4 then 0 else w j / l j) ≤
      Real.exp 1 * ∫ u, h j u ∂μ := by
    intro j
    have pj := p j
    have qw := q j
    unfold h μ
    rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos pj),neg_div_neg_eq]
    split
    · positivity
    next d =>
      have u : 0 ≤ 1 + -l j * z := by
        unfold z
        field_simp
        linarith
      have a := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr u)
        (by positivity : 0 ≤ w j/l j)
      rw [Real.exp_add] at a
      exact le_trans (by simpa only [mul_one] using a) (by ring_nf; exact le_rfl)
  have io := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) zp
  have a : Integrable (fun u : ℝ => 9 / Real.exp 1 * u^(-2:ℝ)) μ := io.const_mul _
  have r : (∫ u, ∑ j, h j u ∂μ) ≤ ∫ u : ℝ, 9 / Real.exp 1 * u^(-2:ℝ) ∂μ := by
    refine integral_mono_ae (integrable_finsetSum Finset.univ (fun j _ => ih j)) a ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have up := zp.trans (show z < u from hu)
    refine (b u up).trans ?_
    rw [Real.rpow_neg up.le,Real.rpow_two]
    exact le_of_eq (by ring)
  rw [integral_finsetSum _ (fun j _ => ih j),integral_const_mul] at r
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => m j)).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left r (Real.exp_pos _).le).trans ?_
  unfold μ
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) zp]
  norm_num [Real.rpow_neg_one]
  unfold z
  field_simp
  linarith
end

section
variable {n : Type} [Fintype n]
variable [DecidableEq n] {k : Type} [Fintype k] [DecidableEq k]

theorem row_bound (X : Matrix n k ℂ) (h : ‖X‖ ≤ 1) (z : n → ℂ) :
    ∑ r, ‖(z ᵥ* X) r‖^2 ≤ ∑ i, ‖z i‖^2 := by
  have a := l2_opNorm_mulVec Xᴴ (WithLp.toLp 2 (star z))
  rw [l2_opNorm_conjTranspose] at a
  have b := pow_le_pow_left₀ (norm_nonneg _)
    (a.trans (mul_le_of_le_one_left (norm_nonneg _) h)) 2
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at b
  simpa [Matrix.mulVec_conjTranspose] using b

theorem column_norm (U : Matrix n n ℂ) (h : Uᴴ*U = 1) (z : n → ℂ) :
    ∑ i, ‖(U *ᵥ z) i‖^2 = ∑ j, ‖z j‖^2 := by
  change sq (U *ᵥ z) = sq z
  rw [← form_square,star_eq_conjTranspose,h,form_one]

theorem column_count (X : Matrix n k ℂ) (h : Xᴴ*X = 1) :
    ∑ j, (∑ r, ‖X j r‖^2) = (Fintype.card k:ℝ) := by
  rw [Finset.sum_comm]
  suffices g : ∀ r, ∑ j, ‖X j r‖^2 = 1 by simp [g]
  intro r
  change sq (fun j => X j r) = 1
  rw [sq_eq]
  change ((Xᴴ*X) r r).re = 1
  simp [h]

omit [DecidableEq k] in
theorem row_add (a b : k → ℂ) :
    ∑ r, ‖a r+b r‖^2 ≤ 2*∑ r, ‖a r‖^2 + 2*∑ r, ‖b r‖^2 := by
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ =>
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith [sq_nonneg (‖a i‖-‖b i‖)]

omit [DecidableEq k] in
theorem high_part (U : Matrix n n ℂ) (X : Matrix n k ℂ) (h : Uᴴ*U=1)
    {l : n → ℝ} (p : ∀ j, 0 < l j) (t : ℝ) :
    (∑ i, ∑ r, ‖(U * diagonal (fun j => if t ≤ l j/4 then ((Real.sqrt (l j) : ℂ)⁻¹)
      else 0) * X) i r‖^2) =
    ∑ j, if t ≤ l j/4 then (∑ r, ‖X j r‖^2)/l j else 0 := by
  rw [Finset.sum_comm,Matrix.mul_assoc]
  let d : n → ℂ := fun j => if t ≤ l j/4 then ((Real.sqrt (l j) : ℂ)⁻¹) else 0
  have s (r : k) : (∑ i, ‖(U * (diagonal d * X)) i r‖^2) =
      ∑ j, ‖d j * X j r‖^2 := by
    exact (column_norm U h (fun j => (diagonal d * X) j r)).trans (by simp only [diagonal_mul])
  change (∑ r, ∑ i, ‖(U * (diagonal d * X)) i r‖^2) = _
  simp_rw [s]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases u : t ≤ l j/4
  · simp only [d,if_pos u,norm_mul,mul_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg
      (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt (p j).le,← Finset.mul_sum]
    rw [div_eq_inv_mul]
  simp [d,u]

theorem low_part (U : Matrix n n ℂ) (X : Matrix n k ℂ) (h : ‖X‖ ≤ 1)
    {l : n → ℝ} (p : ∀ j, 0 < l j) (i : n)
    (heat : ∀ u : ℝ, 0 < u →
      ∑ j, ‖U i j‖^2 * Real.exp (-l j * u) ≤ 9 / (Real.exp 1 * u^2))
    {t : ℝ} (ht : 0 < t) :
    (∑ r, ‖(U * diagonal (fun j => if t ≤ l j/4 then 0
      else ((Real.sqrt (l j) : ℂ)⁻¹)) * X) i r‖^2) ≤ 36*t := by
  let d : n → ℂ := fun j => if t ≤ l j/4 then 0 else (Real.sqrt (l j) : ℂ)⁻¹
  refine (row_bound X h ((U * diagonal d) i)).trans ?_
  refine le_trans (le_of_eq ?_) (short_heat p (fun j => sq_nonneg ‖U i j‖) heat ht)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal]
  by_cases u : t ≤ l j/4
  · simp [d,u]
  simp only [d,if_neg u,norm_mul,mul_pow,norm_inv,Complex.norm_real,Real.norm_of_nonneg
    (Real.sqrt_nonneg _),inv_pow,Real.sq_sqrt (p j).le]
  rw [div_eq_mul_inv]

/-- A four-dimensional counting bound in a diagonalizing basis of the
positive kinetic matrix. The columns of X have been normalized after
applying its positive square root. -/
theorem count (U : Matrix n n ℂ) (X : Matrix n k ℂ) (h : Uᴴ*U=1) (e : Xᴴ*X=1)
    {l V : n → ℝ} (p : ∀ j, 0 < l j) (q : ∀ i, 0 ≤ V i)
    (heat : ∀ i, ∀ u : ℝ, 0 < u →
      ∑ j, ‖U i j‖^2 * Real.exp (-l j * u) ≤ 9 / (Real.exp 1 * u^2))
    (b : (Fintype.card k:ℝ) ≤ ∑ i, V i * ∑ r,
      ‖(U * diagonal (fun j => (Real.sqrt (l j) : ℂ)⁻¹) * X) i r‖^2) :
    (Fintype.card k:ℝ) ≤ 72 * ∑ i, V i ^ 2 := by
  have u : ‖X‖ ≤ 1 := by
    cases isEmpty_or_nonempty k with
    | inl g => rw [show X=0 from Subsingleton.elim _ _,norm_zero]; exact zero_le_one
    | inr g =>
      have i := l2_opNorm_conjTranspose_mul_self X
      rw [e,norm_one] at i
      nlinarith
  rw [← column_count X e] at b ⊢
  refine layers V l _ _ q p b ?_
  intro t ht
  let d := fun j => (Real.sqrt (l j) : ℂ)⁻¹
  let A := U * diagonal (fun j => if t ≤ l j/4 then 0 else d j) * X
  let B := U * diagonal (fun j => if t ≤ l j/4 then d j else 0) * X
  have eq : U * diagonal d * X = A+B := by
    unfold A B
    rw [← Matrix.add_mul,← Matrix.mul_add,Matrix.diagonal_add]
    congr 3
    funext j
    split <;> simp
  change (∑ i, if t ≤ V i then (∑ r, ‖(U * diagonal d * X) i r‖^2) else 0) ≤ _
  rw [eq,← high_part U X h p t,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases g : t ≤ V i
  · rw [if_pos g,if_pos g]
    exact (row_add (A i) (B i)).trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (low_part U X u p i (heat i) ht) (by norm_num)) _)
  rw [if_neg g,if_neg g,mul_zero,zero_add]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
end

end
end Paper.LowModes
