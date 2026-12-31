import TargetReconstruction.Statements.AuxiliarySplit
import Paper.Average

namespace TargetReconstruction.Step05
open Matrix Paper
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Heat
variable {n : Type} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false

/-- The generator combination from one row. -/
def row (A : Matrix n n ℂ) (p : n) : Grass n := ∑ q, A p q • gen q

lemma central (A : Matrix n n ℂ) (y : Grass n) : Paper.form A * y = y * Paper.form A :=
  (Subalgebra.mem_center_iff.mp (form_even A) y).symm

/-- Include one extra zero term before shifting indices. -/
lemma expand (A : Matrix n n ℂ) :
    gaussianOn A = (∑ k ∈ Finset.range (Fintype.card n + 1),
      ((k+1).factorial : ℂ)⁻¹ • Paper.form A ^ (k+1)) + 1 := by
  have e := Finset.sum_range_succ' (fun k => (k.factorial : ℂ)⁻¹ • Paper.form A ^ k)
    (Fintype.card n + 1)
  rw [Finset.sum_range_succ, power_zero (form_body A)] at e
  simpa [gaussianOn] using e

lemma factorial_cancel (k : ℕ) : ((k+1).factorial : ℂ)⁻¹ * ↑(k+1) = (k.factorial : ℂ)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, _root_.mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)), mul_one]

lemma left_gen (p q : n) (x : Grass n) :
    leftDeriv p (gen q * x) = (if p = q then x else 0) - gen q * leftDeriv p x := by
  refine (CliffordAlgebra.contractLeft_ι_mul (Q := (0 : QuadraticForm ℂ (n → ℂ)))
    (LinearMap.proj p) (Pi.single q 1) x).trans ?_
  change (Pi.single q (1:ℂ) : n → ℂ) p • x - _ = _
  by_cases h : p = q
  · subst q
    simp only [Pi.single_eq_same, one_smul, if_true]
    rfl
  · simp only [Pi.single_eq_of_ne h, zero_smul, if_neg h]
    rfl

lemma left_row (A : Matrix n n ℂ) (p q : n) (x : Grass n) :
    leftDeriv p (row A q * x) = A q p • x - row A q * leftDeriv p x := by
  simp only [row, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, left_gen,
    smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma left_form {A : Matrix n n ℂ} (ha : Aᵀ = -A) (p : n) (x : Grass n) :
    leftDeriv p (Paper.form A * x) = row A p * x + Paper.form A * leftDeriv p x := by
  have e : ∀ y, Paper.form A * y = (1/2:ℂ) • ∑ q, gen q * (row A q * y) := by
    intro y
    simp only [row, Paper.form, smul_mul_assoc, Finset.sum_mul, Finset.mul_sum, mul_smul_comm, mul_assoc]
  have h : ∀ q, A q p = -A p q := fun q => congrArg (fun M => M p q) ha
  rw [e, map_smul, map_sum, e]
  simp only [left_gen, left_row, mul_sub, mul_smul_comm, h, neg_smul, mul_neg,
    sub_sub_eq_add_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_neg_distrib]
  have r : ∑ q, A p q • (gen q * x) = row A p * x := by
    simp only [row, Finset.sum_mul, smul_mul_assoc]
  rw [r]
  module

lemma left_power {A : Matrix n n ℂ} (ha : Aᵀ = -A) (p : n) (k : ℕ) :
    leftDeriv p (Paper.form A ^ (k+1)) = (↑(k+1) : ℂ) • (row A p * Paper.form A ^ k) := by
  induction k with
  | zero =>
    have e : leftDeriv p (1 : Grass n) = 0 := CliffordAlgebra.contractLeft_one ..
    rw [pow_succ', left_form ha, pow_zero, e]
    simp
  | succ k ih =>
    rw [pow_succ', left_form ha, ih, mul_smul_comm, ← mul_assoc, central,
      mul_assoc, ← pow_succ']
    push_cast
    module

lemma left_gaussian {A : Matrix n n ℂ} (ha : Aᵀ = -A) (p : n) :
    leftDeriv p (gaussianOn A) = row A p * gaussianOn A := by
  have e : leftDeriv p (1 : Grass n) = 0 := CliffordAlgebra.contractLeft_one ..
  conv_lhs => rw [expand, map_add, e, add_zero, map_sum]
  conv_rhs => rw [gaussianOn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, left_power ha, smul_smul, factorial_cancel, mul_smul_comm]

/-- Differentiate after applying any linear functional. -/
def Weak (f : ℝ → Grass n) (v : Grass n) (u : ℝ) : Prop :=
  ∀ φ : Grass n →ₗ[ℂ] ℂ, HasDerivAt (fun t => φ (f t)) (φ v) u

lemma weak_mul {f g : ℝ → Grass n} {v w : Grass n} {u : ℝ}
    (hf : Weak f v u) (hg : Weak g w u) :
    Weak (fun t => f t * g t) (v * g u + f u * w) u := by
  intro φ
  let b := Module.finBasis ℂ (Grass n)
  have e (x y : Grass n) : φ (x*y) = ∑ i, b.coord i x * φ (b i * y) := by
    conv_lhs => rw [← b.sum_repr x, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul]; rfl
  conv => arg 1; ext t; rw [e]
  rw [map_add, e v, e (f u), ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  exact (hf (b.coord i)).fun_mul (hg (φ.comp (LinearMap.mulLeft ℂ (b i))))

lemma weak_form {A : ℝ → Matrix n n ℂ} {B : Matrix n n ℂ} {u : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) u) :
    Weak (fun t => Paper.form (A t)) (Paper.form B) u := by
  intro φ
  simp only [Paper.form, map_smul, map_sum, smul_eq_mul]
  apply HasDerivAt.const_mul
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  exact (h i j).mul_const _

lemma weak_power {A : ℝ → Matrix n n ℂ} {B : Matrix n n ℂ} {u : ℝ}
    (h : Weak (fun t => Paper.form (A t)) (Paper.form B) u) (k : ℕ) :
    Weak (fun t => Paper.form (A t) ^ (k+1))
      ((↑(k+1) : ℂ) • (Paper.form B * Paper.form (A u) ^ k)) u := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp only [pow_succ' _ (k+1)]
    convert weak_mul h ih using 1
    rw [mul_smul_comm, ← mul_assoc, central (A u), mul_assoc, ← pow_succ']
    push_cast
    module

lemma weak_gaussian {A : ℝ → Matrix n n ℂ} {B : Matrix n n ℂ} {u : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) u) :
    Weak (fun t => gaussianOn (A t)) (Paper.form B * gaussianOn (A u)) u := by
  intro φ
  have e (k : ℕ) : HasDerivAt (fun t => φ (((k+1).factorial : ℂ)⁻¹ • Paper.form (A t) ^ (k+1)))
      (φ (Paper.form B * ((k.factorial : ℂ)⁻¹ • Paper.form (A u) ^ k))) u := by
    simp only [map_smul, smul_eq_mul]
    refine ((weak_power (weak_form h) k φ).const_mul _).congr_deriv ?_
    rw [mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, factorial_cancel]
  conv => arg 1; ext t; dsimp only; rw [expand, map_add, map_sum]
  rw [gaussianOn, Finset.mul_sum, map_sum]
  exact (HasDerivAt.fun_sum (fun i _ => e i)).add_const _

def T (H : Matrix n n ℂ) (u : ℝ) := cfc (fun x : ℝ => Real.tanh (u*x/2)) H

def weight (H : Matrix n n ℂ) (u : ℝ) : ℂ :=
  Real.exp ((trace (cfc (fun x : ℝ => Real.log (Real.cosh (u*x/2))) H)).re / 2)

def kernel (C Γ X : Matrix n n ℂ) := (1/2 : ℂ) • (C * (1 + Γ * X))

def velocity (C Γ H X : Matrix n n ℂ) := (1/4 : ℂ) • (C * Γ * H * (1 - X^2))

lemma cfc_entry {H : Matrix n n ℂ} (h : H.IsHermitian)
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {u : ℝ}
    (d : ∀ x, HasDerivAt (fun t => f t x) (g x) u) (i j : n) :
    HasDerivAt (fun t => cfc (f t) H i j) (cfc g H i j) u := by
  simp only [h.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Function.comp_apply]
  refine HasDerivAt.fun_sum fun k _ => ?_
  exact ((d _).ofReal_comp.const_mul _).mul_const _

lemma cfc_trace {H : Matrix n n ℂ} (h : H.IsHermitian) (f : ℝ → ℝ) :
    trace (cfc f H) = ↑(∑ i, f (h.eigenvalues i)) := by
  rw [h.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.star_mul_self_of_mem h.eigenvectorUnitary.property, one_mul, trace_diagonal,
    Complex.ofReal_sum]
  rfl

lemma tanh_deriv (u x : ℝ) : HasDerivAt (fun t => Real.tanh (t*x/2))
    ((1/2:ℝ) • (x * (1 - Real.tanh (u*x/2)^2))) u := by
  have d := ((hasDerivAt_id' u).mul_const x).div_const 2
  simp only [Real.tanh_eq_sinh_div_cosh, smul_eq_mul]
  have hn := (Real.cosh_pos (u*x/2)).ne'
  refine (d.sinh.div d.cosh hn).congr_deriv ?_
  field_simp

lemma log_deriv (u x : ℝ) : HasDerivAt (fun t => Real.log (Real.cosh (t*x/2)))
    (x * Real.tanh (u*x/2) / 2) u := by
  have d := ((hasDerivAt_id' u).mul_const x).div_const 2
  refine (d.cosh.log (Real.cosh_pos _).ne').congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  ring

lemma T_deriv {H : Matrix n n ℂ} (h : IsSelfAdjoint H) (u : ℝ) (i j : n) :
    HasDerivAt (fun t => T H t i j)
      (((1/2:ℂ) • (H * (1 - T H u ^ 2)) : Matrix n n ℂ) i j) u := by
  have c (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ H) := H.finite_real_spectrum.continuousOn _
  have d := cfc_entry (H := H) h (f := fun t x => Real.tanh (t*x/2))
    (g := fun x => (1/2:ℝ) • (x * (1 - Real.tanh (u*x/2)^2))) (tanh_deriv u) i j
  rw [cfc_smul _ _ H (c _), cfc_mul _ _ H (c _) (c _), cfc_id' ℝ H h,
    cfc_sub _ _ H (c _) (c _), cfc_const _ H h, map_one, cfc_pow _ _ H (c _) h,
    ← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] at d
  exact d

lemma weight_deriv {H : Matrix n n ℂ} (h : IsSelfAdjoint H) (u : ℝ) :
    HasDerivAt (weight H) (trace (H * T H u) / 4 * weight H u) u := by
  have hh : H.IsHermitian := h
  have e : trace (H * T H u) =
      ↑(∑ i, hh.eigenvalues i * Real.tanh (u*hh.eigenvalues i/2)) := by
    rw [← cfc_trace hh (fun x => x * Real.tanh (u*x/2)),
      cfc_mul _ _ H (continuousOn_id' _) (H.finite_real_spectrum.continuousOn _), cfc_id' ℝ H h]
    rfl
  unfold weight
  simp only [e, cfc_trace hh, Complex.ofReal_re]
  have d := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => log_deriv u (hh.eigenvalues i))
  refine (d.div_const 2).exp.ofReal_comp.congr_deriv ?_
  rw [← Finset.sum_div]
  push_cast
  ring

lemma kernel_deriv (C Γ : Matrix n n ℂ) {H : Matrix n n ℂ} (h : IsSelfAdjoint H)
    (u : ℝ) (i j : n) :
    HasDerivAt (fun t => kernel C Γ (T H t) i j) (velocity C Γ H (T H u) i j) u := by
  have e (X : Matrix n n ℂ) : kernel C Γ X = (1/2:ℂ) • (C + C * Γ * X) := by
    rw [kernel, mul_add, mul_one, mul_assoc]
  have b : velocity C Γ H (T H u) =
      (1/2:ℂ) • (C * Γ * ((1/2:ℂ) • (H * (1 - T H u ^ 2)))) := by
    rw [velocity, mul_smul_comm, smul_smul, ← mul_assoc]
    norm_num
  simp only [e, b, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  apply HasDerivAt.const_mul
  apply HasDerivAt.const_add
  simp only [Matrix.mul_apply]
  refine HasDerivAt.fun_sum fun k _ => ?_
  exact (T_deriv h u k j).const_mul _

lemma form_sub (A B : Matrix n n ℂ) :
    Paper.form (A - B) = Paper.form A - Paper.form B := by
  rw [eq_sub_iff_add_eq, ← form_add, sub_add_cancel]

lemma symmetric {S : Matrix n n ℂ} (h : Sᵀ = S) : Paper.form S = 0 := by
  have e : Paper.form S = -Paper.form S := by
    unfold Paper.form
    conv_rhs => rw [Finset.sum_comm]
    rw [← smul_neg, ← Finset.sum_neg_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun p _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [gen_swap p q, smul_neg, show S p q = S q p from congrArg (fun M => M q p) h]
  have z : (2:ℂ) • Paper.form S = 0 := by rw [two_smul, ← sub_neg_eq_add, ← e, sub_self]
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

lemma mixed (B A : Matrix n n ℂ) (E : Grass n) :
    (∑ p, ∑ q, (-(1/2:ℂ) * B p q) • (gen p * (row A q * E))) =
      -(Paper.form (B * A) * E) := by
  simp only [Paper.form, row, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum,
    Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc,
    smul_smul, neg_mul, neg_smul, Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => Finset.sum_comm

lemma row_swap (A : Matrix n n ℂ) (p q : n) :
    row A q * row A p = -(row A p * row A q) := by
  simpa only [map_mul, map_neg, subst_gen, row] using congrArg (Paper.subst A) (gen_swap q p)

lemma second {A : Matrix n n ℂ} (ha : Aᵀ = -A) (B : Matrix n n ℂ) :
    (∑ p, ∑ q, (-(1/2:ℂ) * B p q) • leftDeriv p (leftDeriv q (gaussianOn A))) =
      (-(1/2:ℂ) * trace (B * A)) • gaussianOn A - Paper.form (Aᵀ * B * A) * gaussianOn A := by
  have d (p q : n) : leftDeriv p (leftDeriv q (gaussianOn A)) =
      A q p • gaussianOn A + (row A p * row A q) * gaussianOn A := by
    rw [left_gaussian ha, left_row, left_gaussian ha, ← mul_assoc, row_swap A p q,
      neg_mul, sub_neg_eq_add]
  have r (p : n) : Paper.subst A (gen p) = row A p := subst_gen A p
  rw [← subst_form]
  simp only [d, smul_add, Finset.sum_add_distrib, Paper.form, map_smul, map_sum,
    map_mul, r, trace, diag_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_smul,
    Finset.mul_sum, smul_mul_assoc, Finset.smul_sum, smul_smul, neg_mul,
    neg_smul, Finset.sum_neg_distrib, mul_assoc, sub_eq_add_neg]

def quadratic (C W A : Matrix n n ℂ) :=
  (1/4:ℂ) • (C * (W - star W)) - C * star W * C * A - Aᵀ * (star W * C) * A

lemma heat_gaussian (C W : Matrix n n ℂ) {A : Matrix n n ℂ} (ha : Aᵀ = -A) :
    heat C W (gaussianOn A) =
      (-(1/2:ℂ) * trace (star W * C * A) - trace W / 4) • gaussianOn A +
      Paper.form (quadratic C W A) * gaussianOn A := by
  simp only [heat, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.id_apply]
  rw [second ha]
  simp only [left_gaussian ha]
  rw [mixed, quadratic, form_sub, form_sub, sub_mul, sub_mul, sub_smul]
  abel

lemma intertwine {C Γ H : Matrix n n ℂ} (hc : (C * Γ)ᵀ = -(C * Γ))
    (hw : (C * (Γ * H))ᵀ = -(C * (Γ * H))) :
    Hᵀ * (C * Γ) = C * Γ * H := by
  rw [← mul_assoc, transpose_mul, hc, mul_neg, neg_inj] at hw
  exact hw

lemma laws {C Γ H : Matrix n n ℂ} (h : IsSelfAdjoint H) (u : ℝ)
    (hi : Hᵀ * (C * Γ) = C * Γ * H) :
    (T H u)ᵀ * (C * Γ) = C * Γ * T H u ∧ T H u * H = H * T H u := by
  unfold T
  obtain ⟨p,hp⟩ := cfc_is_polynomial H h (fun x => Real.tanh (u*x/2))
  rw [hp, transpose_aeval]
  exact ⟨intertwine_aeval hi p, intertwine_aeval (C := H) rfl p⟩

lemma skew {C Γ X : Matrix n n ℂ} (hc : Cᵀ = -C) (hg : (C * Γ)ᵀ = -(C * Γ))
    (hx : Xᵀ * (C * Γ) = C * Γ * X) : (kernel C Γ X)ᵀ = -kernel C Γ X := by
  rw [kernel, mul_add, mul_one, ← mul_assoc, transpose_smul, transpose_add,
    transpose_mul, hg, mul_neg, hx, hc, ← neg_add, smul_neg]

lemma remainder {C Γ H X : Matrix n n ℂ} (hc : Cᵀ = -C) (hg : (C * Γ)ᵀ = -(C * Γ))
    (gg : Γ * Γ = 1) (hi : Hᵀ * (C * Γ) = C * Γ * H)
    (hx : Xᵀ * (C * Γ) = C * Γ * X) (comm : X * H = H * X) :
    (C * (H * X) - C * Γ * (H * X) * Γ)ᵀ = C * (H * X) - C * Γ * (H * X) * Γ := by
  have g : Γᵀ * C = C * Γ := by
    rw [transpose_mul, hc, mul_neg, neg_inj] at hg
    exact hg
  have e : (C * Γ * (H * X) * Γ)ᵀ = -(C * (H * X)) := by
    rw [transpose_mul, transpose_mul, hg, mul_neg, transpose_mul, mul_assoc Xᵀ, hi,
      ← mul_assoc Xᵀ, hx, mul_assoc (C * Γ), comm, mul_neg, ← mul_assoc, ← mul_assoc Γᵀ C,
      g, mul_assoc C Γ Γ, gg, mul_one]
  have f := congrArg Matrix.transpose e
  rw [transpose_transpose, transpose_neg] at f
  rw [transpose_sub, e, f]
  abel

lemma contraction {C Γ H : Matrix n n ℂ} (cc : C * C = -1) (gg : Γ * Γ = 1)
    (s : star (Γ * H) = H * Γ) (X : Matrix n n ℂ) :
    star (Γ * H) * C * kernel C Γ X = -(1/2:ℂ) • (H * Γ + H * X) := by
  rw [s, kernel, mul_smul_comm, mul_assoc (H * Γ), ← mul_assoc C, cc, neg_one_mul,
    mul_neg, mul_add, mul_one, mul_assoc H, ← mul_assoc Γ, gg, one_mul, smul_neg, neg_smul]

lemma scalar_part {C Γ H : Matrix n n ℂ} (cc : C * C = -1) (gg : Γ * Γ = 1)
    (s : star (Γ * H) = H * Γ) (X : Matrix n n ℂ) :
    -(1/2:ℂ) * trace (star (Γ * H) * C * kernel C Γ X) - trace (Γ * H) / 4 =
      trace (H * X) / 4 := by
  rw [contraction cc gg s, trace_smul, trace_add, smul_eq_mul, trace_mul_comm Γ H]
  ring

lemma quadratic_part {C Γ H X : Matrix n n ℂ} (cc : C * C = -1) (gg : Γ * Γ = 1)
    (s : star (Γ * H) = H * Γ) (ha : (kernel C Γ X)ᵀ = -kernel C Γ X)
    (comm : X * H = H * X) :
    quadratic C (Γ * H) (kernel C Γ X) =
      velocity C Γ H X + (1/4:ℂ) • (C * (H * X) - C * Γ * (H * X) * Γ) := by
  rw [quadratic, ha, mul_assoc C (star (Γ * H)) C, mul_assoc C (star (Γ * H) * C),
    mul_assoc (-kernel C Γ X), contraction cc gg s, s, kernel, velocity]
  have e (Y : Matrix n n ℂ) : X * (H * Y) = H * (X * Y) := by
    rw [← mul_assoc, comm, mul_assoc]
  simp only [neg_mul, smul_mul_assoc, mul_smul_comm, mul_add, add_mul,
    mul_sub, mul_one, sq, mul_assoc, e]
  module

lemma state_eq (C Γ H : Matrix n n ℂ) (u : ℝ) :
    heatState C Γ H u = weight H u • gaussianOn (kernel C Γ (T H u)) := by
  unfold heatState weight kernel T
  rw [mul_smul_comm, ← Complex.coe_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat]

lemma solve {C Γ H : Matrix n n ℂ} (cc : C * C = -1) (hc : Cᵀ = -C)
    (gg : Γ * Γ = 1) (h : IsSelfAdjoint H) (hw : (C * (Γ * H))ᵀ = -(C * (Γ * H)))
    (sg : star Γ = Γ) (hg : (C * Γ)ᵀ = -(C * Γ)) (u : ℝ) :
    Weak (heatState C Γ H) (heat C (Γ * H) (heatState C Γ H u)) u := by
  intro φ
  have hi := intertwine hg hw
  obtain ⟨hx, comm⟩ := laws h u hi
  have ha := skew hc hg hx
  have s : star (Γ * H) = H * Γ := by rw [star_mul, show star H = H from h, sg]
  have z : Paper.form ((1/4:ℂ) • (C * (H * T H u) - C * Γ * (H * T H u) * Γ)) = 0 := by
    apply symmetric
    rw [transpose_smul, remainder hc hg gg hi hx comm]
  simp only [state_eq, map_smul, smul_eq_mul]
  rw [heat_gaussian C _ ha, scalar_part cc gg s, quadratic_part cc gg s ha comm,
    form_add, z, add_zero, map_add, map_smul, smul_eq_mul]
  have d := weak_gaussian (A := fun t => kernel C Γ (T H t)) (kernel_deriv C Γ h u) φ
  refine ((weight_deriv h u).fun_mul d).congr_deriv ?_
  dsimp only
  ring

end Heat

theorem heatFlow : HeatFlow := by
  intro n _ _ C Γ H cc hc _ gg h hw sg hg φ u
  exact Heat.solve cc hc gg h hw sg hg u φ


end
end TargetReconstruction.Step05
