import Mathlib

/-! # Matrices with a gap and exponentially small entries

A matrix with a gap has an inverse with exponentially small entries, and the logarithm of its determinant is a sum of
local terms. Everything comes from the series in powers of `1-κK`. -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
section
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma entry_le (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ ‖A‖ := by
  have h := l2_opNorm_mulVec A (EuclideanSpace.single j (1:ℂ))
  rw [EuclideanSpace.norm_single,norm_one,mul_one] at h
  refine le_trans ?_ h
  have := PiLp.norm_apply_le (WithLp.toLp 2 (A.mulVec (EuclideanSpace.single j (1:ℂ)).ofLp)) i
  refine le_trans (le_of_eq ?_) this
  simp
/-- Schur's test. -/
lemma schur_test (A : Matrix n n ℂ) {M : ℝ} (hM : 0 ≤ M) (r : ∀ i, ∑ j, ‖A i j‖ ≤ M) (c : ∀ j, ∑ i, ‖A i j‖ ≤ M) : ‖A‖ ≤ M := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  have e : ∀ i, ‖∑ j, A i j*x j‖^2 ≤ M*∑ j, ‖A i j‖*‖x j‖^2 := fun i => by
    have a : ‖∑ j, A i j*x j‖ ≤ ∑ j, √‖A i j‖*(√‖A i j‖*‖x j‖) := (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => by
      rw [norm_mul,← mul_assoc,Real.mul_self_sqrt (norm_nonneg _)]))
    refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_)
    simp only [mul_pow,Real.sq_sqrt (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (r i) (Finset.sum_nonneg fun j _ => by positivity)
  calc _ = ∑ i, ‖∑ j, A i j*x j‖^2 := rfl
    _ ≤ ∑ i, M*∑ j, ‖A i j‖*‖x j‖^2 := Finset.sum_le_sum fun i _ => e i
    _ = M*∑ j, (∑ i, ‖A i j‖)*‖x j‖^2 := by rw [← Finset.mul_sum,Finset.sum_comm]; simp only [Finset.sum_mul]
    _ ≤ M*∑ j, M*‖x j‖^2 := by gcongr with j; exact c j
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The derivative of the determinant at the identity. -/
lemma det_deriv (M : Matrix n n ℂ) : HasDerivAt (fun s : ℂ => det (1+s • M)) (trace M) 0 := by
  have e : (fun s : ℂ => det (1+s • M))=fun s => (det (1+(Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)).eval s := by
    funext s
    rw [← Polynomial.coe_evalRingHom,RingHom.map_det]
    congr 1; ext i j; by_cases h : i=j <;> simp [h,Matrix.one_apply,mul_comm (M _ _)]
  rw [e]
  have := (det (1+(Polynomial.X : Polynomial ℂ) • M.map Polynomial.C)).hasDerivAt 0
  rwa [derivative_det_one_add_X_smul] at this
lemma trace_bound (A : Matrix n n ℂ) : ‖trace A‖ ≤ Fintype.card n*‖A‖ := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => entry_le A i i).trans ?_)
  simp [nsmul_eq_mul]
/-- `det (1-B) = exp (-∑ tr Bⁿ/n)`. -/
theorem det_log (B : Matrix n n ℂ) (h : ‖B‖<1) :
    det (1-B)=Complex.exp (-∑' k : ℕ, trace (B^(k+1))/(k+1)) := by
  obtain ⟨R,hR,hB⟩ : ∃ R : ℝ, 1<R ∧ R*‖B‖<1 := by
    rcases eq_or_lt_of_le (norm_nonneg B) with z | z
    · exact ⟨2,by norm_num,by rw [← z]; norm_num⟩
    · obtain ⟨R,a,b⟩ := exists_between ((one_lt_div z).mpr h)
      exact ⟨R,a,(lt_div_iff₀ z).mp b⟩
  set θ := R*‖B‖
  have R0 : 0<R := by linarith
  have θ0 : 0 ≤ θ := by positivity
  set g : ℕ → ℂ → ℂ := fun k s => s^(k+1)*(trace (B^(k+1))/(k+1))
  set g' : ℕ → ℂ → ℂ := fun k s => s^k*trace (B^(k+1))
  have dg : ∀ k s, HasDerivAt (g k) (g' k s) s := fun k s => by
    have := (hasDerivAt_pow (k+1) s).mul_const (trace (B^(k+1))/(k+1))
    refine this.congr_deriv ?_
    simp only [g',Nat.add_sub_cancel]; push_cast
    have : (k:ℂ)+1 ≠ 0 := Nat.cast_add_one_ne_zero k
    field_simp
  have bd : ∀ k s, s ∈ Metric.ball (0:ℂ) R → ‖g' k s‖ ≤ (Fintype.card n*‖B‖)*θ^k := fun k s hs => by
    have hs : ‖s‖ ≤ R := by simpa using (Metric.mem_ball.mp hs).le
    have p : ‖B^(k+1)‖ ≤ ‖B‖^(k+1) := norm_pow_le' B (Nat.succ_pos k)
    calc ‖g' k s‖ = ‖s‖^k*‖trace (B^(k+1))‖ := by simp [g']
      _ ≤ R^k*(Fintype.card n*‖B‖^(k+1)) := by gcongr; exact (trace_bound _).trans (by gcongr)
      _ = _ := by rw [mul_pow]; ring
  have su : Summable fun k => (Fintype.card n*‖B‖)*θ^k := (summable_geometric_of_lt_one θ0 hB).mul_left _
  have z0 : Summable fun k => g k 0 := by simpa [g] using summable_zero
  have D : ∀ s ∈ Metric.ball (0:ℂ) R, HasDerivAt (fun s => ∑' k, g k s) (∑' k, g' k s) s := fun s hs =>
    hasDerivAt_tsum_of_isPreconnected su Metric.isOpen_ball (convex_ball (0:ℂ) R).isPreconnected (fun k s _ => dg k s) bd
      (Metric.mem_ball_self R0) z0 hs
  have U : ∀ s ∈ Metric.ball (0:ℂ) R, ‖s • B‖<1 := fun s hs => by
    have hs : ‖s‖ ≤ R := by simpa using (Metric.mem_ball.mp hs).le
    rw [norm_smul]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs (norm_nonneg B)) hB
  have V : ∀ s ∈ Metric.ball (0:ℂ) R, ∑' k, g' k s=trace (B*∑' k, (s • B)^k) := fun s hs => by
    have hs := (summable_geometric_of_norm_lt_one (U s hs))
    have := ((hs.hasSum.mul_left B).map (traceAddMonoidHom n ℂ) (by exact (continuous_id.matrix_trace : Continuous fun A : Matrix n n ℂ => trace A)))
    refine Eq.trans (tsum_congr fun k => ?_) this.tsum_eq
    simp [g',smul_pow,pow_succ']
  have F : ∀ s ∈ Metric.ball (0:ℂ) R, HasDerivAt (fun s => det (1-s • B)) (-(det (1-s • B)*trace (B*∑' k, (s • B)^k))) s := fun s hs => by
    have i := mul_neg_geom_series (s • B) (U s hs)
    have j := geom_series_mul_neg (s • B) (U s hs)
    set G := ∑' k, (s • B)^k
    have e : (fun u : ℂ => det (1-u • B))=fun u => det (1-s • B)*det (1+(u-s) • (-(G*B))) := by
      funext u; rw [← det_mul]; congr 1
      rw [mul_add,mul_one,smul_neg,mul_neg,mul_smul_comm,← mul_assoc,i,one_mul,sub_smul]; abel
    rw [e]
    have a := det_deriv (-(G*B))
    have b : HasDerivAt (fun u : ℂ => u-s) 1 s := (hasDerivAt_id s).sub_const s
    have a' : HasDerivAt (fun u : ℂ => det (1+u • (-(G*B)))) (trace (-(G*B))) (s-s) := by rw [sub_self]; exact a
    have := (HasDerivAt.comp (h:=fun u : ℂ => u-s) s a' b).const_mul (det (1-s • B))
    refine this.congr_deriv ?_
    rw [trace_neg,trace_mul_comm]; ring
  have K : ∀ s ∈ Metric.ball (0:ℂ) R, HasDerivAt (fun s => det (1-s • B)*Complex.exp (∑' k, g k s)) 0 s := fun s hs => by
    have := (F s hs).mul (D s hs).cexp
    refine this.congr_deriv ?_
    rw [V s hs]; ring
  have c := (convex_ball (0:ℂ) R).is_const_of_fderivWithin_eq_zero (f:=fun s => det (1-s • B)*Complex.exp (∑' k, g k s)) (𝕜:=ℂ)
    (fun s hs => (K s hs).differentiableAt.differentiableWithinAt) (fun s hs => by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hs]
      ext; simp [(K s hs).hasFDerivAt.fderiv]) (x:=1) (y:=0) (by simpa using hR) (Metric.mem_ball_self R0)
  simp only [one_smul,zero_smul,sub_zero,det_one,one_mul,g,one_pow] at c
  have z : ∑' k : ℕ, (0:ℂ)^(k+1)*(trace (B^(k+1))/(k+1))=0 := by simp
  rw [z,Complex.exp_zero] at c
  rw [Complex.exp_neg]; exact eq_inv_of_mul_eq_one_left c
end
section
variable {n : Type*} [Fintype n] [DecidableEq n] {d : n → n → ℕ} {t : ℝ}
/-- Row sums with the weight `t ^ d p q`. -/
def RowBound (d : n → n → ℕ) (t M : ℝ) (A : Matrix n n ℂ) : Prop := ∀ p, ∑ q, ‖A p q‖*t^d p q ≤ M
lemma RowBound.mul (tr : ∀ p q r, d p r ≤ d p q+d q r) (ht : 1 ≤ t) {A B : Matrix n n ℂ} {M K : ℝ} (hK : 0 ≤ K)
    (hA : RowBound d t M A) (hB : RowBound d t K B) : RowBound d t (M*K) (A*B) := fun p => by
  calc _ ≤ ∑ r, ∑ q, (‖A p q‖*t^d p q)*(‖B q r‖*t^d q r) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [Matrix.mul_apply]
        refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun q _ => ?_
        rw [norm_mul]
        calc _ ≤ ‖A p q‖*‖B q r‖*t^(d p q+d q r) := by gcongr; exact tr p q r
          _ = _ := by rw [pow_add]; ring
    _ = ∑ q, (‖A p q‖*t^d p q)*∑ r, ‖B q r‖*t^d q r := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ q, (‖A p q‖*t^d p q)*K := by gcongr with q; exact hB q
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hA p) hK
lemma RowBound.pow (z : ∀ p, d p p=0) (tr : ∀ p q r, d p r ≤ d p q+d q r) (ht : 1 ≤ t) {A : Matrix n n ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hA : RowBound d t M A) : ∀ k : ℕ, RowBound d t (M^k) (A^k)
  | 0 => fun p => by
    rw [Finset.sum_eq_single p]
    · simp [z]
    · intro q _ h; simp [Matrix.one_apply_ne' h]
    · simp
  | k+1 => by rw [pow_succ,pow_succ]; exact (hA.pow z tr ht hM k).mul tr ht hM hA
lemma RowBound.entry (ht : 1 ≤ t) {A : Matrix n n ℂ} {M : ℝ} (h : RowBound d t M A) (p q : n) : ‖A p q‖ ≤ M*(t⁻¹)^d p q := by
  have t0 : 0<t := by linarith
  have := (Finset.single_le_sum (f:=fun q => ‖A p q‖*t^d p q) (fun q _ => by positivity) (Finset.mem_univ q)).trans (h p)
  rwa [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
/-- Two matrices with a small difference near `p₀` have powers with a small difference there. -/
lemma power_difference (z : ∀ p, d p p=0) (tr : ∀ p q r, d p r ≤ d p q+d q r) (ht : 1 ≤ t) {A B : Matrix n n ℂ} {M D : ℝ} (hM : 1 ≤ M) (hD : 0 ≤ D)
    (hA : RowBound d t M A) (hB : RowBound d t M B) (p₀ : n) (hd : ∀ p, ∑ q, ‖A p q-B p q‖ ≤ D*t^d p₀ p) :
    ∀ k : ℕ, ∑ q, ‖(A^k) p₀ q-(B^k) p₀ q‖ ≤ k*D*M^k
  | 0 => by simp
  | k+1 => by
    have M0 : 0 ≤ M := by linarith
    have ih := power_difference z tr ht hM hD hA hB p₀ hd k
    have e : ∀ q, (A^(k+1)) p₀ q-(B^(k+1)) p₀ q=(∑ r, (A^k) p₀ r*(A r q-B r q))+∑ r, ((A^k) p₀ r-(B^k) p₀ r)*B r q := fun q => by
      rw [pow_succ,pow_succ,Matrix.mul_apply,Matrix.mul_apply,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    have f : ∑ q, ‖∑ r, (A^k) p₀ r*(A r q-B r q)‖ ≤ M^k*D := by
      calc _ ≤ ∑ q, ∑ r, ‖(A^k) p₀ r‖*‖A r q-B r q‖ := Finset.sum_le_sum fun q _ => (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
        _ = ∑ r, ‖(A^k) p₀ r‖*∑ q, ‖A r q-B r q‖ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
        _ ≤ ∑ r, ‖(A^k) p₀ r‖*(D*t^d p₀ r) := by gcongr with r; exact hd r
        _ = (∑ r, ‖(A^k) p₀ r‖*t^d p₀ r)*D := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hA.pow z tr ht M0 k p₀) hD
    have b : ∀ r, ∑ q, ‖B r q‖ ≤ M := fun r => (Finset.sum_le_sum fun q _ => le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ ht)).trans (hB r)
    have g : ∑ q, ‖∑ r, ((A^k) p₀ r-(B^k) p₀ r)*B r q‖ ≤ (k*D*M^k)*M := by
      calc _ ≤ ∑ q, ∑ r, ‖(A^k) p₀ r-(B^k) p₀ r‖*‖B r q‖ := Finset.sum_le_sum fun q _ => (norm_sum_le _ _).trans (le_of_eq (by simp only [norm_mul]))
        _ = ∑ r, ‖(A^k) p₀ r-(B^k) p₀ r‖*∑ q, ‖B r q‖ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
        _ ≤ ∑ r, ‖(A^k) p₀ r-(B^k) p₀ r‖*M := by gcongr with r; exact b r
        _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right ih M0
    calc _ ≤ ∑ q, (‖∑ r, (A^k) p₀ r*(A r q-B r q)‖+‖∑ r, ((A^k) p₀ r-(B^k) p₀ r)*B r q‖) := Finset.sum_le_sum fun q _ => by rw [e]; exact norm_add_le _ _
      _ ≤ M^k*D+(k*D*M^k)*M := by rw [Finset.sum_add_distrib]; exact add_le_add f g
      _ ≤ M^(k+1)*D+(k*D*M^k)*M := by gcongr <;> omega
      _ = _ := by push_cast; ring

/-- Two bounds for one sequence give decay in both variables. -/
lemma interpolate {θ M s : ℝ} (h0 : 0<θ) (h1 : θ<1) (hM : 1 ≤ M) (s0 : 0<s) (s1 : s<1) :
    ∃ σ r : ℝ, 0<σ ∧ σ<1 ∧ 0<r ∧ r<1 ∧ ∀ (x : ℝ) (k l : ℕ), 0 ≤ x → x ≤ θ^k → x ≤ M^k*s^l → x ≤ σ^k*r^l := by
  have M0 : 0<M := by linarith
  have c : Filter.Tendsto (fun a : ℝ => θ^(1-a)*M^a) (nhdsWithin 0 (Set.Ioi 0)) (nhds (θ^(1-0:ℝ)*M^(0:ℝ))) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine Continuous.tendsto (f:=fun a : ℝ => θ^(1-a)*M^a) ?_ 0
    exact (Continuous.rpow continuous_const (by fun_prop) fun _ => Or.inl h0.ne').mul (Continuous.rpow continuous_const continuous_id fun _ => Or.inl M0.ne')
  rw [sub_zero,Real.rpow_one,Real.rpow_zero,mul_one] at c
  obtain ⟨a,ha,a0,a1⟩ := ((c.eventually (gt_mem_nhds h1)).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨θ^(1-a)*M^a,s^a,by positivity,ha,by positivity,Real.rpow_lt_one s0.le s1 a0,fun x k l hx u v => ?_⟩
  rcases hx.eq_or_lt with e | x0
  · rw [← e]; positivity
  calc x = x^(1-a)*x^a := by rw [← Real.rpow_add x0]; simp
    _ ≤ (θ^k)^(1-a)*(M^k*s^l)^a := by gcongr
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (by positivity),mul_pow,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_natCast,
        ← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul h0.le,← Real.rpow_mul h0.le,← Real.rpow_mul M0.le,← Real.rpow_mul M0.le,← Real.rpow_mul s0.le,← Real.rpow_mul s0.le,
        mul_comm (k:ℝ),mul_comm (k:ℝ),mul_comm (l:ℝ)]; ring
end

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real part of the quadratic form of `K` is at least `c` times the square of the norm. -/
def HasGap (c : ℝ) (K : Matrix n n ℂ) : Prop := ∀ x : n → ℂ, c*∑ p, ‖x p‖^2 ≤ (star x ⬝ᵥ K *ᵥ x).re

lemma one_sub_gap {K : Matrix n n ℂ} {c M : ℝ} (hc : 0<c) (hM : c<M) (g : HasGap c K) (b : ‖K‖ ≤ M) : ‖1-(c/M^2:ℝ) • K‖ ≤ √(1-c^2/M^2) := by
  have M0 : 0<M := hc.trans hM
  have q : c^2/M^2 ≤ 1 := by rw [div_le_one (by positivity)]; gcongr
  set κ := c/M^2 with hκ
  have κ0 : 0<κ := by positivity
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by linarith),EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  have k : ∑ p, ‖(K *ᵥ x.ofLp) p‖^2 ≤ M^2*∑ p, ‖x p‖^2 := by
    have := l2_opNorm_mulVec K x
    have := pow_le_pow_left₀ (norm_nonneg _) (this.trans (mul_le_mul_of_nonneg_right b (norm_nonneg _))) 2
    rwa [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at this
  have g := g x.ofLp
  have e : (star x.ofLp ⬝ᵥ K *ᵥ x.ofLp).re=∑ p, (star (x p)*(K *ᵥ x.ofLp) p).re := by simp [dotProduct]
  have f : ∀ p, ‖((1-κ • K) *ᵥ x.ofLp) p‖^2=‖x p‖^2-2*κ*(star (x p)*(K *ᵥ x.ofLp) p).re+κ^2*‖(K *ᵥ x.ofLp) p‖^2 := fun p => by
    rw [sub_mulVec,one_mulVec,smul_mulVec]
    simp only [Pi.sub_apply,Pi.smul_apply,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.star_def,
      Complex.conj_re,Complex.conj_im,Complex.real_smul,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im]
    ring
  calc _ = ∑ p, ‖((1-κ • K) *ᵥ x.ofLp) p‖^2 := rfl
    _ = ∑ p, ‖x p‖^2-2*κ*(star x.ofLp ⬝ᵥ K *ᵥ x.ofLp).re+κ^2*∑ p, ‖(K *ᵥ x.ofLp) p‖^2 := by
      rw [e]; simp only [f,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
    _ ≤ ∑ p, ‖x p‖^2-2*κ*(c*∑ p, ‖x p‖^2)+κ^2*(M^2*∑ p, ‖x p‖^2) := by gcongr
    _ = _ := by rw [hκ]; field_simp; ring

/-- The local terms of the logarithm of the determinant. -/
def logTerm (κ : ℝ) (K : Matrix n n ℂ) (p : n) : ℂ := -∑' k : ℕ, ((1-κ • K)^(k+1)) p p/(k+1)

/-- **Decay of the inverse and local form of the determinant.** The constants depend only on the gap `c`, the bound `C`, the rate `q`
and the sum `S`. -/
theorem gap_decay (c C q S : ℝ) (hc : 0<c) (hC : 0<C) (q0 : 0<q) (q1 : q<1) (hS : 0<S) :
    ∃ κ C' r : ℝ, 0<κ ∧ 0<C' ∧ 0<r ∧ r<1 ∧ ∀ {n : Type} [Fintype n] [DecidableEq n] (d : n → n → ℕ),
      (∀ p, d p p=0) → (∀ p q r, d p r ≤ d p q+d q r) → (∀ p q, d p q=d q p) → (∀ p, ∑ q', q^d p q' ≤ S) →
      (∀ K : Matrix n n ℂ, HasGap c K → (∀ p q', ‖K p q'‖ ≤ C*(q^2)^d p q') →
        IsUnit K ∧ (∀ p q', ‖K⁻¹ p q'‖ ≤ C'*r^d p q') ∧ (∀ p, ‖logTerm κ K p‖ ≤ C') ∧
        det K=(κ:ℂ)⁻¹^Fintype.card n*Complex.exp (∑ p, logTerm κ K p)) ∧
      (∀ K L : Matrix n n ℂ, HasGap c K → HasGap c L → (∀ p q', ‖K p q'‖ ≤ C*(q^2)^d p q') → (∀ p q', ‖L p q'‖ ≤ C*(q^2)^d p q') →
        ∀ p₀ R, (∀ p q', d p₀ p ≤ R → ‖K p q'-L p q'‖ ≤ C*(q^2)^(R-d p₀ p)) → ‖logTerm κ K p₀-logTerm κ L p₀‖ ≤ C'*r^R) := by
  set M := C*S+c with hM
  have cM : c<M := by rw [hM]; have := mul_pos hC hS; linarith
  have M0 : 0<M := hc.trans cM
  set κ := c/M^2 with hκ
  have κ0 : 0<κ := by positivity
  set θ := √(1-c^2/M^2) with hθ
  have a1 : c^2/M^2<1 := by rw [div_lt_one (by positivity)]; gcongr
  have a0 : 0<c^2/M^2 := by positivity
  have θ0 : 0<θ := Real.sqrt_pos.mpr (by linarith)
  have θ1 : θ<1 := by rw [hθ,Real.sqrt_lt' one_pos]; linarith
  set Λ := 1+κ*(C*S) with hΛ
  have CS : 0<C*S := mul_pos hC hS
  have Λ1 : 1 ≤ Λ := by rw [hΛ]; have := mul_pos κ0 CS; linarith
  obtain ⟨σ,r,σ0,σ1,r0,r1,I⟩ := interpolate θ0 θ1 (show 1 ≤ 2*Λ by linarith) q0 q1
  set D := κ*(2*C*S) with hD
  have D0 : 0<D := by positivity
  have s1 : 0<1-σ := by linarith
  refine ⟨κ,(κ+D+2)*(1-σ)⁻¹,r,κ0,by positivity,r0,r1,fun {n} _ _ d z tr sy hs => ?_⟩
  have t1 : 1 ≤ q⁻¹ := (one_le_inv₀ q0).mpr q1.le
  have qq : ∀ k : ℕ, (q^2)^k ≤ q^k := fun k => by rw [← pow_mul]; exact pow_le_pow_of_le_one q0.le q1.le (by omega)
  have q2 : q^2 ≤ q := by nlinarith
  -- the bounds for `1-κK`
  have O : ∀ K : Matrix n n ℂ, HasGap c K → (∀ p q', ‖K p q'‖ ≤ C*(q^2)^d p q') → ‖1-κ • K‖ ≤ θ := fun K g b => by
    refine one_sub_gap hc cM g ((schur_test K CS.le (fun i => ?_) (fun j => ?_)).trans (by linarith))
    · calc _ ≤ ∑ j, C*q^d i j := Finset.sum_le_sum fun j _ => (b i j).trans (by gcongr)
        _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact hs i
    · calc _ ≤ ∑ i, C*q^d j i := Finset.sum_le_sum fun i _ => (b i j).trans (by rw [sy j i]; gcongr)
        _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact hs j
  have B : ∀ K : Matrix n n ℂ, (∀ p q', ‖K p q'‖ ≤ C*(q^2)^d p q') → RowBound d q⁻¹ Λ (1-κ • K) := fun K b p => by
    calc _ ≤ ∑ j, (‖(1:Matrix n n ℂ) p j‖*q⁻¹^d p j+κ*(C*q^d p j)) := Finset.sum_le_sum fun j _ => by
          have h : ‖(1-κ • K) p j‖ ≤ ‖(1:Matrix n n ℂ) p j‖+κ*(C*(q^2)^d p j) := by
            rw [Matrix.sub_apply,Matrix.smul_apply]
            refine (norm_sub_le _ _).trans ?_
            rw [norm_smul,Real.norm_eq_abs,abs_of_pos κ0]; gcongr; exact b p j
          refine (mul_le_mul_of_nonneg_right h (by positivity)).trans (le_of_eq ?_)
          have : (q^2)^d p j*q⁻¹^d p j=q^d p j := by rw [← mul_pow]; congr 1; field_simp
          rw [add_mul,← this]; ring
      _ ≤ _ := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_eq_single p]
        · rw [z,hΛ]; simp only [Matrix.one_apply_eq,norm_one,pow_zero,mul_one]; gcongr; exact hs p
        · intro j _ h; simp [Matrix.one_apply_ne' h]
        · simp
  have E : ∀ K : Matrix n n ℂ, HasGap c K → (∀ p q', ‖K p q'‖ ≤ C*(q^2)^d p q') → ∀ (k : ℕ) p q', ‖((1-κ • K)^k) p q'‖ ≤ σ^k*r^d p q' := fun K g b k p q' => by
    refine I _ _ _ (norm_nonneg _) ?_ ?_
    · rcases k with _ | k
      · rw [pow_zero,pow_zero]; rw [Matrix.one_apply]; split_ifs <;> norm_num
      · exact (entry_le _ _ _).trans ((norm_pow_le' _ k.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) (O K g b) _))
    · refine (((B K b).pow z tr t1 (by linarith) k).entry t1 p q').trans ?_
      rw [inv_inv]; gcongr; linarith
  have G : HasSum (fun k : ℕ => σ^k) (1-σ)⁻¹ := hasSum_geometric_of_lt_one σ0.le σ1
  have V : 0<(1-σ)⁻¹ := inv_pos.mpr s1
  have Ss : ∀ K : Matrix n n ℂ, HasGap c K → (∀ p q', ‖K p q'‖ ≤ C*(q^2)^d p q') → ∀ p, Summable fun k : ℕ => ((1-κ • K)^(k+1)) p p/(k+1) := fun K g b p => by
    refine Summable.of_norm_bounded G.summable fun k => ?_
    rw [norm_div]
    have h := E K g b (k+1) p p
    rw [z,pow_zero,mul_one] at h
    have : (1:ℝ) ≤ ‖(k:ℂ)+1‖ := by rw [show (k:ℂ)+1=((k+1:ℕ):ℂ) by push_cast; rfl,Complex.norm_natCast]; exact_mod_cast Nat.le_add_left 1 k
    refine (div_le_self (norm_nonneg _) this).trans (h.trans ?_)
    exact pow_le_pow_of_le_one σ0.le σ1.le (Nat.le_succ k)
  constructor
  · intro K g b
    have o := lt_of_le_of_lt (O K g b) θ1
    have i := mul_neg_geom_series (1-κ • K) o
    have i' : K*(κ • ∑' k : ℕ, (1-κ • K)^k)=1 := by rw [mul_smul_comm,← smul_mul_assoc]; rwa [sub_sub_cancel] at i
    have inv : K⁻¹=κ • ∑' k : ℕ, (1-κ • K)^k := Matrix.inv_eq_right_inv i'
    have u : IsUnit K := (Matrix.isUnit_iff_isUnit_det K).mpr (Matrix.isUnit_det_of_right_inverse i')
    refine ⟨u,fun p q' => ?_,fun p => ?_,?_⟩
    · rw [inv,Matrix.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos κ0]
      have h := (summable_geometric_of_norm_lt_one o).hasSum
      have h := (Pi.hasSum.mp (Pi.hasSum.mp h p) q')
      have k := h.tsum_eq ▸ tsum_of_norm_bounded (G.mul_right (r^d p q')) fun k => E K g b k p q'
      calc _ ≤ κ*((1-σ)⁻¹*r^d p q') := by gcongr
        _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith
    · unfold logTerm; rw [norm_neg]
      refine (tsum_of_norm_bounded G fun k => ?_).trans (le_mul_of_one_le_left V.le (by linarith))
      rw [norm_div]
      have h := E K g b (k+1) p p
      rw [z,pow_zero,mul_one] at h
      have : (1:ℝ) ≤ ‖(k:ℂ)+1‖ := by rw [show (k:ℂ)+1=((k+1:ℕ):ℂ) by push_cast; rfl,Complex.norm_natCast]; exact_mod_cast Nat.le_add_left 1 k
      exact (div_le_self (norm_nonneg _) this).trans (h.trans (pow_le_pow_of_le_one σ0.le σ1.le (Nat.le_succ k)))
    · have h := det_log (1-κ • K) o
      rw [sub_sub_cancel] at h
      have e : κ • K=(κ:ℂ) • K := by ext p q'; simp
      have l : ∑ p, logTerm κ K p=-∑' k : ℕ, trace ((1-κ • K : Matrix n n ℂ)^(k+1))/(k+1) := by
        unfold logTerm; rw [Finset.sum_neg_distrib,← Summable.tsum_finsetSum fun p _ => Ss K g b p]
        congr 1; refine tsum_congr fun k => ?_
        rw [← Finset.sum_div]; rfl
      rw [l,← h,e,det_smul,← mul_assoc,← mul_pow,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr κ0.ne'),one_pow,one_mul]
  · intro K L gK gL bK bL p₀ R hd
    have hd' : ∀ p, ∑ q', ‖(1-κ • K) p q'-(1-κ • L) p q'‖ ≤ D*q^R*q⁻¹^d p₀ p := fun p => by
      have e : ∀ q', ‖(1-κ • K) p q'-(1-κ • L) p q'‖=κ*‖K p q'-L p q'‖ := fun q' => by
        have : (1-κ • K) p q'-(1-κ • L) p q'=-(κ • (K p q'-L p q')) := by simp only [Matrix.sub_apply,Matrix.smul_apply,smul_sub]; ring
        rw [this,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos κ0]
      have f : ‖(0:ℝ)‖=0 := norm_zero
      have h2 : ∀ q', ‖K p q'-L p q'‖ ≤ 2*C*(q^2)^d p q' := fun q' => (norm_sub_le _ _).trans (by linarith [bK p q',bL p q'])
      have w : ∀ q', ‖K p q'-L p q'‖ ≤ 2*C*(q^R*q⁻¹^d p₀ p)*q^d p q' := fun q' => by
        by_cases k : d p₀ p ≤ R
        · have h1 := hd p q' k
          have x : q^R*q⁻¹^d p₀ p=q^(R-d p₀ p) := by
            rw [inv_pow,← div_eq_mul_inv,div_eq_iff (by positivity),← pow_add]; congr 1; omega
          rw [x]
          refine le_of_sq_le_sq ?_ (by positivity)
          calc ‖K p q'-L p q'‖^2=‖K p q'-L p q'‖*‖K p q'-L p q'‖ := sq _
            _ ≤ (C*(q^2)^(R-d p₀ p))*(2*C*(q^2)^d p q') := by gcongr; exact h2 q'
            _ ≤ 2*((C*(q^2)^(R-d p₀ p))*(2*C*(q^2)^d p q')) := le_mul_of_one_le_left (by positivity) (by norm_num)
            _ = _ := by rw [← pow_mul,← pow_mul]; ring
        · have x : 1 ≤ q^R*q⁻¹^d p₀ p := by
            rw [inv_pow,← div_eq_mul_inv,one_le_div (by positivity)]; exact pow_le_pow_of_le_one q0.le q1.le (by omega)
          calc _ ≤ 2*C*1*q^d p q' := by rw [mul_one]; exact (h2 q').trans (by gcongr)
            _ ≤ _ := by gcongr
      simp only [e]
      calc _ ≤ ∑ q', κ*(2*C*(q^R*q⁻¹^d p₀ p)*q^d p q') := by gcongr with q'; exact w q'
        _ = κ*(2*C*(q^R*q⁻¹^d p₀ p))*∑ q', q^d p q' := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ κ*(2*C*(q^R*q⁻¹^d p₀ p))*S := by gcongr; exact hs p
        _ = _ := by rw [hD]; ring
    have P : ∀ k : ℕ, ‖((1-κ • K)^(k+1)) p₀ p₀-((1-κ • L)^(k+1)) p₀ p₀‖ ≤ (D+2)*(σ^(k+1)*r^R) := fun k => by
      have D2 : 0<D+2 := by linarith
      rw [← div_le_iff₀' D2]
      refine I _ _ _ (by positivity) ?_ ?_
      · rw [div_le_iff₀' D2]
        have h : ∀ K : Matrix n n ℂ, HasGap c K → (∀ p q', ‖K p q'‖ ≤ C*(q^2)^d p q') → ‖((1-κ • K)^(k+1)) p₀ p₀‖ ≤ θ^(k+1) := fun K g b =>
          (entry_le _ _ _).trans ((norm_pow_le' _ k.succ_pos).trans (pow_le_pow_left₀ (norm_nonneg _) (O K g b) _))
        have := pow_pos θ0 (k+1)
        refine (norm_sub_le _ _).trans ((add_le_add (h K gK bK) (h L gL bL)).trans ?_)
        nlinarith
      · rw [div_le_iff₀' D2]
        have h := power_difference z tr t1 Λ1 (by positivity) (B K bK) (B L bL) p₀ hd' (k+1)
        have h := (Finset.single_le_sum (f:=fun q' => ‖((1-κ • K)^(k+1)) p₀ q'-((1-κ • L)^(k+1)) p₀ q'‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ p₀)).trans h
        refine h.trans ?_
        have l : ((k+1:ℕ):ℝ) ≤ 2^(k+1) := by exact_mod_cast (Nat.lt_two_pow_self (n:=k+1)).le
        calc _ ≤ 2^(k+1)*(D*q^R)*Λ^(k+1) := by gcongr
          _ = D*((2*Λ)^(k+1)*q^R) := by rw [mul_pow]; ring
          _ ≤ _ := by gcongr; linarith
    unfold logTerm
    rw [neg_sub_neg,← (Ss L gL bL p₀).tsum_sub (Ss K gK bK p₀)]
    refine (tsum_of_norm_bounded ((G.mul_left (D+2)).mul_right (r^R)) fun k => ?_).trans ?_
    · rw [← sub_div,norm_div,norm_sub_rev]
      have : (1:ℝ) ≤ ‖(k:ℂ)+1‖ := by rw [show (k:ℂ)+1=((k+1:ℕ):ℂ) by push_cast; rfl,Complex.norm_natCast]; exact_mod_cast Nat.le_add_left 1 k
      refine (div_le_self (norm_nonneg _) this).trans ((P k).trans ?_)
      rw [← mul_assoc]; gcongr ?_*?_*?_; exact pow_le_pow_of_le_one σ0.le σ1.le (Nat.le_succ k)
    · gcongr; linarith
end
end Paper
