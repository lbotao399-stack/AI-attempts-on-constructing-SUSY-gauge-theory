import Recon.Proof.FlowDeriv

/-! # Operators that follow a matrix: products of `R` and `B` on the frame -/

noncomputable section

open scoped InnerProductSpace Topology
open Filter Complex Matrix GoT LatticeDag LatticeDag.FieldNodes

namespace Recon.Rank

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The derivative of the representation on the frame. It is linear in `X` and vanishes at `1`. -/
def lam (p : Fin 4 → H) (X : M2) : H := (X 1 0 - X 0 1) • p 1 + (X 0 0 - X 1 1) • p 2 + (X 0 1 + X 1 0) • p 3

theorem lam_add (p : Fin 4 → H) (X Y : M2) : lam p (X + Y) = lam p X + lam p Y := by
  simp only [lam, Matrix.add_apply]; module

theorem lam_zero (p : Fin 4 → H) : lam p 0 = 0 := by simp [lam]

/-- The operators `U` move the frame as the matrices `M` say, and the derivative of `U` at `x` is that of `M`. -/
structure Track (S : Submodule ℂ (Fin 4 → H)) (U : ℝ → H ≃ₗᵢ[ℂ] H) (M : ℝ → SL2) (x : ℝ) : Prop where
  cont : ∀ v, ContinuousAt (fun t => U t v) x
  move : ∀ p ∈ S, ∃ p' ∈ S, p' 0 = U x (p 0) ∧ ∀ X : M2, lam p' ((M x).1 * X * ((M x)⁻¹).1) = U x (lam p X)
  der : ∃ D : M2, (∀ i j, HasDerivAt (fun t => (M t).1 i j) (((M x).1 * D) i j) x) ∧ ∀ p ∈ S, HasDerivAt (fun t => U t (p 0)) (U x (lam p D)) x

theorem inv_mul_val (A : SL2) : (A⁻¹).1 * A.1 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; rfl

theorem mul_inv_val (A : SL2) : A.1 * (A⁻¹).1 = 1 := by rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel]; rfl

theorem Track.mul {S : Submodule ℂ (Fin 4 → H)} {U V : ℝ → H ≃ₗᵢ[ℂ] H} {M N : ℝ → SL2} {x : ℝ} (hU : Track S U M x) (hV : Track S V N x) :
    Track S (fun t => (V t).trans (U t)) (fun t => M t * N t) x where
  cont v := FD.tends (U := U) (V := U x) (w := fun t => V t v) (hU.cont (V x v)) (hV.cont v)
  move p hp := by
    obtain ⟨p', hp', e, h⟩ := hV.move p hp
    obtain ⟨p'', hp'', e', h'⟩ := hU.move p' hp'
    refine ⟨p'', hp'', by rw [e', e]; rfl, fun X => ?_⟩
    rw [LinearIsometryEquiv.trans_apply, ← h, ← h', _root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp only [Matrix.mul_assoc]
  der := by
    obtain ⟨D, d, h⟩ := hU.der
    obtain ⟨E, e, k⟩ := hV.der
    refine ⟨((N x)⁻¹).1 * D * (N x).1 + E, fun i j => ?_, fun p hp => ?_⟩
    · have a : (M x * N x).1 * (((N x)⁻¹).1 * D * (N x).1 + E) = (M x).1 * D * (N x).1 + (M x).1 * ((N x).1 * E) := by
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_add]
        congr 1
        · calc _ = (M x).1 * ((N x).1 * ((N x)⁻¹).1) * D * (N x).1 := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [mul_inv_val, Matrix.mul_one]
        · rw [Matrix.mul_assoc]
      rw [a, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
      simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply (M := (M _).1) (N := (N _).1)]
      exact HasDerivAt.sum fun l _ => (d i l).mul (e l j)
    · obtain ⟨p', hp', q, m⟩ := hV.move p hp
      have a := FD.prod hU.cont (k p hp) (by rw [← q]; exact h p' hp')
      have b := m (((N x)⁻¹).1 * D * (N x).1)
      have c : (N x).1 * (((N x)⁻¹).1 * D * (N x).1) * ((N x)⁻¹).1 = D := by
        calc _ = (N x).1 * ((N x)⁻¹).1 * D * ((N x).1 * ((N x)⁻¹).1) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [mul_inv_val, Matrix.one_mul, Matrix.mul_one]
      rw [c] at b
      rw [b, ← map_add, ← map_add, ← lam_add] at a
      exact a

/-- If the matrix stays `1`, then the operator does not change. -/
theorem Track.still {S : Submodule ℂ (Fin 4 → H)} {U : ℝ → H ≃ₗᵢ[ℂ] H} {M : ℝ → SL2} {x : ℝ} (hU : Track S U M x) (h : ∀ᶠ t in 𝓝 x, M t = 1)
    {p : Fin 4 → H} (hp : p ∈ S) : HasDerivAt (fun t => U t (p 0)) 0 x := by
  obtain ⟨D, d, k⟩ := hU.der
  have : D = 0 := by
    have e : (M x).1 * D = 0 := by
      ext i j
      exact (d i j).unique ((hasDerivAt_const x ((1 : SL2).1 i j)).congr_of_eventuallyEq (h.mono fun t ht => by simp only [ht]))
    rw [← Matrix.one_mul D, ← inv_mul_val (M x), Matrix.mul_assoc, e, Matrix.mul_zero]
  simpa only [this, lam_zero, map_zero] using k p hp

/-! ## The two generators -/

theorem rr_zero : rr 0 = 1 := by
  refine Subtype.ext ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [rr]

theorem aa_zero : aa 0 = 1 := by
  refine Subtype.ext ?_
  ext i j; fin_cases i <;> fin_cases j <;> simp [aa]

theorem rr_inv (t : ℝ) : (rr t)⁻¹ = rr (-t) := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  have h : (Real.cos (t / 2) : ℂ) ^ 2 + (Real.sin (t / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (t / 2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rr, Matrix.mul_apply, Fin.sum_univ_two, neg_div, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

theorem aa_inv (t : ℝ) : (aa t)⁻¹ = aa (-t) := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  have h : (Real.exp (t / 2) : ℂ) * (Real.exp (-(t / 2)) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [aa, Matrix.mul_apply, Fin.sum_univ_two, neg_div, -Complex.ofReal_exp]
  · linear_combination h
  · linear_combination h

theorem track_R {R B : Flow H} {S : Submodule ℂ (Fin 4 → H)} (hS : SpinFrame R B S) {a : ℝ → ℝ} {x : ℝ} (ha : DifferentiableAt ℝ a x) :
    Track S (fun t => R.u (a t)) (fun t => rr (a t)) x where
  cont v := (R.cont v).continuousAt.comp ha.continuousAt
  move p hp := by
    refine ⟨_, hS.movR p hp (a x), rfl, fun X => ?_⟩
    generalize a x = θ
    have h : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    have c : Complex.cos θ = (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_cos, ← mul_div_cancel₀ θ (two_ne_zero' ℝ), Real.cos_two_mul', mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]; push_cast; rfl
    have s : Complex.sin θ = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
      rw [← Complex.ofReal_sin, ← mul_div_cancel₀ θ (two_ne_zero' ℝ), Real.sin_two_mul, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]; push_cast; rfl
    rw [rr_inv, c, s]
    clear c s
    simp [lam, rr, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, neg_div, -Complex.ofReal_cos, -Complex.ofReal_sin]
    generalize (Real.cos (θ / 2) : ℂ) = c at *
    generalize (Real.sin (θ / 2) : ℂ) = s at *
    match_scalars
    · linear_combination (X 1 0 - X 0 1) * h
    · linear_combination (X 0 0 - X 1 1) * (c ^ 2 + s ^ 2 + 1) * h
    · linear_combination (X 0 1 + X 1 0) * (c ^ 2 + s ^ 2 + 1) * h
  der := by
    obtain ⟨k, d⟩ : ∃ k, HasDerivAt a k x := ⟨_, ha.hasDerivAt⟩
    have dc : HasDerivAt (fun t => (Real.cos (a t / 2) : ℂ)) _ x := (d.div_const 2).cos.ofReal_comp
    have ds : HasDerivAt (fun t => (Real.sin (a t / 2) : ℂ)) _ x := (d.div_const 2).sin.ofReal_comp
    refine ⟨(k : ℂ) • !![0, -(1 / 2); 1 / 2, 0], fun i j => ?_, fun p hp => ?_⟩
    · fin_cases i <;> fin_cases j
      · refine dc.congr_deriv ?_
        simp [rr, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
        ring
      · refine ds.neg.congr_deriv ?_
        simp [rr, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
        ring
      · refine ds.congr_deriv ?_
        simp [rr, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
        ring
      · refine dc.congr_deriv ?_
        simp [rr, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
        ring
    · refine (FD.chain R d (hS.derR p hp)).congr_deriv (congrArg (R.u (a x)) ?_)
      refine (Complex.coe_smul k (p 1)).symm.trans ?_
      generalize (k : ℂ) = c
      simp [lam]
      module

theorem track_B {R B : Flow H} {S : Submodule ℂ (Fin 4 → H)} (hS : SpinFrame R B S) {a : ℝ → ℝ} {x : ℝ} (ha : DifferentiableAt ℝ a x) :
    Track S (fun t => B.u (a t)) (fun t => aa (a t)) x where
  cont v := (B.cont v).continuousAt.comp ha.continuousAt
  move p hp := by
    refine ⟨_, hS.movB p hp (a x), rfl, fun X => ?_⟩
    generalize a x = θ
    have h : (Real.exp (θ / 2) : ℂ) * (Real.exp (-(θ / 2)) : ℂ) = 1 := by rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
    have e1 : Real.exp θ = Real.exp (θ / 2) ^ 2 := by rw [pow_two, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-θ) = Real.exp (-(θ / 2)) ^ 2 := by rw [pow_two, ← Real.exp_add]; congr 1; ring
    have c : Complex.cosh θ = ((Real.exp (θ / 2) : ℂ) ^ 2 + (Real.exp (-(θ / 2)) : ℂ) ^ 2) / 2 := by
      rw [← Complex.ofReal_cosh, Real.cosh_eq, e1, e2]; simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_ofNat]
    have s : Complex.sinh θ = ((Real.exp (θ / 2) : ℂ) ^ 2 - (Real.exp (-(θ / 2)) : ℂ) ^ 2) / 2 := by
      rw [← Complex.ofReal_sinh, Real.sinh_eq, e1, e2]; simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat]
    rw [aa_inv, c, s]
    clear c s
    simp [lam, aa, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, neg_div, -Complex.ofReal_exp]
    generalize (Real.exp (θ / 2) : ℂ) = e at *
    generalize (Real.exp (-(θ / 2)) : ℂ) = f at *
    match_scalars
    · linear_combination (X 1 0 - X 0 1) * (e * f + 1) * h
    · linear_combination (X 0 1 + X 1 0) * (e * f + 1) * h
    · linear_combination (X 0 0 - X 1 1) * h
  der := by
    obtain ⟨k, d⟩ : ∃ k, HasDerivAt a k x := ⟨_, ha.hasDerivAt⟩
    have dc : HasDerivAt (fun t => (Real.exp (a t / 2) : ℂ)) _ x := (d.div_const 2).exp.ofReal_comp
    have ds : HasDerivAt (fun t => (Real.exp (-(a t / 2)) : ℂ)) _ x := (d.div_const 2).neg.exp.ofReal_comp
    refine ⟨(k : ℂ) • !![1 / 2, 0; 0, -(1 / 2)], fun i j => ?_, fun p hp => ?_⟩
    · fin_cases i <;> fin_cases j
      · refine dc.congr_deriv ?_
        simp [aa, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_exp, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
        ring
      · refine (hasDerivAt_const x (0 : ℂ)).congr_deriv ?_
        simp [aa, Matrix.mul_apply, Fin.sum_univ_two]
      · refine (hasDerivAt_const x (0 : ℂ)).congr_deriv ?_
        simp [aa, Matrix.mul_apply, Fin.sum_univ_two]
      · refine ds.congr_deriv ?_
        simp [aa, Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_exp, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
        ring
    · refine (FD.chain B d (hS.derB p hp)).congr_deriv (congrArg (B.u (a x)) ?_)
      refine (Complex.coe_smul k (p 2)).symm.trans ?_
      generalize (k : ℂ) = c
      simp [lam]
      module

end Recon.Rank
