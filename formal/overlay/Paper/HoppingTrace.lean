import Paper.PairTrace

/-! # A uniform trace deficit from the Wilson hops

The four directions are orthogonal in the spin trace. At matter
period at least three, two successive forward steps never close.
The polar decomposition then bounds the trace of D†D away from
the dimension, independently of the period and the gauge field. -/

namespace Paper.PairFlip
open Matrix YM.CF YM.CF.Lat Paper.LowModes
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Each of the four Wilson increments minus the identity is unitary.
The scalar part is three times the identity. -/
theorem seven [Nonempty n] (W : WilsonFrame n) : ‖W.H0‖ ≤ 7 := by
  have p (i) : star (W.inc i-1)*(W.inc i-1) = 1 := by
    rw [star_sub,star_one,sub_mul,mul_sub,W.self_inc,mul_one,one_mul]
    abel
  have u (i) : ‖W.inc i-1‖ = 1 := CStarRing.norm_of_mem_unitary
    ⟨p i,mul_eq_one_comm.mp (p i)⟩
  have e : W.H0 = (3:ℝ) • (1:Op n) + ∑ i, (W.inc i-1) := by
    rw [WilsonFrame.H0,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin]
    module
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_sum_le _ _)).trans ?_)
  simp only [norm_smul,norm_one,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤3),u,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  norm_num

omit [DecidableEq n] in
theorem nonneg_trace {M : Op n} (p : 0 ≤ M) : 0 ≤ (trace M).re := by
  simpa using (Complex.le_def.mp (Matrix.PosSemidef.trace_nonneg p)).1

omit [DecidableEq n] in
/-- The squared Hilbert-Schmidt norm of the skew part is bounded
by that of the original matrix. -/
theorem skew_trace (A : Op n) :
    (trace (star (A-star A)*(A-star A))).re ≤ 4*(trace (A*star A)).re := by
  have p := nonneg_trace (star_mul_self_nonneg (A+star A))
  simp only [star_add,star_sub,star_star,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,
    Matrix.mul_sub,trace_add,trace_sub,Complex.add_re,Complex.sub_re,trace_mul_comm (star A) A] at p ⊢
  linarith only [p]

/-- Compare the polar factor with its Wilson kernel in squared
Hilbert-Schmidt norm. -/
theorem polar_trace [Nonempty n] (W : WilsonFrame n) (s : Safe W.H) :
    (trace (star (W.H0-star W.H0)*(W.H0-star W.H0))).re ≤
    16*49*((Fintype.card n:ℝ) - (trace (star W.overlap*W.overlap)).re) := by
  let P := polarity W.H * W.H
  let Y := 2*W.overlap-1-1
  have g : P*P = star W.H0*W.H0 := by
    rw [← pow_two,(positive_part s).2,pow_two,W.H_square]
  have h : star P = P := (IsSelfAdjoint.of_nonneg (positive_part s).1).star_eq
  have e : W.H0-star W.H0 = Y*P-star (Y*P) := by
    have t : Y*P = W.H0-P := by unfold Y; rw [sub_mul,one_mul,polar_id W s]
    rw [t,star_sub,h]
    abel
  have l : star W.H0 * W.H0 ≤ (49:ℝ) • (1:Op n) := by
    have b := (CStarAlgebra.norm_le_iff_le_algebraMap _ (by norm_num : (0:ℝ) ≤ 49)
      (star_mul_self_nonneg W.H0)).mp (by
        rw [CStarRing.norm_star_mul_self]
        exact (mul_self_le_mul_self (norm_nonneg _) (seven W)).trans (by norm_num))
    rwa [Algebra.algebraMap_eq_smul_one] at b
  have b := nonneg_trace (star_right_conjugate_nonneg (sub_nonneg.mpr l) Y)
  rw [← g,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul] at b
  have v : (Y*P)*star (Y*P)=Y*(P*P)*star Y := by
    rw [star_mul,h,← Matrix.mul_assoc,Matrix.mul_assoc Y]
  have r : Y*star Y = (4:ℝ) • (1-star W.overlap*W.overlap) := by
    unfold Y
    have z := overlap_real W s
    rw [two_mul,star_sub,star_sub,star_add,star_one]
    simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.one_mul,Matrix.add_mul,
      Matrix.mul_add,← overlap_normal W s]
    linear_combination (norm:=module) (-4:ℝ) • z
  rw [e]
  refine (skew_trace _).trans ?_
  rw [v]
  rw [r,trace_smul,trace_sub,trace_one,Complex.smul_re,smul_eq_mul,Complex.sub_re,
    Complex.natCast_re] at b
  linarith only [b]

/-- Different axes are orthogonal in the trace even when the
covariant translations do not commute. -/
theorem mixed_trace (W : WilsonFrame n) (i j : Fin 4) (ij : i ≠ j) :
    trace (star (W.gamma i * W.diff i) * (W.gamma j * W.diff j)) = 0 := by
  let X := W.gamma i * W.diff i
  let Y := W.gamma j * W.diff j
  have h : Commute (W.gamma i) (star X) := by
    unfold X
    rw [star_mul,W.diff_skew,(W.gammaSA i).star_eq]
    exact (W.spin_diff i i).neg_right.mul_right (Commute.refl _)
  have q : W.gamma i * Y = -(Y * W.gamma i) := by
    unfold Y
    rw [← Matrix.mul_assoc,W.cliff i j ij,neg_mul,Matrix.mul_assoc, (W.spin_diff i j).eq,
      ← Matrix.mul_assoc]
  have z : trace (star X * Y) = -trace (star X * Y) := by
    calc
      _ = trace (W.gamma i * W.gamma i * (star X * Y)) := by rw [W.gammaSq,one_mul]
      _ = _ := by
        rw [Matrix.mul_assoc,trace_mul_comm (W.gamma i),← Matrix.mul_assoc (W.gamma i),h.eq,
          Matrix.mul_assoc (star X),q,Matrix.mul_neg,neg_mul,trace_neg,Matrix.mul_assoc,
          Matrix.mul_assoc,W.gammaSq,mul_one]
  exact (mul_eq_zero.mp (show (2:ℂ)*trace (star X*Y) = 0 by
    rw [two_mul,← eq_neg_iff_add_eq_zero]
    exact z)).resolve_left two_ne_zero

theorem diagonal_trace (W : WilsonFrame n) (i : Fin 4)
    (h : trace (W.T i * W.T i) = 0) :
    trace (star (W.gamma i * W.diff i) * (W.gamma i * W.diff i)) =
      (Fintype.card n : ℂ)/2 := by
  have q : trace (star (W.T i)*star (W.T i)) = 0 := by
    rw [← star_mul,Matrix.star_eq_conjTranspose,trace_conjTranspose,h,star_zero]
  rw [star_mul,(W.gammaSA i).star_eq,Matrix.mul_assoc,
    ← Matrix.mul_assoc (W.gamma i),W.gammaSq,Matrix.one_mul, W.diff_skew,neg_mul]
  simp only [WilsonFrame.diff,Matrix.smul_mul,Matrix.mul_smul,Matrix.sub_mul,Matrix.mul_sub,
    (W.shiftU i).1,(W.shiftU i).2,trace_neg,trace_smul,trace_sub,h,q,trace_one]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- At period at least three the forward two-step walk never returns
to its starting site. Both seam signs and color transport are allowed. -/
theorem no_return {N : ℕ+} (hn : 3 ≤ N.val) (cut : Lattice N) (U : GaugeField N)
    (i : Fin 4) : trace (hopping cut U i * hopping cut U i) = 0 := by
  have z : (1:ZMod N.val)+1 ≠ 0 := by
    have t := ZMod.val_natCast_of_lt (show 2 < N.val from hn)
    intro u
    norm_num [one_add_one_eq_two] at u t
    rw [u,ZMod.val_zero] at t
    contradiction
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine Finset.sum_eq_zero fun q _ => ?_
  by_cases a : p.1+unitStep i=q.1
  · have b : q.1+unitStep i ≠ p.1 := by
      rw [← a,add_assoc]
      intro e
      have v := congrFun (add_left_cancel (e.trans (add_zero _).symm)) i
      exact z (by simpa [unitStep] using v)
    simp [hopping,b]
  simp [hopping,a]

theorem skew_cost (W : WilsonFrame n) (h : ∀ i, trace (W.T i * W.T i) = 0) :
    (trace (star (W.H0-star W.H0)*(W.H0-star W.H0))).re = 8*Fintype.card n := by
  let X := fun i => W.gamma i*W.diff i
  have a : W.H0-star W.H0 = (2:ℝ) • ∑ i, X i := by
    rw [WilsonFrame.H0,star_add,star_neg,star_one,star_sum,add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [W.star_inc,WilsonFrame.inc,two_smul]
    unfold X
    abel
  have e : trace (star (∑ i, X i)*(∑ i, X i)) = 2*(Fintype.card n:ℂ) := by
    rw [star_sum,Matrix.sum_mul,trace_sum]
    have b (i) : trace (star (X i)*(∑ j, X j)) = (Fintype.card n:ℂ)/2 := by
      rw [Matrix.mul_sum,trace_sum,Finset.sum_eq_single i]
      · exact diagonal_trace W i (h i)
      · exact fun j _ hj => mixed_trace W i j hj.symm
      · simp
    simp only [b,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring
  rw [a,star_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,trace_smul,trace_smul,e]
  simp
  ring

/-- On the whole regular set, a volume fraction of the trace is
missing from D†D. This needs no information on individual eigenvalues. -/
theorem trace_deficit {N : ℕ+} (hn : 3 ≤ N.val) (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) :
    (trace (star (overlap cut U)*overlap cut U)).re ≤
      (97/98)*(Fintype.card (Component N):ℝ) := by
  let W := YM.CF.Lat.frame adjointHom U cut
  have a := polar_trace W (band adjointHom U cut (plaq_regular U h))
  have e (i) : trace (W.T i * W.T i) = 0 := by
    change trace (YM.CF.Lat.shift adjointHom U cut i * YM.CF.Lat.shift adjointHom U cut i) = 0
    rw [shift_is]
    exact no_return hn cut U i
  rw [skew_cost W e] at a
  rw [← overlap_is cut U h]
  change (trace (star W.overlap * W.overlap)).re ≤ _
  linarith only [a]

theorem inverse_lower (D : Op n) (q : D.det ≠ 0)
    (h : (trace (star D*D)).re ≤ (97/98)*(Fintype.card n:ℝ)) :
    (98/97)*(Fintype.card n:ℝ) ≤ (trace (star D*D)⁻¹).re := by
  have e : D⁻¹ * D = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr q)
  have t : star D*star D⁻¹ = 1 := by rw [← star_mul,e,star_one]
  have v : D⁻¹ * star D⁻¹ = (star D*D)⁻¹ := by
    symm
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (star D) D,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr q),Matrix.mul_one,t]
  have z := nonneg_trace (mul_star_self_nonneg (D⁻¹-(98/97:ℝ) • star D))
  simp only [star_sub,star_smul,star_trivial,star_star,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,e,t,v,trace_sub,trace_smul,trace_one,
    Complex.smul_re,Complex.sub_re,Complex.natCast_re,smul_eq_mul] at z
  linarith only [h,z]

/-- A uniform lower bound on the contact-subtracted propagator.
It is valid for every invertible regular field, with arbitrary holonomy. -/
theorem propagator_lower {N : ℕ+} (hn : 3 ≤ N.val) (cut : Lattice N) (U : GaugeField N)
    (h : Regular U) (n : (overlap cut U).det ≠ 0) :
    let K := propagator (overlap cut U)
    (12/97)*N.val^4 ≤ (trace (star K*K)).re := by
  have b := inverse_lower _ n (trace_deficit hn cut U h)
  have c : (Fintype.card (Component N) : ℝ) = 12*N.val^4 := by
    simp [Component,Lattice,ZMod.card]
    ring
  rw [c] at b
  dsimp only
  rw [regular_trace cut U h n]
  linarith only [b]

end
end Paper.PairFlip
