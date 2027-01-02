import Paper.TwoPoint
import Paper.Valence

/-! # From the two-bilinear numerator to a spectral trace

Sum over all sites, colors and spin components. Compare to the
inverse square measured at positive mass, keeping the vacuum massless.
Multiply by the vacuum before including singular backgrounds. -/

namespace Paper.PairFlip
open Matrix YM.CF YM.CF.Lat Paper.LowModes
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
attribute [local instance] opCStarAlgebra
noncomputable section
variable {N : ℕ+}

/-- The two rows of the left-to-right block have equal squared norm. -/
theorem second_row (K : FieldOp N) (q : onSpin realForm * K.map star = K * onSpin realForm)
    (x y : Lattice N) (i j : Fin 3) :
    Complex.normSq (K (x,1,i) (y,2,j)) + Complex.normSq (K (x,1,i) (y,3,j)) =
      row x y i j K := by
  have e (s : Fin 4) := congrArg (fun M : FieldOp N => M (x,1,i) (y,s,j)) q
  have h := e 2
  have t := e 3
  simp only [spin_left,spin_right,Matrix.map_apply] at h t
  simp [realForm,Fin.sum_univ_four] at h t
  rw [← h,← t,row]
  simp [add_comm]

/-- The trace sum at ordered positions includes both orientations.
The lower off-diagonal block exchanges x,i with y,j. -/
theorem spin_cost (K : FieldOp N) (p : onSpin gammaFive * K + K * onSpin gammaFive = 0)
    (q : onSpin realForm * K.map star = K * onSpin realForm) (r : star K = -K)
    (x y : Lattice N) (i j : Fin 3) :
    (∑ s : Fin 4, ∑ t : Fin 4, Complex.normSq (K (x,s,i) (y,t,j))) =
      2*(row x y i j K + row y x j i K) := by
  have h (s t : Fin 4) := congrArg (fun M : FieldOp N => M (x,s,i) (y,t,j)) p
  simp only [Matrix.add_apply,spin_left,spin_right,Matrix.zero_apply] at h
  have zero (s t : Fin 4) (same : (s.val < 2 ↔ t.val < 2)) : K (x,s,i) (y,t,j) = 0 := by
    have a := h s t
    fin_cases s <;> fin_cases t <;> simp [gammaFive,Fin.sum_univ_four] at same a <;>
      exact a
  have swap (s t : Fin 4) :
      Complex.normSq (K (x,s,i) (y,t,j)) = Complex.normSq (K (y,t,j) (x,s,i)) := by
    have a := congrArg (fun M : FieldOp N => M (y,t,j) (x,s,i)) r
    simp only [star_apply,Matrix.neg_apply] at a
    simpa using congrArg Complex.normSq a
  have a := second_row K q x y i j
  have b := second_row K q y x j i
  simp only [Fin.sum_univ_four, zero 0 0 (by decide), zero 0 1 (by decide),
    zero 1 0 (by decide), zero 1 1 (by decide), zero 2 2 (by decide),
    zero 2 3 (by decide), zero 3 2 (by decide), zero 3 3 (by decide), map_zero,
    swap 2 0, swap 3 0, swap 2 1, swap 3 1]
  unfold row at a b ⊢
  linarith only [a,b]

/-- Sum over both spacetime points and the two independently chosen colors. -/
theorem trace_rows (K : FieldOp N) (p : onSpin gammaFive * K + K * onSpin gammaFive = 0)
    (q : onSpin realForm * K.map star = K * onSpin realForm) (r : star K = -K) :
    (trace (star K*K)).re =
      4*∑ x, ∑ y, ∑ f : Fin 2 → Fin 3, row x y (f 0) (f 1) K := by
  have t : (trace (star K*K)).re =
      ∑ u : Component N, ∑ v : Component N, Complex.normSq (K u v) := by
    rw [trace_mul_comm]
    simp only [trace,diag_apply,Matrix.mul_apply,star_apply,Complex.re_sum]
    simp [Complex.mul_conj]
  have a (g : Component N → ℝ) :
      ∑ u, g u = ∑ i : Lattice N × Fin 3, ∑ s : Fin 4, g (i.1,s,i.2) := by
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have b : (trace (star K*K)).re =
      ∑ i : Lattice N × Fin 3, ∑ j : Lattice N × Fin 3,
        ∑ s : Fin 4, ∑ u : Fin 4, Complex.normSq (K (i.1,s,i.2) (j.1,u,j.2)) := by
    rw [t,a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm,a]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  let g := fun i j : Lattice N × Fin 3 => row i.1 j.1 i.2 j.2 K
  have c : (∑ i, ∑ j, g j i) = ∑ i, ∑ j, g i j := Finset.sum_comm
  have d : (trace (star K*K)).re = 4*∑ i, ∑ j, g i j := by
    simp_rw [b,spin_cost K p q r]
    change (∑ i, ∑ j, 2*(g i j+g j i)) = _
    simp only [← Finset.mul_sum,Finset.sum_add_distrib,c]
    ring
  rw [d]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e := (finTwoArrowEquiv (Fin 3)).sum_comp
    (fun u : Fin 3 × Fin 3 => row x y u.1 u.2 K)
  rw [Fintype.sum_prod_type] at e
  exact e.symm

/-- The literal two-bilinear coefficient, including coincidence. -/
theorem pair_sum (cut : Lattice N) (V : GaugeField N) (r : Regular V)
    (n : (overlap cut V).det ≠ 0) :
    let K := propagator (overlap cut V)
    (∑ x, ∑ y, reading cut V (positions x y) (trivialField (N*2))) =
      gluinoIntegral cut V 0 0 * ((trace (star K*K)).re : ℂ) := by
  dsimp only
  have a := trace_rows _ (anti cut V r n) (reality cut V r n) (skew cut V r n)
  simp only [two _ _ cut V r n,a,Complex.ofReal_mul,Complex.ofReal_sum,
    ← Finset.mul_sum,Complex.ofReal_ofNat]
  ring

theorem massive_lower_scalar {u m : ℝ} (h : 0 < u) (b : u ≤ 1) (q : m^2 ≤ 1) :
    (m^2+(1-m^2)*u)⁻¹ - 1 ≤ (1-m^2)*(u⁻¹ - 1) := by
  have a : u ≤ m^2+(1-m^2)*u := by nlinarith [mul_nonneg (sq_nonneg m) (sub_nonneg.mpr b)]
  have p := h.trans_le a
  have l := div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr b)) h a
  calc
    _ = (1-m^2)*(1-u)/(m^2+(1-m^2)*u) := by field_simp; ring
    _ ≤ _ := l
    _ = _ := by field_simp

/-- Trace of the contact-subtracted propagator on the invertible set. -/
theorem regular_trace (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    (n : (overlap cut U).det ≠ 0) :
    let D := overlap cut U
    let K := propagator D
    (trace (star K*K)).re = (trace (star D*D)⁻¹).re - 12*N.val^4 := by
  let D := overlap cut U
  let K := propagator D
  have w : D*D⁻¹=1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr n)
  have t : (star D*D)⁻¹ = D⁻¹ * star D⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (star D) D, w, Matrix.mul_one,← star_mul]
    rw [nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr n),star_one]
  have r : star K = -K := skew cut U h n
  have a : D⁻¹ * star D⁻¹ = 1 + star K*K := by
    have e : D⁻¹ = 1+K := by unfold K propagator; abel
    rw [e,star_add,star_one,r]
    noncomm_ring
  change (trace (star K*K)).re = (trace (star D*D)⁻¹).re - _
  have c : (Fintype.card (Component N) : ℝ) = 12*N.val^4 := by
    simp [Component,Lattice,ZMod.card]
    ring
  rw [t,a,trace_add,Complex.add_re,trace_one,Complex.natCast_re,c]
  ring

theorem massive_lower (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    (n : (overlap cut U).det ≠ 0) {m : ℝ} (q : m^2 ≤ 1) :
    let K := propagator (overlap cut U)
    let A := star (Paper.massive cut U m) * Paper.massive cut U m
    (trace A⁻¹).re - 12*N.val^4 ≤ (1-m^2)*(trace (star K*K)).re := by
  let y := isHermitian_conjTranspose_mul_self (overlap cut U)
  let d := y.eigenvalues
  let V := y.eigenvectorUnitary
  have e : star (overlap cut U)*overlap cut U=spectral V d := y.spectral_theorem
  have z := overlap_interval cut U h V d e
  have a : ∀ i, 0 < d i := by
    have nd : (star (overlap cut U)*overlap cut U).det ≠ 0 := by
      rw [det_mul,Matrix.star_eq_conjTranspose,det_conjTranspose]
      exact mul_ne_zero (star_ne_zero.mpr n) n
    rw [Matrix.star_eq_conjTranspose,y.det_eq_prod_eigenvalues] at nd
    intro i
    refine lt_of_le_of_ne (z i).1 fun u => nd ?_
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by change (d i : ℂ)=0; exact_mod_cast u.symm)
  have t : star (Paper.massive cut U m)*Paper.massive cut U m =
      spectral V (fun i => m^2+(1-m^2)*d i) := by
    rw [massive_square cut U h,e,← spectral_one V,spectral_smul,spectral_smul,spectral_add]
    congr 1
    funext i
    simp
  have w (i) : 0 < m^2 + (1-m^2)*d i := by
    have := mul_nonneg (sq_nonneg m) (sub_nonneg.mpr (z i).2)
    nlinarith [a i]
  have r := (inverse_trace V _ t w).2
  have l := (inverse_trace V d e a).2
  have b := Finset.sum_le_sum (s:=Finset.univ) fun i _ => massive_lower_scalar (a i) (z i).2 q
  have c : ∑ _i : Component N, (1:ℝ) = 12*N.val^4 := by
    simp [Component,Lattice,ZMod.card]
    ring
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,c] at b
  dsimp only
  rw [regular_trace cut U h n,r,l]
  exact b

/-- Multiply by the massless vacuum before leaving the invertible set.
A nonzero two-pair numerator on a singular background causes no problem. -/
theorem undivided_lower (cut : Lattice N) (U : GaugeField N) (h : Regular U)
    {m : ℝ} (q : m^2 ≤ 1) :
    let A := star (Paper.massive cut U m) * Paper.massive cut U m
    (gluinoIntegral cut U 0 0).re * ((trace A⁻¹).re - 12*N.val^4) ≤
      (1-m^2)*∑ x, ∑ y, (reading cut U (positions x y) (trivialField (N*2))).re := by
  intro A
  by_cases z : (overlap cut U).det = 0
  · have v := gluino_sq cut U h 0
    rw [massless,z] at v
    rw [show gluinoIntegral cut U 0 0 = 0 from eq_zero_of_pow_eq_zero v,Complex.zero_re,zero_mul]
    refine mul_nonneg (sub_nonneg.mpr q) (Finset.sum_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => ?_)
    exact (Complex.le_def.mp (weight cut U h _ (separate x y) _)).1
  have t := congrArg Complex.re (pair_sum cut U h z)
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] at t
  rw [t,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (massive_lower cut U h z q)
    (Complex.le_def.mp (gluino_nonneg cut U h)).1

end
end Paper.PairFlip
