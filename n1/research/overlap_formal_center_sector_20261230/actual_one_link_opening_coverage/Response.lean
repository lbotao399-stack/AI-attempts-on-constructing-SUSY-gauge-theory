import HigherLaw

/-! Finite trial spaces and response of the original half-overlap. -/
set_option autoImplicit false
set_option maxRecDepth 7000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655 Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open Finset Higher1655
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Opening1655

variable {I : Type} [Fintype I]

/-- Squared Hilbert length with no averaging over color, spin or sites. -/
def energy (v : I → ℂ) : ℝ := ∑ i, q (v i)

theorem energy_dot (v : I → ℂ) : energy v = (star v ⬝ᵥ v).re := by
  rw [dotProduct, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  rfl

variable [DecidableEq I]

theorem energy_unitary (V : UNI I) (v : I → ℂ) :
    energy (V.val *ᵥ v) = energy v := by
  rw [energy_dot, energy_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
  change (star v ⬝ᵥ (star V.val * V.val) *ᵥ v).re = _
  rw [V.property.1, Matrix.one_mulVec]

theorem resolved_energy (D : Op I) (V : UNI I) (z : I → ℂ)
    (diag : D = V.val * Matrix.diagonal z * star V.val) (v : I → ℂ) :
    energy (D *ᵥ v) = ∑ i, q (z i) * q ((star V.val *ᵥ v) i) := by
  rw [diag, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, energy_unitary]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal, q, Complex.normSq_mul]
  rfl

/-- A nonzero soft trial has a nonzero component in the closed low band.
Here and below r is a squared height. -/
theorem trial_component (D : Op I) (V : UNI I) (z : I → ℂ)
    (diag : D = V.val * Matrix.diagonal z * star V.val) (r : ℝ)
    (v : I → ℂ) (nv : v ≠ 0) (trial : energy (D *ᵥ v) ≤ r * energy v) :
    ∃ i, q (z i) ≤ r ∧ (star V.val *ᵥ v) i ≠ 0 := by
  let w := star V.val *ᵥ v
  have recov : V.val *ᵥ w = v := by
    unfold w
    rw [Matrix.mulVec_mulVec, V.property.2, Matrix.one_mulVec]
  have hw : w ≠ 0 := by
    intro h
    apply nv
    rw [← recov,h,Matrix.mulVec_zero]
  have eq : energy v = energy w := by rw [← recov,energy_unitary]
  rw [resolved_energy D V z diag,eq,energy,Finset.mul_sum] at trial
  by_contra! neg
  have lt (i : I) (hi : w i ≠ 0) : r * q (w i) < q (z i) * q (w i) :=
    mul_lt_mul_of_pos_right (lt_of_not_ge fun hl => hi (neg i hl)) (Complex.normSq_pos.mpr hi)
  apply (not_lt_of_ge trial)
  apply Finset.sum_lt_sum
  · intro i _
    by_cases hi : w i = 0
    · change r * q (w i) ≤ q (z i) * q (w i)
      simp [hi,q]
    · exact (lt i hi).le
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    exact ⟨i,mem_univ _,lt i hi⟩

/-- Restricting the coordinate map to the low indices is injective on the
whole trial space. The count includes ties at threshold. -/
theorem trial_rank (D : Op I) (V : UNI I) (z : I → ℂ)
    (diag : D = V.val * Matrix.diagonal z * star V.val) (r : ℝ)
    (S : Submodule ℂ (I → ℂ))
    (trial : ∀ v ∈ S, energy (D *ᵥ v) ≤ r * energy v) :
    Module.finrank ℂ S ≤ (univ.filter fun i => q (z i) ≤ r).card := by
  let J := univ.filter fun i => q (z i) ≤ r
  let f : S →ₗ[ℂ] (J → ℂ) := LinearMap.pi fun j =>
    (LinearMap.proj j.val).comp ((Matrix.mulVecLin (star V.val)).comp S.subtype)
  have hf : Function.Injective f := by
    intro v w hv
    by_contra ne
    have nz : (v-w : S).val ≠ 0 := fun eq => ne (sub_eq_zero.mp (Subtype.ext eq))
    obtain ⟨i,hi,hn⟩ := trial_component D V z diag r _ nz (trial _ (v-w).property)
    have eq := congrFun (show f (v-w) = 0 by rw [map_sub,hv,sub_self]) ⟨i,mem_filter.mpr
      ⟨mem_univ _,hi⟩⟩
    exact hn eq
  have h := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_pi,Fintype.card_coe] at h
  exact h

variable {N : Side}

/-- The required input controls the change only on the initial kernel. -/
def response (e : Order N) (U U' : Bkg N) (r : ℝ) : Prop :=
  ∀ v, dir e U *ᵥ v = 0 → energy ((dir e U' - dir e U) *ᵥ v) ≤ r * energy v

theorem response_rank (e : Order N) (U U' : Bkg N) (r : ℝ)
    (changeD : response e U U' r) (z : Modes N) (hz : resolves e U' z) :
    kernelDim U 0 ≤ (univ.filter fun i => q (z i) ≤ r).card := by
  obtain ⟨V,diag⟩ := hz
  rw [← dim_eq e U 0,dim,zero_smul,sub_zero]
  apply trial_rank _ V z diag
  intro v hv
  have h : dir e U *ᵥ v = 0 := hv
  simpa only [Matrix.sub_mulVec,h,sub_zero] using changeD v h

/-- Loss of kernel dimension forces a soft, strictly positive quartet.
The orientation is represented by the upper-half-plane eigenvalue. -/
theorem response_witness (e : Order N) (U U' : Bkg N)
    (cap : PlaqBound matter U' (1/60)) (n : ℕ) (even : N.val = 2*n)
    (r : ℝ) (small : r < 1) (changeD : response e U U' r)
    (loss : kernelDim U' 0 < kernelDim U 0) (z : Modes N) (hz : resolves e U' z) :
    ∃ t ∈ upper z, 0 < q t ∧ q t ≤ r := by
  have h := loss.trans_le (response_rank e U U' r changeD z hz)
  rw [← Spectral.count e U' z hz 0,Spectral.multiplicity] at h
  obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card h
  have hl := (mem_filter.mp hi).2
  have cover := spectral_cover z (circle e U' cap z hz)
    (degeneracy e U' cap n even z hz).2 i
  simp only [mem_insert,mem_union,mem_image] at cover
  rcases cover with zero | one | pos | ⟨t,ht,eq⟩
  · exact False.elim (hn (mem_filter.mpr ⟨mem_univ _,zero⟩))
  · simp [one,q] at hl
    exact False.elim (small.not_ge hl)
  · exact ⟨_,pos,(upper_q z (circle e U' cap z hz) pos).1,hl⟩
  · refine ⟨t,ht,(upper_q z (circle e U' cap z hz) ht).1,?_⟩
    simpa [← eq,q,Complex.star_def] using hl

/-- The real-valued count splits into exact zero modes and four times
the positive low quartet count. No flux or index hypothesis is used. -/
theorem band_count (e : Order N) (U : Bkg N)
    (cap : PlaqBound matter U (1/60)) (n : ℕ) (even : N.val = 2*n)
    (z : Modes N) (hz : resolves e U z) (r : ℝ) (hr : 0 ≤ r) (small : r < 1) :
    ((univ.filter fun i => q (z i) ≤ r).card : ℝ) = (kernelDim U 0 : ℝ) +
      4 * ∑ t ∈ upper z, Higher1655.slots z t * (if q t ≤ r then 1 else 0) := by
  obtain ⟨he,hp⟩ := degeneracy e U cap n even z hz
  let f := fun t : ℂ => if q t ≤ r then (1:ℝ) else 0
  have h := congrArg Multiplicative.toAdd (regroup z (circle e U cap z hz) hp
    (fun t => Multiplicative.ofAdd (f t)))
  have hs (t : ℂ) : f ((starRingEnd ℂ) t) = f t := by simp [f,q]
  have h0 : f 0 = 1 := by simp [f,q,hr]
  have h1 : f 1 = 0 := by simp [f,q,small.not_ge]
  simp [toAdd_prod,toAdd_pow,toAdd_mul,hs,h0,h1,nsmul_eq_mul] at h
  have countf : ((univ.filter fun i => q (z i) ≤ r).card : ℝ) = ∑ i, f (z i) := by
    simp [f,Finset.sum_boole]
  rw [countf,h,Spectral.count e U z hz 0,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  have hf : (Spectral.multiplicity z t : ℝ) = Higher1655.slots z t * 2 := by
    unfold Higher1655.slots
    exact_mod_cast (Nat.div_mul_cancel (even_iff_two_dvd.mp (he t))).symm
  rw [hf]
  unfold f
  ring

/-- The excess kernel dimension controls the filtered response. This retains
multiplicity and uses no division by a Pfaffian or the response radius. -/
theorem response_residual (e : Order N) (U U' : Bkg N)
    (cap : PlaqBound matter U' (1/60)) (n : ℕ) (even : N.val = 2*n)
    (r : ℝ) (hr : 0 ≤ r) (small : r < 1) (changeD : response e U U' r) (L : ℕ) :
    ((kernelDim U 0 : ℝ) - kernelDim U' 0) * (1-r)^(L+1) *
      (Spectral.coeffAt e (zeroPairs U') U').re ≤
      4 * r * residual e U' (zeroPairs U') L := by
  obtain ⟨z,hz⟩ := resolve e U' cap
  let F := fun t => Higher1655.slots z t * (if q t ≤ r then 1 else 0)
  let G := fun t => Higher1655.slots z t * ((1-q t)^(L+1)/q t)
  have h : (kernelDim U 0 : ℝ) ≤ ((univ.filter fun i => q (z i) ≤ r).card : ℝ) := by
    exact_mod_cast response_rank e U U' r changeD z hz
  rw [band_count e U' cap n even z hz r hr small] at h
  have hcount : (kernelDim U 0 : ℝ) - kernelDim U' 0 ≤ 4 * ∑ t ∈ upper z, F t :=
    sub_le_iff_le_add'.mpr h
  have hp : 0 ≤ (1-r)^(L+1) := pow_nonneg (sub_nonneg.mpr small.le) _
  have bound : (∑ t ∈ upper z, F t) * (1-r)^(L+1) ≤ r * ∑ t ∈ upper z, G t := by
    rw [Finset.sum_mul,Finset.mul_sum]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨p,u⟩ := upper_q z (circle e U' cap z hz) ht
    have sg : 0 ≤ (1-q t)^(L+1)/q t :=
      div_nonneg (pow_nonneg (sub_nonneg.mpr u.le) _) p.le
    have sn : 0 ≤ Higher1655.slots z t := Nat.cast_nonneg _
    unfold F G
    by_cases low : q t ≤ r
    · rw [if_pos low,mul_one,mul_left_comm r]
      apply mul_le_mul_of_nonneg_left _ sn
      calc
        _ ≤ (1-q t)^(L+1) :=
          pow_le_pow_left₀ (sub_nonneg.mpr small.le) (sub_le_sub_left low _) _
        _ = q t * ((1-q t)^(L+1)/q t) := (mul_div_cancel₀ _ p.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_right low sg
    · rw [if_neg low,mul_zero,zero_mul]
      exact mul_nonneg hr (mul_nonneg sn sg)
  have le := (mul_le_mul_of_nonneg_right hcount hp)
  rw [mul_assoc] at le
  have t := mul_le_mul_of_nonneg_right
    (le.trans (mul_le_mul_of_nonneg_left bound (by norm_num)))
    (coeff_leading e U' cap n even).le
  rw [residual_lead e U' cap n even z hz L]
  refine t.trans_eq ?_
  unfold G
  ring


/-- The physical Wilson grading is unitary, so the squared change in the
half-overlap on a vector is exactly one quarter of that in the sign. -/
theorem sign_energy [Nonempty I] (A B : WilsonFrame I) (hc : B.chir = A.chir)
    (v : I → ℂ) :
    4 * energy ((B.overlap - A.overlap) *ᵥ v) =
      energy ((polarity B.H - polarity A.H) *ᵥ v) := by
  let C : UNI I := ⟨A.chir,by
    constructor <;> rw [A.chirSA.star_eq,A.chirSq]⟩
  have half (w : I → ℂ) : 4 * energy ((1/2:ℝ) • w) = energy w := by
    rw [energy,energy,Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply,Complex.real_smul,q,Complex.normSq_mul,Complex.normSq_ofReal,q]
    ring
  rw [WilsonFrame.overlap,WilsonFrame.overlap,hc,← smul_sub,add_sub_add_left_eq_sub,
    ← mul_sub, Matrix.smul_mulVec,half, ← Matrix.mulVec_mulVec]
  exact energy_unitary C _

/-- Explicit pullback of energy from the physical spin, color and site indices. -/
theorem energy_index (e : Order N) (v : Model N → ℂ) :
    energy (v ∘ index e) = energy v :=
  Equiv.sum_comp (index e) (fun i => q (v i))

/-- Use the unpermuted AP Wilson signs directly as a sufficient test.
It is enough to test the original kernel, with no choices of eigenvectors. -/
theorem response_of_sign (e : Order N) (U U' : Bkg N) (r : ℝ)
    (test : ∀ w, (rotated axes U).overlap *ᵥ w = 0 →
      energy ((polarity (rotated axes U').H - polarity (rotated axes U).H) *ᵥ w)
        ≤ 4 * (r * energy w)) : response e U U' r := by
  intro v hv
  let w := v ∘ (index e).symm
  have rep (A : Bkg N) :
      dir e A *ᵥ v = ((rotated axes A).overlap *ᵥ w) ∘ index e :=
    Matrix.submatrix_mulVec_equiv _ _ _ _
  have hw : (rotated axes U).overlap *ᵥ w = 0 := by
    rw [rep] at hv
    funext i
    obtain ⟨j,rfl⟩ := (index e).surjective i
    exact congrFun hv j
  have ww : energy w = energy v :=
    Equiv.sum_comp (index e).symm (fun i => q (v i))
  have ht := test w hw
  rw [← sign_energy (rotated axes U) (rotated axes U') rfl,Matrix.sub_mulVec,
    hw,sub_zero,ww] at ht
  rw [Matrix.sub_mulVec,hv,sub_zero,rep,energy_index]
  exact le_of_mul_le_mul_left ht (by norm_num)


/-- Hilbert-Schmidt square with ordinary, unnormalized trace. -/
def hs (A : Op I) : ℝ := ∑ j, energy (A.col j)

omit [DecidableEq I] in
theorem hs_star (A : Op I) : hs (star A) = hs A := by
  unfold hs energy
  rw [sum_comm]
  simp [Matrix.col,Matrix.star_apply,q]

theorem hs_left (V : UNI I) (A : Op I) : hs (V.val * A) = hs A :=
  sum_congr rfl fun j _ => energy_unitary V (A.col j)

theorem hs_frame (V W : UNI I) (A : Op I) :
    hs (star V.val * A * W.val) = hs A := by
  rw [← hs_star,star_mul]
  exact (hs_left (star W) _).trans ((hs_star _).trans (hs_left (star V) _))

variable [Nonempty I]

omit [Nonempty I] in
theorem cross_entry (V W : UNI I) (d f : I → ℝ) (i j : I) :
    (star V.val * (spectral V d - spectral W f) * W.val) i j =
      ((d i - f j : ℝ) : ℂ) * (star V.val * W.val) i j := by
  rw [mul_sub,sub_mul,spectral,twist_formula,spectral,twist_formula]
  simp only [← mul_assoc,V.property.1,one_mul]
  rw [mul_assoc _ (star W.val) W.val,W.property.1,mul_one,
    mul_assoc (Matrix.diagonal _) (star V.val) W.val,
    Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.ofReal_sub]
  ring

theorem sign_scalar (x y : ℝ) (hx : 1/2 ≤ x^2) (hy : 1/2 ≤ y^2) :
    ((if 0 < x then 1 else -1 : ℝ) - (if 0 < y then 1 else -1))^2 ≤
      2 * (x-y)^2 := by
  have h : 1/4 ≤ (x*y)^2 := by
    rw [mul_pow]
    have ht := mul_le_mul hx hy (by norm_num) (sq_nonneg _)
    linarith
  split_ifs with a b b
  · nlinarith [sq_nonneg (x-y)]
  · have p := mul_nonpos_of_nonneg_of_nonpos a.le (le_of_not_gt b)
    have s : x*y ≤ -1/2 := by nlinarith
    nlinarith
  · have p := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt a) b.le
    have s : x*y ≤ -1/2 := by nlinarith
    nlinarith
  · nlinarith [sq_nonneg (x-y)]

theorem sign_hs (A B : Op I) (ha : Safe A) (hb : Safe B) :
    hs (polarity A - polarity B) ≤ 2 * hs (A-B) := by
  obtain ⟨V,d,rfl⟩ := spectral_exists A ha.self
  obtain ⟨W,f,rfl⟩ := spectral_exists B hb.self
  rw [polarity_spectral _ _ ha,polarity_spectral _ _ hb,← hs_frame V W,← hs_frame V W
    (spectral V d - spectral W f)]
  unfold hs energy
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [Matrix.col,Matrix.transpose_apply,cross_entry,q,Complex.normSq_mul,Complex.normSq_ofReal]
  rw [← mul_assoc,← sq,← sq (d i - f j)]
  exact mul_le_mul_of_nonneg_right (sign_scalar _ _ (ha.eig_lower rfl i) (hb.eig_lower rfl j))
    (Complex.normSq_nonneg _)


theorem frame_hs (A B : WilsonFrame I) (hc : B.chir = A.chir)
    (ha : Safe A.H) (hb : Safe B.H) :
    2 * hs (B.overlap - A.overlap) ≤ hs (B.H - A.H) := by
  have h := sign_hs _ _ hb ha
  have hsEq : 4 * hs (B.overlap - A.overlap) =
      hs (polarity B.H - polarity A.H) := by
    rw [hs,hs,Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← Matrix.mulVec_single_one, ← Matrix.mulVec_single_one]
    exact sign_energy A B hc (Pi.single j 1)
  linarith only [h,hsEq]

theorem overlap_hs (U U' : Bkg N) (cap : PlaqBound matter U (1/60))
    (cap' : PlaqBound matter U' (1/60)) :
    2 * hs ((rotated axes U').overlap - (rotated axes U).overlap) ≤
      hs ((rotated axes U').H - (rotated axes U).H) :=
  frame_hs (rotated axes U) (rotated axes U') rfl (pauli_safe U cap) (pauli_safe U' cap')

omit [DecidableEq I] [Nonempty I] in
theorem hs_energy (A : Op I) (v : I → ℂ) :
    energy (A *ᵥ v) ≤ hs A * energy v := by
  have h : hs A = ∑ i, ∑ j, q (A i j) := by
    unfold hs energy
    rw [sum_comm]
    rfl
  rw [h,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  change q (∑ j, A i j * v j) ≤ _
  rw [q,← Complex.sq_norm]
  have le := norm_sum_le (s:=univ) (fun j => A i j * v j)
  simp only [norm_mul] at le
  refine (pow_le_pow_left₀ (norm_nonneg _) le 2).trans ?_
  simpa only [Complex.sq_norm,q,energy] using
    (Finset.sum_mul_sq_le_sq_mul_sq univ (fun j => ‖A i j‖) (fun j => ‖v j‖))

theorem response_of_hs (e : Order N) (U U' : Bkg N)
    (cap : PlaqBound matter U (1/60)) (cap' : PlaqBound matter U' (1/60))
    (r : ℝ) (bound : hs ((rotated axes U').H - (rotated axes U).H) ≤ 2 * r) :
    response e U U' r := by
  apply response_of_sign
  intro w _
  refine (hs_energy _ _).trans ?_
  have h := sign_hs _ _ (pauli_safe U' cap') (pauli_safe U cap)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [h,bound])
    (sum_nonneg fun _ _ => Complex.normSq_nonneg _)

end Opening1655
