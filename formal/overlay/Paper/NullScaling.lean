import Paper.Saturate
import Paper.Tame

/-! # Scaling only null directions in a skew Gaussian

The determinant of this substitution is known in the null subspace.
Consequently a polynomial of degree below the number of null directions
integrates to zero. At equality only the top part evaluated on these
directions contributes. All limits are of finite polynomials after
applying an arbitrary scalar linear functional. -/

namespace Paper.Berezin
open Matrix Filter Module
open scoped Topology
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n]

/-- Multiply the image of P by z and fix its kernel. -/
def stretch (P : Matrix n n ℂ) (z : ℂ) := 1 + (z-1) • P

/-- Coefficient of degree k under the substitution, including the upper
degree bound. The test is made in every scalar component. -/
def Leading (P : Matrix n n ℂ) (k : ℕ) (X Y : Grass n) : Prop :=
  ∀ φ : Grass n →ₗ[ℂ] ℂ, Tendsto (fun t : ℂ => φ (t^k • subst (stretch P t⁻¹) X))
    (𝓝[≠] 0) (𝓝 (φ Y))

namespace Leading
variable {P : Matrix n n ℂ} {k j : ℕ} {X Y U V : Grass n}

theorem generator (P : Matrix n n ℂ) (i : n) : Leading P 1 (gen i) (subst P (gen i)) := by
  intro φ
  have t : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := (t.smul (tendsto_const_nhds (x:=φ (gen i)))).add
    ((tendsto_const_nhds (x:=(1:ℂ)) |>.sub t).smul (tendsto_const_nhds (x:=φ (subst P (gen i)))))
  rw [zero_smul,zero_add,sub_zero,one_smul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have nz : z≠0 := hz
  have e : subst (stretch P z⁻¹) (gen i) = gen i + (z⁻¹-1) • subst P (gen i) := by
    rw [subst_gen,subst_gen,stretch]
    simp [Matrix.one_apply,add_smul,Finset.sum_add_distrib,ite_smul,Finset.smul_sum,smul_smul]
  rw [e,pow_one,smul_add,smul_smul,mul_sub,mul_inv_cancel₀ nz,mul_one,map_add,map_smul,map_smul]

lemma one (P : Matrix n n ℂ) : Leading P 0 1 1 := by
  intro φ
  simp

lemma add (h : Leading P k X Y) (g : Leading P k U V) :
    Leading P k (X+U) (Y+V) := by
  intro φ
  simpa only [map_add,smul_add] using (h φ).add (g φ)

lemma sub (h : Leading P k X Y) (g : Leading P k U V) :
    Leading P k (X-U) (Y-V) := by
  intro φ
  simpa only [map_sub,smul_sub] using (h φ).sub (g φ)

lemma smul (h : Leading P k X Y) (z : ℂ) :
    Leading P k (z • X) (z • Y) := by
  intro φ
  have a := h (z • φ)
  simpa only [LinearMap.smul_apply,map_smul,smul_smul,mul_comm z] using a

lemma sum {ι : Type} (s : Finset ι) {X Y : ι → Grass n} (h : ∀ i, Leading P k (X i) (Y i)) :
    Leading P k (∑ i ∈ s, X i) (∑ i ∈ s, Y i) := by
  intro φ
  simp only [map_sum,Finset.smul_sum]
  exact tendsto_finsetSum s fun i _ => h i φ

lemma raise (h : Leading P k X Y) (l : k < j) : Leading P j X 0 := by
  intro φ
  have t : Tendsto (fun t : ℂ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have e := (t.pow (j-k)).smul (h φ)
  rw [zero_pow (Nat.sub_ne_zero_of_lt l),zero_smul] at e
  simpa only [map_zero,← map_smul,smul_smul,← pow_add,Nat.sub_add_cancel l.le] using e

/-- Product in the given order, also for odd insertions. -/
theorem mul (h : Leading P k X Y) (g : Leading P j U V) :
    Leading P (k+j) (X*U) (Y*V) := by
  intro φ
  let b := finBasis ℂ (Grass n)
  have e (A B : Grass n) : φ (A*B) = ∑ i, b.coord i A • φ (b i*B) :=
    Tame.expand (fun _ : Unit => A) (φ ∘ₗ LinearMap.mulRight ℂ B) ()
  rw [e Y V]
  have exp (t : ℂ) : φ (t^(k+j) • subst (stretch P t⁻¹) (X*U)) =
      ∑ i, b.coord i (t^k • subst (stretch P t⁻¹) X) •
        φ (b i*(t^j • subst (stretch P t⁻¹) U)) := by
    rw [map_mul,pow_add,← smul_mul_smul_comm,e]
  simp only [exp]
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (h (b.coord i)).smul (g (φ ∘ₗ LinearMap.mulLeft ℂ (b i)))

end Leading

variable {r : ℕ} (A : Matrix n n ℂ) (a : Aᵀ= -A)
    (L : Matrix n (Fin r) ℂ) (R : Matrix (Fin r) n ℂ)
    (ker : A*L=0) (inv : R*L=1)

include inv in
theorem stretch_det (z : ℂ) : (stretch (L*R) z).det = z^r := by
  have e : (1 : Matrix (Fin r) (Fin r) ℂ) + (z-1) • 1 = z • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [sub_smul,one_smul,add_sub_cancel]
  rw [stretch,← Matrix.smul_mul,det_one_add_mul_comm,Matrix.mul_smul,inv,e,
    det_smul,det_one,mul_one,Fintype.card_fin]

include ker a in
lemma stretch_form (z : ℂ) : (stretch (L*R) z)ᵀ * A * stretch (L*R) z = A := by
  have h : A*(L*R)=0 := by rw [← Matrix.mul_assoc,ker,Matrix.zero_mul]
  have q : (L*R)ᵀ*A=0 := by
    have k := congrArg Matrix.transpose h
    rwa [transpose_mul,a,Matrix.mul_neg,transpose_zero,neg_eq_zero] at k
  rw [stretch,transpose_add,transpose_one,transpose_smul,add_mul,one_mul,
    Matrix.smul_mul,q,smul_zero,add_zero,mul_add,mul_one,Matrix.mul_smul,h,smul_zero,add_zero]

include a ker inv in
/-- Extract the r-th coefficient by changing the null coordinates only. -/
theorem top_null {X Y : Grass n} (h : Leading (L*R) r X Y) :
    berezinOn (gaussianOn A * X) = berezinOn (gaussianOn A * Y) := by
  have t := h (berezinOn ∘ₗ LinearMap.mulLeft ℂ (gaussianOn A))
  refine tendsto_nhds_unique tendsto_const_nhds (t.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with z hz
  have nz : z≠0 := hz
  change berezinOn (gaussianOn A * (z^r • subst (stretch (L*R) z⁻¹) X)) = _
  have e := berezin_subst (stretch (L*R) z⁻¹) (gaussianOn A * X)
  rw [map_mul,gaussian_subst,stretch_form A a L R ker,stretch_det L R inv] at e
  rw [mul_smul_comm,map_smul,e,smul_eq_mul,← mul_assoc,← mul_pow,mul_inv_cancel₀ nz,one_pow,one_mul]

end
end Paper.Berezin
