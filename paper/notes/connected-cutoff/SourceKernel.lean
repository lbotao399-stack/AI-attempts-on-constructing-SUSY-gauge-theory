import MinorOverlap

/-! # Invertibility of the doubled overlap kernel with diagonal sources

A kernel vector has components x = (1-D)y and Dy = -diag(r)x.
The overlap relation makes the real part of the pairing of x and Dy
zero. Strict positivity of every source's real part then kills x.
No inverse of the massless overlap is used.
-/
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
namespace Paper.Occupied
open Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem source_overlap_orthogonal (D : Matrix ι ι ℂ)
    (hD : D + star D = (2:ℝ) • (star D * D)) (y : ι → ℂ) :
    (star ((1-D) *ᵥ y) ⬝ᵥ (D *ᵥ y)).re = 0 := by
  have he : star (1-D) * D + star D * (1-D) = 0 := by
    rw [star_sub,star_one,sub_mul,one_mul,mul_sub,mul_one]
    calc
      _ = D + star D - (star D * D + star D * D) := by abel
      _ = 0 := by rw [hD,two_smul ℝ,sub_self]
  have hpair (A B : Matrix ι ι ℂ) :
      star (A *ᵥ y) ⬝ᵥ (B *ᵥ y) = star y ⬝ᵥ ((star A * B) *ᵥ y) := by
    rw [Matrix.star_mulVec,← Matrix.star_eq_conjTranspose,← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
  have h : star ((1-D) *ᵥ y) ⬝ᵥ (D *ᵥ y) + star (D *ᵥ y) ⬝ᵥ ((1-D) *ᵥ y) = 0 := by
    rw [hpair,hpair,← dotProduct_add,← Matrix.add_mulVec,he,Matrix.zero_mulVec,dotProduct_zero]
  rw [Matrix.star_dotProduct (D *ᵥ y) ((1-D) *ᵥ y)] at h
  have hr := congrArg Complex.re h
  rw [Complex.add_re,Complex.star_def,Complex.conj_re,Complex.zero_re] at hr
  linarith

theorem source_diagonal_zero (r : ι → ℂ) (hr : ∀ i, 0 < (r i).re)
    (x : ι → ℂ) (h : (star x ⬝ᵥ (diagonal r *ᵥ x)).re = 0) : x = 0 := by
  have he (i : ι) :
      (star x i * (diagonal r *ᵥ x) i).re = Complex.normSq (x i) * (r i).re := by
    rw [Pi.star_apply,Matrix.mulVec_diagonal,Complex.star_def]
    rw [show (starRingEnd ℂ) (x i) * (r i * x i) = x i * (starRingEnd ℂ) (x i) * r i by ring,
      Complex.mul_conj,Complex.re_ofReal_mul]
  rw [dotProduct,Complex.re_sum] at h
  simp only [he] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (Complex.normSq_nonneg (x i)) (hr i).le)).mp h
  funext i
  exact Complex.normSq_eq_zero.mp ((mul_eq_zero.mp (h0 i (Finset.mem_univ i))).resolve_right
    (hr i).ne')

theorem source_kernel_det_ne (C D : Matrix ι ι ℂ) (hC : C.det ≠ 0)
    (hD : D + star D = (2:ℝ) • (star D * D)) (r : ι → ℂ) (hr : ∀ i, 0 < (r i).re) :
    (fromBlocks (C*(diagonal r - 1)) C C (C*(D-1))).det ≠ 0 := by
  intro hz
  obtain ⟨v,hv0,hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  rw [Matrix.fromBlocks_mulVec] at hv
  let x : ι → ℂ := v ∘ Sum.inl
  let y : ι → ℂ := v ∘ Sum.inr
  have h₁ : (C*(diagonal r-1)) *ᵥ x + C *ᵥ y = 0 := funext fun i => congrFun hv (Sum.inl i)
  have h₂ : C *ᵥ x + (C*(D-1)) *ᵥ y = 0 := funext fun i => congrFun hv (Sum.inr i)
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_add] at h₁ h₂
  have hinj (z : ι → ℂ) (h : C *ᵥ z = 0) : z = 0 := by
    by_contra hn
    exact hC (Matrix.exists_mulVec_eq_zero_iff.mp ⟨z,hn,h⟩)
  have htop := hinj _ h₁
  have hbot := hinj _ h₂
  have hx : x = (1-D) *ᵥ y := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec] at hbot
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,← neg_sub (D *ᵥ y) y]
    exact eq_neg_of_add_eq_zero_left hbot
  have hd : diagonal r *ᵥ x = -(D *ᵥ y) := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec] at htop
    calc
      _ = (diagonal r *ᵥ x - x + y) + (x - y) := by abel
      _ = _ := by rw [htop,zero_add,hx,Matrix.sub_mulVec,Matrix.one_mulVec]; abel
  have hx0 : x = 0 := by
    apply source_diagonal_zero r hr
    rw [hd,dotProduct_neg,Complex.neg_re,hx,source_overlap_orthogonal D hD y,neg_zero]
  have hy0 : y = 0 := by
    rwa [hx0,Matrix.mulVec_zero,zero_add] at htop
  apply hv0
  funext i
  cases i with
  | inl i => exact congrFun hx0 i
  | inr i => exact congrFun hy0 i

theorem source_overlap_relation {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (hu : Regular U) :
    overlap cut U + star (overlap cut U) =
      (2:ℝ) • (star (overlap cut U) * overlap cut U) := by
  obtain ⟨V,hV,_,eq⟩ := overlap_form cut U hu
  rw [eq]
  simp only [star_smul,star_trivial,star_add,star_one,smul_mul_assoc,mul_smul_comm,
    add_mul,mul_add,one_mul,mul_one,hV]
  module

theorem source_overlap_det_ne {N : ℕ+} (cut : Lattice N) (U : GaugeField N) (hu : Regular U)
    (r : Component N → ℂ) (hr : ∀ i, 0 < (r i).re) :
    let C := onSpin (N:=N) chargeConj
    (fromBlocks (C*(diagonal r - 1)) C C (C*(overlap cut U-1))).det ≠ 0 := by
  refine source_kernel_det_ne _ _ ?_ (source_overlap_relation cut U hu) r hr
  have hc := charge_gram (1 : FieldOp N)
  rw [mul_one,star_one,mul_one] at hc
  intro h
  have hd := congrArg Matrix.det hc
  rw [Matrix.det_mul,h,mul_zero,Matrix.det_one] at hd
  exact zero_ne_one hd

end
end Paper.Occupied
