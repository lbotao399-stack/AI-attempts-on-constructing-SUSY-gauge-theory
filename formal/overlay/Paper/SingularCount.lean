import Paper.HeatLayers

/-! # Normalize the small singular subspace in the Laplacian norm

The compression uses the eigenvectors of D†D. The Gram matrix is
strictly positive on the selected columns, even if D has a kernel. -/

namespace Paper.LowModes
open Matrix YM.CF YM.CF.Lat MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
attribute [local instance] opCStarAlgebra
noncomputable section

section
variable {n : Type} [Fintype n] [DecidableEq n]
variable {k : Type} [Fintype k] [DecidableEq k]

omit [DecidableEq n] in
theorem normalize [Nonempty k] (A : Matrix n k ℂ) (a : Function.Injective A.mulVec) :
    ∃ Z : Matrix k k ℂ, (A*Z)ᴴ*(A*Z) = 1 := by
  let G := Aᴴ*A
  let B := CFC.sqrt G
  have p : G.PosDef := Matrix.PosDef.conjTranspose_mul_self A a
  have e : B^2 = G := CFC.sq_sqrt _ p.posSemidef.nonneg
  have b : IsUnit B := (isUnit_pow_iff (by decide : (2:ℕ) ≠ 0)).mp (e.symm ▸ p.isUnit)
  have g : G = Bᴴ*B := by
    have u : Bᴴ=B := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg G)).star_eq
    rw [u,← pow_two]; exact e.symm
  have i := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp b)
  refine ⟨B⁻¹,?_⟩
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ]
  change (B⁻¹)ᴴ*(G*B⁻¹)=1
  rw [g,Matrix.mul_assoc,i,Matrix.mul_one,← Matrix.conjTranspose_mul,i,Matrix.conjTranspose_one]

theorem gram_factor (U : Matrix n n ℂ) (h : U*Uᴴ=1) {l : n → ℝ} (p : ∀ j, 0 < l j) :
    let B := diagonal (fun j => (Real.sqrt (l j) : ℂ)) * Uᴴ
    (U * diagonal (fun j => (Real.sqrt (l j) : ℂ)⁻¹)) * B = 1 ∧
    Bᴴ*B = U * diagonal (fun j => (l j:ℂ)) * Uᴴ := by
  dsimp only
  have d : (diagonal (fun j => (Real.sqrt (l j) : ℂ)))ᴴ =
      diagonal (fun j => (Real.sqrt (l j) : ℂ)) := by
    rw [diagonal_conjTranspose]
    congr 1
    ext j
    simp
  constructor
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc U,diagonal_mul_diagonal]
    have e : (fun j => (Real.sqrt (l j) : ℂ)⁻¹ * (Real.sqrt (l j) : ℂ)) =
        (fun _ => (1:ℂ)) := by
      funext j
      have := p j
      exact inv_mul_cancel₀ (by positivity)
    rw [e,diagonal_one,Matrix.mul_one,h]
  rw [Matrix.conjTranspose_mul,d,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc U,diagonal_mul_diagonal]
  simp only [← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (p _).le]

theorem count_subspace (U : Matrix n n ℂ) (h : Uᴴ*U=1) (hh : U*Uᴴ=1)
    {l V : n → ℝ} (p : ∀ j, 0 < l j) (q : ∀ i, 0 ≤ V i)
    (heat : ∀ i, ∀ u : ℝ, 0 < u →
      ∑ j, ‖U i j‖^2 * Real.exp (-l j * u) ≤ 9 / (Real.exp 1 * u^2))
    (Y : Matrix n k ℂ) (y : Function.Injective Y.mulVec)
    (b : ∀ z, form' (U * diagonal (fun j => (l j:ℂ)) * Uᴴ) (Y *ᵥ z) ≤
      ∑ i, V i * ‖(Y *ᵥ z) i‖^2) :
    (Fintype.card k:ℝ) ≤ 72 * ∑ i, V i ^ 2 := by
  cases isEmpty_or_nonempty k with
  | inl t => simp only [Fintype.card_eq_zero,Nat.cast_zero]; positivity
  | inr t =>
    let B := diagonal (fun j => (Real.sqrt (l j) : ℂ)) * Uᴴ
    let C := U * diagonal (fun j => (Real.sqrt (l j) : ℂ)⁻¹)
    have i : C*B=1 := (gram_factor U hh p).1
    have a : Function.Injective (B*Y).mulVec := by
      intro u v e
      have j := congrArg (fun r => C *ᵥ r) e
      change C *ᵥ ((B*Y) *ᵥ u) = C *ᵥ ((B*Y) *ᵥ v) at j
      rw [mulVec_mulVec,mulVec_mulVec,← Matrix.mul_assoc,i,Matrix.one_mul] at j
      exact y j
    obtain ⟨Z,z⟩ := normalize (B*Y) a
    let X := B*Y*Z
    refine count U X h z p q heat ?_
    have g (r : k) : 1 ≤ ∑ i, V i * ‖(C * X) i r‖^2 := by
      have w := b (Z.col r)
      have e : Bᴴ*B=U * diagonal (fun j => (l j:ℂ)) * Uᴴ := (gram_factor U hh p).2
      rw [← e,← star_eq_conjTranspose,form_square,mulVec_mulVec] at w
      have s : sq ((B*Y) *ᵥ Z.col r) = 1 := by
        rw [sq_eq]
        change ((Xᴴ*X) r r).re = 1
        change Xᴴ*X=1 at z
        simp [z]
      have r₁ : C*X=Y*Z := by
        unfold X
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,i,Matrix.one_mul]
      rw [s] at w
      rw [r₁]
      exact w
    change (Fintype.card k:ℝ) ≤ ∑ i, V i * ∑ r, ‖(C*X) i r‖^2
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] using
      (Finset.sum_le_sum (s:=Finset.univ) fun r _ => g r)

theorem form_diagonal (r : n → ℝ) (v : n → ℂ) :
    form' (diagonal (fun i => (r i:ℂ))) v = ∑ i, r i * ‖v i‖^2 := by
  rw [form',dotProduct,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal,Pi.star_apply,mul_left_comm,← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply,Complex.mul_re]

omit [DecidableEq n] [DecidableEq k] in
theorem compress (Y : Matrix n k ℂ) (A : Op n) (v : k → ℂ) :
    form' A (Y *ᵥ v) = form' (Yᴴ * A * Y) v := by
  rw [form',form',Matrix.star_mulVec,← dotProduct_mulVec,mulVec_mulVec,mulVec_mulVec]

theorem embed (Z : Matrix n n ℂ) (h : Zᴴ*Z = 1) (d : n → ℝ) (s : ℝ)
    (D : Op n) (a : star D*D=Z * diagonal (fun i => (d i:ℂ))*Zᴴ) :
    let Y := Z.submatrix id (Subtype.val : {i // d i ≤ s^2} → n)
    Function.Injective Y.mulVec ∧ ∀ v, form' (star D*D) (Y *ᵥ v) ≤ s^2 * sq (Y *ᵥ v) := by
  let r := (Subtype.val : {i // d i ≤ s^2} → n)
  let Y := Z.submatrix id r
  have u : Yᴴ * Y=1 := by
    unfold Y
    rw [conjTranspose_submatrix,← Matrix.submatrix_mul Zᴴ Z r id r Function.bijective_id,h]
    exact Matrix.submatrix_one r Subtype.val_injective
  have b : Yᴴ * (star D*D) * Y=diagonal (fun i => (d (r i):ℂ)) := by
    have g : Yᴴ * (star D*D) * Y=(Zᴴ*(star D*D)*Z).submatrix r r := by
      rw [Matrix.submatrix_mul _ Z r id r Function.bijective_id,
        Matrix.submatrix_mul Zᴴ _ r id id Function.bijective_id]
      unfold Y
      rw [conjTranspose_submatrix]
      rfl
    rw [g,a,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.one_mul,Matrix.mul_assoc,h,Matrix.mul_one]
    ext i j
    by_cases e : i=j
    · simp [e]
    simp [e,show r i ≠ r j from fun t => e (Subtype.ext t)]
  refine ⟨fun x y e => ?_,fun v => ?_⟩
  · have g := congrArg (fun z => Yᴴ *ᵥ z) e
    change Yᴴ *ᵥ (Y *ᵥ x) = Yᴴ *ᵥ (Y *ᵥ y) at g
    rwa [mulVec_mulVec,mulVec_mulVec,u,one_mulVec,one_mulVec] at g
  · change form' _ (Y *ᵥ v) ≤ s^2 * sq (Y *ᵥ v)
    rw [compress,b,form_diagonal,← form_one,compress,Matrix.mul_one,u,form_one,sq,Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right i.property (sq_nonneg _)
end

section
variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]

omit [Nonempty n] in
/-- Count the eigenvalues of the positive square with multiplicity.
The diagonal heat bound depends on the dimension, not the gauge field. -/
theorem small_singular_values (D W : Op n) (R : n → ℝ) {δ : ℝ} (pos : 0 < δ)
    (q : ∀ i, 0 ≤ R i)
    (a : W ≤ (15:ℝ) • (star D*D) + (2:ℝ) • diagonal (fun i => (R i:ℂ)))
    (U : UNI n) (l : n → ℝ) (p : ∀ j, 0 < l j) (w : W + δ • (1:Op n) = spectral U l)
    (heat : ∀ i, ∀ u : ℝ, 0 < u →
      ∑ j, ‖U.val i j‖^2 * Real.exp (-l j * u) ≤ 9 / (Real.exp 1 * u^2))
    (Z : UNI n) (d : n → ℝ) (z : star D*D=spectral Z d) (s : ℝ) :
    (Fintype.card {i // d i ≤ s^2} : ℝ) ≤ 72 * ∑ i, (15*s^2+δ+2*R i)^2 := by
  let V := fun i => 15*s^2+δ+2*R i
  have r (i) : 0 ≤ V i := by unfold V; have := q i; positivity
  obtain ⟨x,y⟩ := embed Z.val Z.property.1 d s D z
  let Y := Z.val.submatrix id (Subtype.val : {i // d i ≤ s^2} → n)
  refine count_subspace U.val U.property.1 U.property.2 p r heat Y x ?_
  intro v
  change form' (spectral U l) (Y *ᵥ v) ≤ _
  have g : form' (star D*D) (Y *ᵥ v) ≤ s^2 * sq (Y *ᵥ v) := y v
  have b := form_mono a (Y *ᵥ v)
  rw [form'_add,form_smul,form_smul,form_diagonal] at b
  rw [← w,form'_add,form_smul,form_one]
  simp_rw [add_mul,Finset.sum_add_distrib,mul_assoc,← Finset.mul_sum]
  unfold sq at *
  linarith only [g,b]
end

end
end Paper.LowModes
