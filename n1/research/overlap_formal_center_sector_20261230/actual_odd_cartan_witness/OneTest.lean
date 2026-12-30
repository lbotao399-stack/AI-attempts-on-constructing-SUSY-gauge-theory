import CartanNullity

/-! One-column determinant tests on the individual finite Cartan lines.
All tests are equivalences or implications. No numerical rank is assumed. -/
set_option autoImplicit false
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]

theorem rank_one_test (D : Op I) (X Y : Matrix I (Fin 1) ℂ)
    (det : (D + X * Yᴴ).det ≠ 0) : Module.finrank ℂ D.mulVecLin.ker ≤ 1 := by
  let K := D.mulVecLin.ker
  let read : K →ₗ[ℂ] (Fin 1 → ℂ) := Yᴴ.mulVecLin.comp K.subtype
  have inj : Function.Injective read := by
    intro u v he
    have hu : D *ᵥ u.val = 0 := u.property
    have hv : D *ᵥ v.val = 0 := v.property
    change Yᴴ *ᵥ u.val = Yᴴ *ᵥ v.val at he
    apply Subtype.ext
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr det))
    rw [Matrix.add_mulVec,Matrix.add_mulVec,hu,hv,← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec,he]
  simpa only [Module.finrank_pi,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective inj

theorem single_test (D : Op I) (i j : I) (det : (D + Matrix.single i j 1).det ≠ 0) :
    Module.finrank ℂ D.mulVecLin.ker ≤ 1 := by
  apply rank_one_test D (Matrix.single i 0 1) (Matrix.single j 0 1)
  rw [Matrix.conjTranspose_single,star_one,Matrix.single_mul_single_same,one_mul]
  exact det

theorem single_lift (D : Op I) (u : I → ℂ) (i j : I)
    (hu : Dᴴ *ᵥ u = 0) (hi : u i ≠ 0)
    (sep : ∀ w : I → ℂ, D *ᵥ w = 0 → w j = 0 → w = 0) :
    (D + Matrix.single i j 1).det ≠ 0 := by
  intro bad
  obtain ⟨w,hw,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
  rw [Matrix.add_mulVec,Matrix.single_mulVec,one_mul] at h
  change D *ᵥ w + Pi.single i (w j) = 0 at h
  have row : star u ᵥ* D = 0 := by
    have eq := Matrix.vecMul_conjTranspose Dᴴ (star u)
    rwa [Matrix.conjTranspose_conjTranspose,star_star,hu,star_zero] at eq
  have read := congrArg (fun y => star u ⬝ᵥ y) h
  rw [dotProduct_add,Matrix.dotProduct_mulVec,row,zero_dotProduct,zero_add,
    dotProduct_single,dotProduct_zero,Pi.star_apply] at read
  have hz : w j = 0 := (mul_eq_zero.mp read).resolve_left (star_ne_zero.mpr hi)
  rw [hz,Pi.single_zero,add_zero] at h
  exact hw (sep w h hz)

theorem kernel_site (D : Op I) (bound : Module.finrank ℂ D.mulVecLin.ker ≤ 1)
    (singular : D.det = 0) :
    ∃ j : I, (∃ v : I → ℂ, D *ᵥ v = 0 ∧ v j ≠ 0) ∧
      ∀ w : I → ℂ, D *ᵥ w = 0 → w j = 0 → w = 0 := by
  obtain ⟨v,hv⟩ := finrank_le_one_iff.mp bound
  obtain ⟨x,hx,dx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr singular
  have vn : v.val ≠ 0 := by
    obtain ⟨c,hc⟩ := hv ⟨x,dx⟩
    have eq : c • v.val = x := congrArg Subtype.val hc
    intro hz
    rw [hz,smul_zero] at eq
    exact hx eq.symm
  obtain ⟨j,hj⟩ := Function.ne_iff.mp vn
  change v.val j ≠ 0 at hj
  refine ⟨j,⟨v.val,v.property,hj⟩,?_⟩
  intro w hw hz
  obtain ⟨c,hc⟩ := hv ⟨w,hw⟩
  have eq : c • v.val = w := congrArg Subtype.val hc
  have hcw := congrFun eq j
  rw [Pi.smul_apply,smul_eq_mul,hz] at hcw
  rw [← eq,(mul_eq_zero.mp hcw).resolve_right hj,zero_smul]

theorem single_iff (D : Op I) :
    Module.finrank ℂ D.mulVecLin.ker ≤ 1 ↔
      D.det ≠ 0 ∨ ∃ i j : I, (D + Matrix.single i j 1).det ≠ 0 := by
  constructor
  · intro bound
    by_cases h : D.det = 0
    · obtain ⟨j,_,sep⟩ := kernel_site D bound h
      have hadj : Dᴴ.det = 0 := by rw [Matrix.det_conjTranspose,h,star_zero]
      obtain ⟨u,hu,e⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hadj
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
      exact Or.inr ⟨i,j,single_lift D u i j e hi sep⟩
    exact Or.inl h
  rintro (h|⟨i,j,h⟩)
  · exact rank_one_test D 0 0 (by simpa using h)
  exact single_test D i j h

theorem rank_one_iff (D : Op I) :
    Module.finrank ℂ D.mulVecLin.ker ≤ 1 ↔
      ∃ X Y : Matrix I (Fin 1) ℂ, (D + X * Yᴴ).det ≠ 0 := by
  constructor
  · intro h
    rcases (single_iff D).mp h with det|⟨i,j,det⟩
    · exact ⟨0,0,by simpa using det⟩
    refine ⟨Matrix.single i 0 1,Matrix.single j 0 1,?_⟩
    rw [Matrix.conjTranspose_single,star_one,Matrix.single_mul_single_same,one_mul]
    exact det
  rintro ⟨X,Y,h⟩
  exact rank_one_test D X Y h

/-- The half-overlap circle law excludes cancellation with a positive
coordinate projector. Its only surviving zero modes vanish at that coordinate. -/
theorem coordinate_kernel (D : Op I) (gw : D + Dᴴ = Dᴴ * D + Dᴴ * D)
    (i : I) (w : I → ℂ) :
    (D + Matrix.single i i 1) *ᵥ w = 0 ↔ D *ᵥ w = 0 ∧ w i = 0 := by
  rw [Matrix.add_mulVec,Matrix.single_mulVec,one_mul]
  change D *ᵥ w + Pi.single i (w i) = 0 ↔ _
  constructor
  · intro h
    have d := eq_neg_of_add_eq_zero_left h
    have g := congrArg (fun A : Op I => star w ⬝ᵥ A *ᵥ w) gw
    simp only [Matrix.add_mulVec,← Matrix.mulVec_mulVec,d,dotProduct_add,
      Matrix.dotProduct_mulVec,Matrix.vecMul_conjTranspose,star_star,star_neg,
      Pi.star_single,neg_dotProduct,dotProduct_neg,dotProduct_single,single_dotProduct,
      Pi.neg_apply,Pi.single_eq_same,Pi.star_apply] at g
    have z : star (w i) * w i = 0 := by linear_combination -g/4
    have hz : w i = 0 := by
      rcases mul_eq_zero.mp z with hz|hz
      · exact star_eq_zero.mp hz
      exact hz
    exact ⟨by rw [d,hz,Pi.single_zero,neg_zero],hz⟩
  rintro ⟨h,k⟩
  rw [h,k,Pi.single_zero,zero_add]

theorem coordinate_iff [Nonempty I] (D : Op I) (gw : D + Dᴴ = Dᴴ * D + Dᴴ * D) :
    Module.finrank ℂ D.mulVecLin.ker ≤ 1 ↔
      ∃ i : I, (D + Matrix.single i i 1).det ≠ 0 := by
  constructor
  · intro bound
    have sep : ∃ i : I, ∀ w : I → ℂ, D *ᵥ w = 0 → w i = 0 → w = 0 := by
      by_cases h : D.det = 0
      · obtain ⟨i,_,s⟩ := kernel_site D bound h
        exact ⟨i,s⟩
      obtain ⟨i⟩ := ‹Nonempty I›
      refine ⟨i,?_⟩
      intro w hw _
      by_contra ne
      exact h (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w,ne,hw⟩)
    obtain ⟨i,h⟩ := sep
    refine ⟨i,?_⟩
    intro bad
    obtain ⟨w,nz,zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr bad
    exact nz ((coordinate_kernel _ gw i w).mp zero |>.elim (h w))
  rintro ⟨i,h⟩
  exact single_test D i i h

theorem line_one_test {N : Side} (φ : Edge (Site N) → ℝ) (c : Slot)
    (X Y : Matrix (LineSite N) (Fin 1) ℂ)
    (h : ((lineFrame φ c).overlap + X * Yᴴ).det ≠ 0) : lineDim φ c ≤ 1 :=
  rank_one_test _ X Y h

theorem line_one_iff {N : Side} (φ : Edge (Site N) → ℝ) (c : Slot) :
    lineDim φ c ≤ 1 ↔ ∃ X Y : Matrix (LineSite N) (Fin 1) ℂ,
      ((lineFrame φ c).overlap + X * Yᴴ).det ≠ 0 :=
  rank_one_iff _

theorem line_coordinate_iff {N : Side} (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60)) (c : Slot) :
    lineDim φ c ≤ 1 ↔ ∃ i : LineSite N,
      ((lineFrame φ c).overlap + Matrix.single i i 1).det ≠ 0 := by
  have h := line_safe φ cap c
  have gw := gw_circle (lineFrame φ c) h
  rw [← frame_normal _ h,Matrix.star_eq_conjTranspose] at gw
  exact coordinate_iff _ gw

/-- On a safe Cartan line the successful perturbation can be a unit
coordinate projector. The search set is the finite spin-site index. -/
theorem line_projector_iff {N : Side} (φ : Edge (Site N) → ℝ)
    (cap : PlaqBound matter (N:=N) (fun e => zrot (φ e)) (1/60)) (c : Slot) :
    lineDim φ c ≤ 1 ↔ ∃ X : Matrix (LineSite N) (Fin 1) ℂ, Xᴴ * X = 1 ∧
      ((lineFrame φ c).overlap + X * Xᴴ).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (line_coordinate_iff φ cap c).mp h
    refine ⟨Matrix.single i 0 1,?_,?_⟩
    · rw [Matrix.conjTranspose_single,star_one,Matrix.single_mul_single_same,one_mul]
      ext a b
      fin_cases a
      fin_cases b
      simp
    rw [Matrix.conjTranspose_single,star_one,Matrix.single_mul_single_same,one_mul]
    exact hi
  rintro ⟨X,_,hx⟩
  exact line_one_test φ c X X hx

#print axioms rank_one_test
#print axioms single_test
#print axioms single_lift
#print axioms kernel_site
#print axioms single_iff
#print axioms rank_one_iff
#print axioms coordinate_kernel
#print axioms coordinate_iff
#print axioms line_one_test
#print axioms line_one_iff
#print axioms line_coordinate_iff
#print axioms line_projector_iff
end Actual1655.EvenFlux
