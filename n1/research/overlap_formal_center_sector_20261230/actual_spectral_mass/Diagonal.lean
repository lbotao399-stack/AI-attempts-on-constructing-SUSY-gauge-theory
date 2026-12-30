import Coefficients

/-! Simultaneous Hermitian eigenbases and multiplicities for a normal matrix. -/
set_option autoImplicit false
set_option maxRecDepth 4500
noncomputable section
open YM.CF Module.End
open scoped Matrix
namespace Actual1655.Spectral

/-- Resolve the second Hermitian operator on each eigenspace of the first.
This preserves the full dimensions of repeated eigenvalues. -/
theorem commuting_basis {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [Fintype I] (dim : Module.finrank ℂ E = Fintype.card I)
    (A B : Module.End ℂ E) (a : A.IsSymmetric) (b : B.IsSymmetric) (comm : Commute A B) :
    ∃ (u : OrthonormalBasis I ℂ E) (x y : I → ℂ),
      ∀ j, A (u j) = x j • u j ∧ B (u j) = y j • u j := by
  classical
  let S (r : A.Eigenvalues) := eigenspace A r.val
  have inv (r : A.Eigenvalues) : ∀ v ∈ S r, B v ∈ S r := by
    intro v hv
    apply mem_eigenspace_iff.mpr
    change (A * B) v = _
    rw [comm.eq, Module.End.mul_apply,mem_eigenspace_iff.mp hv,map_smul]
  have h (r : A.Eigenvalues) := b.restrict_invariant (inv r)
  let J (r : A.Eigenvalues) := Fin (Module.finrank ℂ (S r))
  let v (r : A.Eigenvalues) : OrthonormalBasis (J r) ℂ (S r) := (h r).eigenvectorBasis rfl
  let u := a.direct_sum_isInternal.collectedOrthonormalBasis a.orthogonalFamily_eigenspaces' v
  let e : (Σ r, J r) ≃ I :=
    Fintype.equivOfCardEq ((Module.finrank_eq_card_basis u.toBasis).symm.trans dim)
  let y (q : Σ r, J r) := ((h q.1).eigenvalues rfl q.2 : ℂ)
  refine ⟨u.reindex e, fun j => (e.symm j).1.val, y ∘ e.symm, fun j => ?_⟩
  rw [OrthonormalBasis.reindex_apply]
  have vec (q : Σ r, J r) : u q = (v q.1 q.2 : E) := by
    simp [u,DirectSum.IsInternal.collectedOrthonormalBasis]
  rw [vec]
  refine ⟨mem_eigenspace_iff.mp (v _ _).property, ?_⟩
  exact congrArg (fun w : S (e.symm j).1 => w.val)
    ((h (e.symm j).1).apply_eigenvectorBasis rfl (e.symm j).2)

variable {I : Type} [DecidableEq I] [Fintype I]

theorem normal_parts (D : Op I) (hn : star D * D = D * star D) :
    ∃ A B : Op I, A.IsHermitian ∧ B.IsHermitian ∧ Commute A B ∧
      D = (1/2 : ℂ) • (A + Complex.I • B) := by
  refine ⟨D + star D, Complex.I • (star D - D), ?_, ?_, ?_, ?_⟩
  · rw [Matrix.isHermitian_iff_isSelfAdjoint,isSelfAdjoint_iff,star_add,star_star,add_comm]
  · rw [Matrix.isHermitian_iff_isSelfAdjoint,isSelfAdjoint_iff,star_smul,star_sub,star_star,
        show star Complex.I = -Complex.I from Complex.conj_I, neg_smul, ← smul_neg,neg_sub]
  · rw [Commute,SemiconjBy,Matrix.mul_smul,Matrix.smul_mul]
    congr 1
    simp only [mul_add,add_mul,mul_sub,sub_mul,hn]
    abel
  · rw [smul_smul,Complex.I_mul_I,neg_one_smul,neg_sub,add_add_sub_cancel,
        ← two_smul ℂ D,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul]

theorem normal_basis (D : Op I) (hn : star D * D = D * star D) :
    ∃ (u : OrthonormalBasis I ℂ (EuclideanSpace ℂ I)) (z : I → ℂ),
      ∀ j, D *ᵥ (u j).ofLp = z j • (u j).ofLp := by
  obtain ⟨A,B,a,b,c,rfl⟩ := normal_parts D hn
  have h : Commute A.toEuclideanLin B.toEuclideanLin := c.map (Matrix.toLpLinAlgEquiv 2)
  obtain ⟨u,x,y,he⟩ := commuting_basis (I:=I) finrank_euclideanSpace _ _
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr a)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr b) h
  refine ⟨u,fun j => (1/2 : ℂ) * (x j + Complex.I * y j),fun j => ?_⟩
  have rep := congrArg (fun v : EuclideanSpace ℂ I => v.ofLp) (he j).1
  have imp := congrArg (fun v : EuclideanSpace ℂ I => v.ofLp) (he j).2
  change A *ᵥ (u j).ofLp = x j • (u j).ofLp at rep
  change B *ᵥ (u j).ofLp = y j • (u j).ofLp at imp
  rw [Matrix.smul_mulVec,Matrix.add_mulVec,Matrix.smul_mulVec,rep,imp,
      ← mul_smul,← add_smul,← mul_smul]

theorem normal_diag [Nonempty I] (D : Op I) (hn : star D * D = D * star D) :
    ∃ (V : UNI I) (z : I → ℂ), D = V.val * Matrix.diagonal z * star V.val := by
  obtain ⟨u,z,he⟩ := normal_basis D hn
  let std := EuclideanSpace.basisFun I ℂ
  let V : UNI I := ⟨std.toBasis.toMatrix u, std.toMatrix_orthonormalBasis_mem_unitary u⟩
  have col (j : I) : V.val.col j = (u j).ofLp := rfl
  have mat : D * V.val = V.val * Matrix.diagonal z := by
    ext i j
    rw [Matrix.mul_diagonal]
    change (D *ᵥ V.val.col j) i = _
    rw [col,he,Pi.smul_apply,smul_eq_mul,mul_comm]
    rfl
  exact ⟨V,z,by rw [← mat,mul_assoc,V.property.2,mul_one]⟩

/-- Multiplicity in any such diagonalization equals the geometric multiplicity,
including eigenvalue zero and values outside the spectrum. -/
theorem normal_diag_count (D : Op I) (V : UNI I) (z : I → ℂ)
    (diag : D = V.val * Matrix.diagonal z * star V.val) (t : ℂ) :
    Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin (D - t • 1))) =
      (Finset.univ.filter (fun i => z i = t)).card := by
  let w := fun i => z i - t
  have shift : D - t • 1 = V.val * Matrix.diagonal w * star V.val := by
    unfold w
    rw [diag,← Matrix.diagonal_sub z (fun _ => t),← Matrix.smul_one_eq_diagonal,
        mul_sub,sub_mul,Matrix.mul_smul,mul_one,Matrix.smul_mul,V.property.2]
  have hu : IsUnit V.val.det := (Matrix.isUnit_iff_isUnit_det _).mp Unitary.isUnit_coe
  have hv : IsUnit (star V.val).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (Unitary.isUnit_coe (U:=star V))
  have rk : (D - t • 1).rank = (Finset.univ.filter (fun i => ¬ z i = t)).card := by
    rw [shift, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hv,
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu,Matrix.rank_diagonal]
    simp [w,sub_ne_zero,Fintype.card_subtype]
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (D - t • 1))
  rw [← Matrix.rank,rk,Module.finrank_pi] at h
  have ht := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun i => z i = t)
  rw [Finset.card_univ] at ht
  omega

#print axioms commuting_basis
#print axioms normal_parts
#print axioms normal_basis
#print axioms normal_diag
#print axioms normal_diag_count
end Actual1655.Spectral
