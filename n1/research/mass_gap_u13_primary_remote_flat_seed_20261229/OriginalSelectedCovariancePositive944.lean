import XuGap.OriginalSelectedCovarianceRestore944

/-! Actual symmetrized selected covariance lower/upper from its
reference inverse and the same finite row/column error budget.
No independent diagonal covariance or volume factor. -/
namespace XuGap
open Matrix
open scoped Matrix BigOperators
noncomputable section
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem originalRealRowColForm944 (D:Matrix ι ι ℝ) (e:ℝ)
    (hr:∀ i,∑ j,|D i j|≤e) (hc:∀ j,∑ i,|D i j|≤e)
    (z:ι→ℝ) :
    |star z ⬝ᵥ (D*ᵥ z)|≤e*(∑ i,(z i)^2):=by
  have hpoint (i j:ι):|z i*D i j*z j|≤ |D i j| *((z i)^2+(z j)^2)/2 := by
    rw [abs_mul,abs_mul]
    have h: |z i| *|z j|≤((z i)^2+(z j)^2)/2:=by
      nlinarith [sq_nonneg (|z i|-|z j|),sq_abs (z i),sq_abs (z j)]
    have b:=mul_le_mul_of_nonneg_left h (abs_nonneg (D i j))
    nlinarith only [b]
  simp only [Pi.star_apply,star_trivial,dotProduct,Matrix.mulVec,Finset.mul_sum,←mul_assoc]
  calc
    _≤∑ i,∑ j,|z i*D i j*z j|:=by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun i _=>Finset.abs_sum_le_sum_abs _ _
    _≤∑ i,∑ j,|D i j| *((z i)^2+(z j)^2)/2:=
      Finset.sum_le_sum (fun i _=>Finset.sum_le_sum fun j _=>hpoint i j)
    _=((∑ i, (z i)^2*(∑ j,|D i j|))+(∑ j, (z j)^2*(∑ i,|D i j|)))/2:=by
      simp_rw [←Finset.sum_div]
      congr 1
      simp_rw [mul_add,Finset.sum_add_distrib]
      congr 1
      · simp_rw [←Finset.sum_mul,mul_comm]
      · rw [Finset.sum_comm]
        simp_rw [←Finset.sum_mul,mul_comm]
    _≤_:=by
      have a: (∑ i,(z i)^2*∑ j,|D i j|)≤∑ i,(z i)^2*e:=
        Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
      have b: (∑ j,(z j)^2*∑ i,|D i j|)≤∑ j,(z j)^2*e:=
        Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_left (hc j) (sq_nonneg _)
      rw [←Finset.sum_mul] at a b
      rw [←Finset.mul_sum,mul_comm e]
      linarith only [a,b]

theorem originalSelectedCovariancePositive944 (A R:Matrix ι ι ℝ) (hA:A.PosDef)
    {k K:ℝ} (hk:0<k)
    (hlo:(A⁻¹-k • (1:Matrix ι ι ℝ)).PosSemidef)
    (hhi:(K • (1:Matrix ι ι ℝ)-A⁻¹).PosSemidef)
    (hr:∀ i,∑ j,|((1/2:ℝ) • (R+Rᴴ)-A⁻¹) i j|≤k/2)
    (hc:∀ j,∑ i,|((1/2:ℝ) • (R+Rᴴ)-A⁻¹) i j|≤k/2) :
    let C:=(1/2:ℝ) • (R+Rᴴ)
    C.PosDef ∧ (C-(k/2) • (1:Matrix ι ι ℝ)).PosSemidef ∧
    ((K+k/2) • (1:Matrix ι ι ℝ)-C).PosSemidef := by
  intro C
  let D:=C-A⁻¹
  have hC:C.IsHermitian:=by
    unfold C Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,add_comm]
  have hD:D.IsHermitian:=hC.sub hA.inv.1
  have hI:((k/2) • (1:Matrix ι ι ℝ)).IsHermitian:=by
    unfold Matrix.IsHermitian
    simp [Matrix.conjTranspose_smul]
  have hErrL:((k/2) • (1:Matrix ι ι ℝ)+D).PosSemidef:=by
    constructor
    · exact hI.add hD
    · intro z
      have hh:=abs_le.mp (originalRealRowColForm944 D (k/2) hr hc z)
      rw [Matrix.add_mulVec,dotProduct_add,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,
          dotProduct_smul,smul_eq_mul]
      simp only [dotProduct,Pi.star_apply,star_trivial,←sq] at hh ⊢
      linarith only [hh.1]
  have hErrH:((k/2) • (1:Matrix ι ι ℝ)-D).PosSemidef:=by
    constructor
    · exact hI.sub hD
    · intro z
      have hh:=abs_le.mp (originalRealRowColForm944 D (k/2) hr hc z)
      rw [Matrix.sub_mulVec,dotProduct_sub,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,
          dotProduct_smul,smul_eq_mul]
      simp only [dotProduct,Pi.star_apply,star_trivial,←sq] at hh ⊢
      linarith only [hh.2]
  have lo:(C-(k/2) • (1:Matrix ι ι ℝ)).PosSemidef:=by
    have hh:=hlo.add hErrL
    have eq:A⁻¹-k • (1:Matrix ι ι ℝ)+((k/2) • (1:Matrix ι ι ℝ)+D)=C-(k/2)•1:=by dsimp [D]; module
    rwa [eq] at hh
  have hi:((K+k/2) • (1:Matrix ι ι ℝ)-C).PosSemidef:=by
    have hh:=hhi.add hErrH
    have eq:K • (1:Matrix ι ι ℝ)-A⁻¹+((k/2) • (1:Matrix ι ι ℝ)-D)=(K+k/2)•1-C:=by dsimp [D]; module
    rwa [eq] at hh
  have hp:( (k/2) • (1:Matrix ι ι ℝ)).PosDef:=by
    rw [←diagonal_one,←diagonal_smul]
    exact posDef_diagonal_iff.mpr (fun _=>by simpa using (show 0<k/2 from by positivity))
  have hpC:=hp.add_posSemidef lo
  rw [add_sub_cancel] at hpC
  exact ⟨hpC,lo,hi⟩

#print axioms originalRealRowColForm944
#print axioms originalSelectedCovariancePositive944
end
end XuGap
