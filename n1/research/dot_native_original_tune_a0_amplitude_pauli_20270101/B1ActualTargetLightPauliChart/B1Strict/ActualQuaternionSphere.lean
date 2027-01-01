import ActualOldNativePauliArchiveCFCMinimal432
import ActualOldNativePauliTargetLight432

/-! Exact quaternion chart of the same B1PaperLite.SU2 in the owner's Pauli
basis. q=(a,b1,b2,b3) corresponds to aI+i b·sigma, so the sign of the
off-diagonal real coordinate is not silently changed. -/
namespace Step17Source.Occupied.HardTwo
open scoped B1PaperLite
noncomputable section
open Classical Matrix Complex MeasureTheory
open scoped Matrix BigOperators Matrix.Norms.L2Operator Real
attribute [local instance] YM.CF.opCStarAlgebra

abbrev E4 := EuclideanSpace ℝ (Fin 4)

def qCoord (A : Mat2) : E4 := WithLp.toLp 2
  ![(A 0 0).re,(A 0 1).im,(A 0 1).re,(A 0 0).im]

def qMatrix (x : E4) : Mat2 :=
  !![(x 0:ℂ)+Complex.I*(x 3:ℂ), (x 2:ℂ)+Complex.I*(x 1:ℂ);
    -(x 2:ℂ)+Complex.I*(x 1:ℂ), (x 0:ℂ)-Complex.I*(x 3:ℂ)]

theorem e4_norm_sq (x : E4) : ‖x‖^2=x 0^2+x 1^2+x 2^2+x 3^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_four,Real.norm_eq_abs,sq_abs]

theorem qMatrix_det (x : E4) : Matrix.det (qMatrix x)=((‖x‖^2:ℝ):ℂ) := by
  rw [Matrix.det_fin_two,e4_norm_sq]
  apply Complex.ext <;>
    simp [qMatrix,pow_two,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im] <;> ring

theorem qMatrix_mul_star (x : E4) :
    qMatrix x*star (qMatrix x)=((‖x‖^2:ℝ):ℂ) • (1:Mat2) := by
  rw [e4_norm_sq]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qMatrix,pow_two,Matrix.mul_apply,Matrix.star_apply,Fin.sum_univ_two,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im] <;> ring

theorem qCoord_qMatrix (x : E4) : qCoord (qMatrix x)=x := by
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [qCoord,qMatrix,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]

/-- Determinant one and unitary simultaneously fix the lower row from
the upper row, with the exact signs of the SU(2) quaternion chart. -/
theorem su2_adjugate_star (g : B1PaperLite.SU2) : Matrix.adjugate g.val=star g.val := by
  have hunit : g.val*star g.val=1 := Matrix.mem_unitaryGroup_iff.mp (B1PaperLite.unitary_su g)
  have hdet : Matrix.det g.val=1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  calc
    _ = Matrix.adjugate g.val*(g.val*star g.val) := by rw [hunit,mul_one]
    _ = (Matrix.adjugate g.val*g.val)*star g.val := by rw [mul_assoc]
    _ = _ := by rw [Matrix.adjugate_mul,hdet,one_smul,one_mul]

theorem su2_lower_right (g : B1PaperLite.SU2) : g.val 1 1=star (g.val 0 0) := by
  have e := congrArg (fun A : Mat2=>A 0 0) (su2_adjugate_star g)
  simpa [Matrix.adjugate_fin_two,Matrix.star_apply] using e

theorem su2_lower_left (g : B1PaperLite.SU2) : g.val 1 0= - star (g.val 0 1) := by
  have e := congrArg (fun A : Mat2=>A 1 0) (su2_adjugate_star g)
  have h : -(g.val 1 0)=star (g.val 0 1) := by simpa [Matrix.adjugate_fin_two,Matrix.star_apply] using e
  linear_combination -h

theorem qMatrix_qCoord (g : B1PaperLite.SU2) : qMatrix (qCoord g.val)=g.val := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qCoord,qMatrix,su2_lower_right,su2_lower_left,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im]

theorem qCoord_norm (g : B1PaperLite.SU2) : ‖qCoord g.val‖=1 := by
  have h := qMatrix_det (qCoord g.val)
  rw [qMatrix_qCoord,(Matrix.mem_specialUnitaryGroup_iff.mp g.property).2] at h
  have he : ‖qCoord g.val‖^2=1 := by exact_mod_cast h.symm
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using he)

/-- Actual ambient quaternion matrix is closed under multiplication,
checked in real coordinates before taking Haar/sphere measures. -/
theorem qMatrix_mul_qCoord (x y : E4) :
    qMatrix (qCoord (qMatrix x*qMatrix y))=qMatrix x*qMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qCoord,qMatrix,Matrix.mul_apply,Fin.sum_univ_two,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im] <;> ring

theorem qCoord_add (A B : Mat2) : qCoord (A+B)=qCoord A+qCoord B := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [qCoord,Complex.add_re,Complex.add_im]

theorem qCoord_smul (t : ℝ) (A : Mat2) : qCoord (t • A)=t • qCoord A := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [qCoord,Complex.real_smul,Complex.mul_re,Complex.mul_im]

theorem qMatrix_add (x y : E4) : qMatrix (x+y)=qMatrix x+qMatrix y := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qMatrix,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im] <;> ring

theorem qMatrix_smul (t : ℝ) (x : E4) : qMatrix (t • x)=t • qMatrix x := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [qMatrix,Complex.real_smul,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im]

def qLeft (g : B1PaperLite.SU2) : E4→ₗ[ℝ] E4 where
  toFun x := qCoord (g.val*qMatrix x)
  map_add' x y := by rw [qMatrix_add,Matrix.mul_add,qCoord_add]
  map_smul' t x := by rw [qMatrix_smul,mul_smul_comm,qCoord_smul]; rfl

theorem qLeft_mat (g : B1PaperLite.SU2) (x : E4) :
    qMatrix (qLeft g x)=g.val*qMatrix x := by
  change qMatrix (qCoord (g.val*qMatrix x))=_
  rw [←qMatrix_qCoord g]
  exact qMatrix_mul_qCoord _ _

theorem qLeft_norm (g : B1PaperLite.SU2) (x : E4) : ‖qLeft g x‖=‖x‖ := by
  have h := qMatrix_mul_star (qLeft g x)
  rw [qLeft_mat,star_mul] at h
  have hprod : g.val*qMatrix x*(star (qMatrix x)*star g.val)=
      ((‖x‖^2:ℝ):ℂ) • (1:Mat2) := by
    calc
      _ = g.val*(qMatrix x*star (qMatrix x))*star g.val := by simp only [mul_assoc]
      _ = _ := by
        rw [qMatrix_mul_star,mul_smul_comm,smul_mul_assoc,mul_one,
          Matrix.mem_unitaryGroup_iff.mp (B1PaperLite.unitary_su g)]
  rw [hprod] at h
  have e := congrArg (fun A : Mat2=>A 0 0) h
  have he : ‖x‖^2=‖qLeft g x‖^2 := by
    exact_mod_cast (show ((‖x‖^2:ℝ):ℂ)=((‖qLeft g x‖^2:ℝ):ℂ) by simpa using e)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he.symm

def qLeftLI (g : B1PaperLite.SU2) : E4→ₗᵢ[ℝ] E4 := ⟨qLeft g,qLeft_norm g⟩

def qLeftIso (g : B1PaperLite.SU2) : E4≃ₗᵢ[ℝ] E4 where
  toLinearEquiv := LinearEquiv.ofInjectiveEndo (qLeft g) (qLeftLI g).injective
  norm_map' := qLeft_norm g

end
end Step17Source.Occupied.HardTwo
