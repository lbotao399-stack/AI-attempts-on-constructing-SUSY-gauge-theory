import ActualRelativeSupportedIntegral
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected

/-! Principal logarithm on the actual fundamental SU(2) link, with the
determinant-one / traceless part checked (not a generic U(2) log).
The local CFC donor is pinned Mathlib, not a new axiom. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Classical Matrix Complex MeasureTheory Unitary NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator Real
attribute [local instance] YM.CF.opCStarAlgebra
set_option maxHeartbeats 1000000

abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ
def fundamentalUnitary (g : Paper.SU2) : unitary Mat2 :=
  ⟨g.val,Paper.unitary_su g⟩

def principalHermitian (g : Paper.SU2) : selfAdjoint Mat2 :=
  Unitary.argSelfAdjoint (fundamentalUnitary g)

def principalLog (g : Paper.SU2) : Mat2 :=
  Complex.I • ((principalHermitian g : selfAdjoint Mat2) : Mat2)

theorem principalHermitian_norm (g : Paper.SU2) (h : Paper.size g<2) :
    ‖principalHermitian g‖=Real.arccos (1-(Paper.size g)^2/2) :=
  Unitary.norm_argSelfAdjoint (u:=fundamentalUnitary g) h

theorem principalHermitian_small (g : Paper.SU2) (h : Paper.size g<1) :
    ‖principalHermitian g‖<Real.pi/2 := by
  rw [principalHermitian_norm g (h.trans (by norm_num))]
  apply Real.arccos_lt_pi_div_two.mpr
  have hn : 0≤Paper.size g := su2_size_nonneg g
  nlinarith

theorem principalLog_exp (g : Paper.SU2) (h : Paper.size g<2) :
    NormedSpace.exp (principalLog g)=g.val := by
  have he := expUnitary_argSelfAdjoint (u:=fundamentalUnitary g) h
  exact congrArg Subtype.val he

theorem principalLog_skew (g : Paper.SU2) :
    star (principalLog g)=-(principalLog g) := by
  unfold principalLog
  rw [star_smul, (principalHermitian g).property.star_eq]
  norm_num

/-- Specialized exact diagonal exponential identity via the same
continuous matrix diagonal embedding, avoiding a blanket matrix-exp
library rebuild. -/
theorem exp_diag_two (v : Fin 2→ℂ) :
    NormedSpace.exp (Matrix.diagonal v)=Matrix.diagonal (fun j=>Complex.exp (v j)) := by
  let D : (Fin 2→ℂ) →+* Mat2 := Matrix.diagonalRingHom (Fin 2) ℂ
  have hc : Continuous D := by
    change Continuous (Matrix.diagonal : (Fin 2→ℂ)→Mat2)
    apply continuous_matrix
    intro i j
    by_cases h:i=j
    · subst j; simpa [Matrix.diagonal_apply] using (continuous_apply i : Continuous fun v : Fin 2→ℂ=>v i)
    · simpa [Matrix.diagonal_apply,h] using (continuous_const : Continuous fun _ : Fin 2→ℂ=>(0:ℂ))
  have hmap := NormedSpace.map_exp D hc v
  change Matrix.diagonal (NormedSpace.exp v)=NormedSpace.exp (Matrix.diagonal v) at hmap
  rw [←hmap]
  congr 1
  funext j
  rw [Pi.coe_exp,←Complex.exp_eq_exp_ℂ]

/-- Determinant-one forces the two small real eigen-angles of the
principal Hermitian logarithm to add to zero. This uses the exact
determinant of the diagonal exponential, not an unproved general
matrix det(exp)=exp(trace) lemma. -/
theorem principalHermitian_traceless (g : Paper.SU2) (h : Paper.size g<1) :
    Matrix.trace ((principalHermitian g : selfAdjoint Mat2) : Mat2)=0 := by
  letI : NormedAlgebra ℚ Mat2 := NormedAlgebra.restrictScalars ℚ ℂ Mat2
  let A : Mat2 := principalHermitian g
  have hA : A.IsHermitian := (principalHermitian g).property
  let Q := hA.eigenvectorUnitary
  let D : Mat2 := Matrix.diagonal (fun i=>(hA.eigenvalues i:ℂ))
  let f := Unitary.conjStarAlgAut ℂ Mat2 Q
  have heig : A=f D := hA.spectral_theorem
  have hsm : Complex.I • A=f (Complex.I • D) := by
    rw [heig,map_smul]
  have hfcont : Continuous f := by
    change Continuous (fun M : Mat2=>Q.val*M*(star Q : unitary Mat2).val)
    exact (continuous_const.mul continuous_id).mul continuous_const
  have hdiag : Complex.I • D=Matrix.diagonal (fun i=>Complex.I*(hA.eigenvalues i:ℂ)) := by
    unfold D
    rw [←Matrix.diagonal_smul]
    rfl
  have hexp : g.val =
    f (Matrix.diagonal (fun i=>Complex.exp (Complex.I*(hA.eigenvalues i:ℂ)))) := by
    calc
      g.val=NormedSpace.exp (Complex.I • A) := (principalLog_exp g (h.trans (by norm_num))).symm
      _=NormedSpace.exp (f (Complex.I • D)) := by rw [hsm]
      _=f (NormedSpace.exp (Complex.I • D)) := (NormedSpace.map_exp f hfcont _).symm
      _=_ := by rw [hdiag,exp_diag_two]
  have hdet : Matrix.det g.val=1 := (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2
  have hq : (star Q : unitary Mat2).val*Q.val=1 := Unitary.coe_star_mul_self Q
  have hdQ : Matrix.det (star Q : unitary Mat2).val * Matrix.det Q.val=1 := by
    rw [←Matrix.det_mul,hq,Matrix.det_one]
  have hprod : (Complex.exp (Complex.I*(hA.eigenvalues 0:ℂ)))*
      (Complex.exp (Complex.I*(hA.eigenvalues 1:ℂ)))=1 := by
    rw [hexp] at hdet
    change Matrix.det (Q.val*Matrix.diagonal
        (fun i=>Complex.exp (Complex.I*(hA.eigenvalues i:ℂ)))*(star Q : unitary Mat2).val)=1 at hdet
    rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Fin.prod_univ_two] at hdet
    calc
      _ = (Matrix.det (star Q : unitary Mat2).val * Matrix.det Q.val) *
          (Complex.exp (Complex.I*(hA.eigenvalues 0:ℂ)) * Complex.exp (Complex.I*(hA.eigenvalues 1:ℂ))) := by rw [hdQ,one_mul]
      _ = _ := by linear_combination hdet
  have hsumexp : Complex.exp (Complex.I*((hA.eigenvalues 0+hA.eigenvalues 1:ℝ):ℂ))=1 := by
    rw [Complex.ofReal_add,mul_add,Complex.exp_add,hprod]
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp hsumexp
  have hreal : hA.eigenvalues 0+hA.eigenvalues 1=(n:ℝ)*(2*Real.pi) := by
    have e := congrArg Complex.im hn
    simpa [Complex.mul_im,Complex.mul_re] using e
  have hsmall : ‖A‖<Real.pi/2 := principalHermitian_small g h
  have hAngle (i : Fin 2) : |hA.eigenvalues i|<Real.pi/2 := by
    rw [←Real.norm_eq_abs]
    exact (spectrum.norm_le_norm_of_mem (hA.eigenvalues_mem_spectrum_real i)).trans_lt hsmall
  have hAngle0 := abs_lt.mp (hAngle 0)
  have hAngle1 := abs_lt.mp (hAngle 1)
  have hn0 : n=0 := by
    by_contra hn0
    rcases lt_or_gt_of_ne hn0 with hk | hk
    · have hk' : (n:ℝ)≤-1 := by exact_mod_cast (show n≤-1 by omega)
      nlinarith [Real.pi_pos,mul_nonneg (show 0≤-1-(n:ℝ) by linarith) Real.pi_pos.le]
    · have hk' : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
      nlinarith [Real.pi_pos,mul_nonneg (show 0≤(n:ℝ)-1 by linarith) Real.pi_pos.le]
  have hz : hA.eigenvalues 0+hA.eigenvalues 1=0 := by rw [hreal,hn0]; simp
  change Matrix.trace A=0
  rw [hA.trace_eq_sum_eigenvalues,Fin.sum_univ_two]
  change (hA.eigenvalues 0:ℂ)+(hA.eigenvalues 1:ℂ)=0
  rw [←Complex.ofReal_add,hz,Complex.ofReal_zero]

theorem principalLog_traceless (g : Paper.SU2) (h : Paper.size g<1) :
    Matrix.trace (principalLog g)=0 := by
  unfold principalLog
  rw [Matrix.trace_smul,principalHermitian_traceless g h,smul_zero]

/-- Exact unique principal selfadjoint inverse on the chosen small chart. -/
theorem principalHermitian_unique (g : Paper.SU2) {X : selfAdjoint Mat2}
    (hX : ‖X‖<Real.pi) (hExp : selfAdjoint.expUnitary X=fundamentalUnitary g) :
    X=principalHermitian g := by
  rw [←argSelfAdjoint_expUnitary hX,hExp]
  rfl

variable (N : ℕ+)

/-- The actual supported field therefore admits a unique genuine SU(2)
principal Lie logarithm on EACH free link, uniformly small. The
anti-Hermitian/traceless Lie-algebra condition is exact. -/
theorem actual_supported_principalLog (Y : FreeField N) (hY : Y∈actualRelativeCap N)
    (e : FreeIndex N) :
    (star (principalLog (Y e))=-(principalLog (Y e))) ∧
    Matrix.trace (principalLog (Y e))=0 ∧
    ‖principalHermitian (Y e)‖<Real.pi/2 ∧
    NormedSpace.exp (principalLog (Y e))=(Y e).val := by
  have h : Paper.size (Y e)<1 := actual_relative_strict_unit N Y hY e
  exact ⟨principalLog_skew _,principalLog_traceless _ h,principalHermitian_small _ h,
    principalLog_exp _ (h.trans (by norm_num))⟩

theorem actual_supported_relative_exp (V : Paper.GaugeField N) (Y : FreeField N)
    (hY : Y∈actualRelativeCap N) (e : FreeIndex N) :
    (relativeSlice N V Y e.val.val).val=
      (replicaFree N V e).val*NormedSpace.exp (principalLog (Y e)) := by
  rw [relativeSlice_free,principalLog_exp _ ((actual_relative_strict_unit N Y hY e).trans (by norm_num))]
  rfl

end
end Step17Source.Occupied.HardTwo
