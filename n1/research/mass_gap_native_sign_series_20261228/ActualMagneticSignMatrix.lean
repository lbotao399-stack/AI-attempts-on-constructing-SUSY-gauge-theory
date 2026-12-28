import XuGap.ActualMagneticSignScalar
import XuGap.ActualMagneticWeightedSign
set_option maxHeartbeats 2000000
namespace XuGap.ActualMagneticSignMatrix
noncomputable section
open scoped BigOperators
open XuGap.ActualMagneticGraphSeries XuGap.ActualMagneticSignScalar
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem conjugate_pow (U:Matrix I I ℂ) (hU : star U*U=1) (hU' : U*star U=1)
    (D:Matrix I I ℂ) (n:ℕ) :
    (U*D*star U)^n=U*D^n*star U := by
  induction n with
  | zero => simpa using hU'.symm
  | succ n ih =>
    rw [pow_succ,ih,pow_succ]
    calc
      _ = U * D^n * (star U * U) * D * star U := by noncomm_ring
      _ = _ := by rw [hU,mul_one]; noncomm_ring

theorem diagonal_conjugate_series (U:Matrix I I ℂ) (hU : star U*U=1) (hU' : U*star U=1)
    (x:I→ℝ) (hx:∀ i,|x i|<1) (i j:I) :
    (∑' n:ℕ,(signCoeff n:ℂ)*((U*Matrix.diagonal (fun k=>(x k:ℂ))*star U)^n) i j) =
      (U*Matrix.diagonal (fun k=>(((Real.sqrt (1+x k))⁻¹:ℝ):ℂ))*star U) i j := by
  let f (k:I) (n:ℕ) : ℂ := (signCoeff n:ℂ)*(x k:ℂ)^n
  have hf (k:I) : Summable (f k) := by
    have h := Summable.of_norm (scalarSignSeries_norm_summable (x k) (hx k))
    convert (Complex.ofRealCLM.summable h) using 1
    ext n
    simp [f]
  have hsum (k:I) : (∑' n:ℕ,f k n) = ((Real.sqrt (1+x k))⁻¹:ℝ) := by
    have h := Summable.of_norm (scalarSignSeries_norm_summable (x k) (hx k))
    have he := Complex.ofRealCLM.map_tsum h
    simp only [Complex.ofRealCLM_apply,Complex.ofReal_mul,Complex.ofReal_pow] at he
    change ((scalarSignSeries (x k):ℝ):ℂ) = ∑' n:ℕ,f k n at he
    rw [←he,scalarSignSeries_eq_inv_sqrt (x k) (hx k)]
  have he (n:ℕ) :
      (signCoeff n:ℂ)*((U*Matrix.diagonal (fun k=>(x k:ℂ))*star U)^n) i j =
      ∑ k:I, U i k * f k n * (star U) k j := by
    rw [conjugate_pow U hU hU',Matrix.diagonal_pow,Matrix.mul_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Matrix.mul_diagonal]
    simp [f]
    ring_nf
  simp_rw [he]
  rw [Summable.tsum_finsetSum (fun k _ => ((hf k).mul_left (U i k)).mul_right ((star U) k j))]
  simp_rw [Summable.tsum_mul_right _ ((hf _).mul_left _),Summable.tsum_mul_left _ (hf _),hsum]
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.mul_diagonal]

theorem hermitian_defect_eigenvalue_bound (S:Matrix I I ℂ) (hS:S.IsHermitian)
    (q:ℝ) (hrow:∀ i,∑ j,‖(S*S-1) i j‖≤q) (k:I) :
    |(hS.eigenvalues k)^2-1|≤q := by
  let v : I→ℂ := (WithLp.equiv 2 (I→ℂ)) (hS.eigenvectorBasis k)
  have hv : S.mulVec v = (hS.eigenvalues k:ℂ) • v := by
    exact hS.mulVec_eigenvectorBasis k
  have hv0 : v≠0 := by
    intro h
    have he := (WithLp.equiv 2 (I→ℂ)).injective h
    simpa using (hS.eigenvectorBasis.toBasis.ne_zero k) he
  have hd : (S*S-1).mulVec v = (((hS.eigenvalues k)^2-1:ℝ):ℂ) • v := by
    rw [Matrix.sub_mulVec,←Matrix.mulVec_mulVec,hv,Matrix.mulVec_smul,hv,Matrix.one_mulVec]
    rw [smul_smul]
    calc
      _ = (↑(hS.eigenvalues k) * ↑(hS.eigenvalues k):ℂ) • v - (1:ℂ) • v := by simp
      _ = _ := by rw [←sub_smul]; congr 1; push_cast; ring_nf
  have heig : Module.End.HasEigenvalue (Matrix.toLin' (S*S-1)) (((hS.eigenvalues k)^2-1:ℝ):ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x:=v)
    rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff]
    exact ⟨hd,hv0⟩
  obtain ⟨i,hi⟩:=eigenvalue_mem_ball heig
  rw [Metric.mem_closedBall,dist_eq_norm] at hi
  let E:=S*S-1
  calc
    _ = ‖(((hS.eigenvalues k)^2-1:ℝ):ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ‖(((hS.eigenvalues k)^2-1:ℝ):ℂ)-E i i‖+‖E i i‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((((hS.eigenvalues k)^2-1:ℝ):ℂ)-E i i) (E i i)
    _ ≤ (∑ j ∈ Finset.univ.erase i,‖E i j‖)+‖E i i‖ := add_le_add_right hi _
    _ = ∑ j,‖E i j‖ := Finset.sum_erase_add _ _ (Finset.mem_univ i)
    _ ≤ q := hrow i

open XuGap.ActualMagneticWeightedSign

theorem matrix_sign_full_eq (E:Matrix I I ℂ) (q:ℝ) (hq:0≤q) (hq1:q<1)
    (hrow:∀ i,∑ j,‖E i j‖≤q) (i j:I) :
    (1+weightedSignTail E : Matrix I I ℂ) i j =
      ∑' n:ℕ,(signCoeff n:ℂ)*(E^n) i j := by
  have hg : Summable (fun n:ℕ=>q^n) := summable_geometric_of_norm_lt_one
    (by simpa [Real.norm_eq_abs,abs_of_nonneg hq] using hq1)
  have hn (n:ℕ) : ‖(signCoeff n:ℂ)*(E^n) i j‖≤q^n := by
    have hp := weighted_defect_power (fun _ _ : I => 1) (fun _ _=>zero_le_one)
      (fun _=>rfl) (fun _ _ _=>by norm_num) E q hq (fun i=>by simpa using hrow i) n i
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hj : ‖(E^n) i j‖≤∑ k,‖(E^n) i k‖ :=
      Finset.single_le_sum (fun k _=>norm_nonneg _) (Finset.mem_univ j)
    exact ((mul_le_mul_of_nonneg_right (signCoeff_abs_le n) (norm_nonneg _)).trans_eq (one_mul _)).trans (hj.trans (by simpa using hp))
  rw [(Summable.of_norm_bounded _ hg hn).tsum_eq_zero_add]
  simp [weightedSignTail,signCoeff_zero]

/-- The actual weighted entrywise sign correction is exactly the
Hermitian spectral sign of that same matrix, with no assumed series
evaluation or eigenvalue gap. The row defect gives the eigenvalue
gap via the actual eigenvector. -/
theorem weighted_sign_eq_spectral (S:Matrix I I ℂ) (hS:S.IsHermitian)
    (q:ℝ) (hq:0≤q) (hq1:q<1) (hrow:∀ i,∑ j,‖(S*S-1) i j‖≤q) :
    S*(1+weightedSignTail (S*S-1)) =
      (hS.eigenvectorUnitary:Matrix I I ℂ) *
      Matrix.diagonal (fun k => ((hS.eigenvalues k/|hS.eigenvalues k|:ℝ):ℂ)) *
      star (hS.eigenvectorUnitary:Matrix I I ℂ) := by
  let U : Matrix I I ℂ := hS.eigenvectorUnitary
  let l : I→ℝ := hS.eigenvalues
  let D : Matrix I I ℂ := Matrix.diagonal (fun k=>(l k:ℂ))
  let x : I→ℝ := fun k=>l k ^ 2-1
  have hU : star U*U=1 := unitary.coe_star_mul_self _
  have hU' : U*star U=1 := unitary.coe_mul_star_self _
  have hdiag : S=U*D*star U := hS.spectral_theorem
  have hE : S*S-1=U*Matrix.diagonal (fun k=>(x k:ℂ))*star U := by
    have hdd : D*D-1=Matrix.diagonal (fun k=>(x k:ℂ)) := by
      unfold D x
      rw [Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one,Matrix.diagonal_sub]
      apply congrArg Matrix.diagonal
      funext k
      push_cast
      ring_nf
    rw [hdiag,←hdd]
    calc
      _ = U*D*(star U*U)*D*star U-1 := by noncomm_ring
      _ = U*(D*D-1)*star U := by rw [hU,mul_one,mul_sub,sub_mul,mul_one,hU']; noncomm_ring
  have hx (k:I) : |x k|<1 := (hermitian_defect_eigenvalue_bound S hS q hrow k).trans_lt hq1
  let R : Matrix I I ℂ := Matrix.diagonal (fun k=>(((Real.sqrt (1+x k))⁻¹:ℝ):ℂ))
  have hseries : (1+weightedSignTail (S*S-1) : Matrix I I ℂ) = U*R*star U := by
    ext i j
    rw [matrix_sign_full_eq _ q hq hq1 hrow,hE]
    exact diagonal_conjugate_series U hU hU' x hx i j
  have hDR : D*R = Matrix.diagonal (fun k=>((l k/|l k|:ℝ):ℂ)) := by
    unfold D R x
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext k
    have he : 1+(l k^2-1)=l k^2 := by ring
    rw [he,Real.sqrt_sq_eq_abs]
    push_cast
    ring_nf
  rw [hseries]
  change S*(U*R*star U) = U*Matrix.diagonal (fun k=>((l k/|l k|:ℝ):ℂ))*star U
  calc
    _ = (U*D*star U)*(U*R*star U) := congrArg (fun A => A*(U*R*star U)) hdiag
    _ = U*D*(star U*U)*R*star U := by noncomm_ring
    _ = U*(D*R)*star U := by rw [hU,mul_one,mul_assoc U D R]
    _ = _ := by rw [hDR]

theorem weighted_spectral_sign_error (w:I→I→ℝ) (hw:∀ i j,1≤w i j)
    (hdiag:∀ i,w i i=1) (htri:∀ i j k,w i k≤w i j*w j k)
    (S:Matrix I I ℂ) (hS:S.IsHermitian) (q A:ℝ) (hq:0≤q) (hq1:q<1) (hA:0≤A)
    (hSr:∀ i,∑ j,w i j*‖S i j‖≤A) (hSc:∀ j,∑ i,w i j*‖S i j‖≤A)
    (hEr:∀ i,∑ j,w i j*‖(S*S-1) i j‖≤q)
    (hEc:∀ j,∑ i,w i j*‖(S*S-1) i j‖≤q) :
    let T := (hS.eigenvectorUnitary:Matrix I I ℂ) *
      Matrix.diagonal (fun k=>((hS.eigenvalues k/|hS.eigenvalues k|:ℝ):ℂ)) *
      star (hS.eigenvectorUnitary:Matrix I I ℂ)
    (∀ i,∑ j,w i j*‖(T-S) i j‖≤A*(q/(1-q))) ∧
    (∀ j,∑ i,w i j*‖(T-S) i j‖≤A*(q/(1-q))) := by
  have hrow (i:I) : ∑ j,‖(S*S-1) i j‖≤q := by
    calc
      _ ≤ ∑ j,w i j*‖(S*S-1) i j‖ := Finset.sum_le_sum (fun j _=>by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i j) (norm_nonneg ((S*S-1) i j)))
      _ ≤ _ := hEr i
  dsimp only
  rw [←weighted_sign_eq_spectral S hS q hq hq1 hrow,mul_add,mul_one,add_sub_cancel_left]
  exact weighted_transported_sign_error w hw hdiag htri S q A hq hq1 hA hSr hSc hEr hEc

end
end XuGap.ActualMagneticSignMatrix
#print axioms XuGap.ActualMagneticSignMatrix.conjugate_pow
#print axioms XuGap.ActualMagneticSignMatrix.diagonal_conjugate_series
#print axioms XuGap.ActualMagneticSignMatrix.hermitian_defect_eigenvalue_bound
#print axioms XuGap.ActualMagneticSignMatrix.matrix_sign_full_eq
#print axioms XuGap.ActualMagneticSignMatrix.weighted_sign_eq_spectral
#print axioms XuGap.ActualMagneticSignMatrix.weighted_spectral_sign_error
