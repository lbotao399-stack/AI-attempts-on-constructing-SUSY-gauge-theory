import XuGap.NativeStationaryConjugatedHessian947
import XuGap.NativeGWMatrixProjection947
namespace XuGap.NativeStationaryHessianInverseDecay947
noncomputable section
open scoped Matrix BigOperators InnerProductSpace
open XuGap.NativeStationaryConjugatedHessian947 XuGap.NativeGWMatrixProjection947
variable {I:Type*} [Fintype I] [DecidableEq I]

theorem conjugated_inverse_mul (d:I→I→ℝ) (c:ℝ) (o:I) (A B:Matrix I I ℂ) (hAB:A*B=1):
    conjugated d c o A*conjugated d c o B=1:=by
  let E:=originWeight d c o
  let F:=originWeight d (-c) o
  have hEF:E*F=1:=originWeight_inverse d c o
  have hFE:F*E=1:=by
    have h:=originWeight_inverse d (-c) o
    rwa [neg_neg] at h
  change (E*A*F)*(E*B*F)=1
  calc
    _=E*(A*(F*E)*B)*F:=by noncomm_ring
    _=1:=by rw [hFE,mul_one,hAB,mul_one,hEF]

theorem conjugated_error_norm (d:I→I→ℝ) (c a M:ℝ) (o:I) (A:Matrix I I ℂ)
    (hc:0≤c) (hca:c≤a) (hM:0≤M) (hd:∀ i j,0≤d i j)
    (htri:∀ i j,|d o i-d o j|≤d i j)
    (hr:∀ i,∑ j,d i j*Real.exp (a*d i j)*‖A i j‖≤M)
    (hcol:∀ j,∑ i,d i j*Real.exp (a*d i j)*‖A i j‖≤M) (v:Euc I):
    ‖Matrix.toEuclideanLin (conjugated d c o A) v-Matrix.toEuclideanLin A v‖≤c*M*‖v‖:=by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  have he:(fun i=>(Matrix.toEuclideanLin (conjugated d c o A) v-Matrix.toEuclideanLin A v) i)=
    (conjugated d c o A-A).mulVec (fun i=>v i):=by
    funext i
    rw [Matrix.toEuclideanLin_apply,Matrix.toEuclideanLin_apply,Matrix.sub_mulVec]
    rfl
  simp_rw [congrFun he]
  exact conjugated_error_energy d c a M o A hc hca hM hd htri hr hcol _

/-- Exact original finite slice inverse localization via conjugated
gap, no infinite inverse or arbitrary analytic continuation. The
literal inverse B of the original A has been constructed separately;
the estimate holds in the original finite coordinate norm. -/
theorem hessian_inverse_entry_decay (d:I→I→ℝ) (a M γ c:ℝ) (A B:Matrix I I ℂ)
    (hAB:A*B=1) (hγ:0<γ) (hc:0<c) (hca:c≤a) (hM:0≤M) (hcM:c*M≤γ/2)
    (hd:∀ i j,0≤d i j) (hdiag:∀ i,d i i=0) (hsym:∀ i j,d i j=d j i)
    (htri:∀ o i j,|d o i-d o j|≤d i j)
    (hr:∀ i,∑ j,d i j*Real.exp (a*d i j)*‖A i j‖≤M)
    (hcol:∀ j,∑ i,d i j*Real.exp (a*d i j)*‖A i j‖≤M)
    (hGap:∀ v:Euc I,γ*‖v‖≤‖Matrix.toEuclideanLin A v‖)
    (i j:I):
    ‖B i j‖≤(2/γ)*Real.exp (-c*d i j):=by
  let Q:=conjugated d c j A
  let C:=conjugated d c j B
  have hQC:Q*C=1:=conjugated_inverse_mul d c j A B hAB
  have hfloor(v:Euc I):γ/2*‖v‖≤‖Matrix.toEuclideanLin Q v‖:=by
    have hE:=conjugated_error_norm d c a M j A hc.le hca hM hd (htri j) hr hcol v
    have h1:=hGap v
    have ht:=norm_sub_le (Matrix.toEuclideanLin Q v)
      (Matrix.toEuclideanLin Q v-Matrix.toEuclideanLin A v)
    rw [sub_sub_cancel] at ht
    have h2:=mul_le_mul_of_nonneg_right hcM (norm_nonneg v)
    linarith only [hE,h1,ht,h2]
  let e:Euc I:=EuclideanSpace.single j (1:ℂ)
  let v:=Matrix.toEuclideanLin C e
  have he:‖e‖=1:=by unfold e;simp
  have hv:Matrix.toEuclideanLin Q v=e:=by
    change Matrix.toEuclideanLin Q (Matrix.toEuclideanLin C e)=e
    rw [←euc_mul,hQC,euc_one]
  have hnorm:‖v‖≤2/γ:=by
    have h:=hfloor v
    rw [hv,he] at h
    apply (le_div_iff₀ hγ).mpr
    nlinarith only [h]
  have hvi:v i=C i j:=by
    rw [show v=Matrix.toEuclideanLin C e from rfl,Matrix.toEuclideanLin_apply]
    change (C.mulVec (Pi.single j 1)) i=_
    rw [Matrix.mulVec_single_one]
    rfl
  have hb:‖C i j‖≤2/γ:=by rw [←hvi];exact (PiLp.norm_apply_le v i).trans hnorm
  rw [show C=conjugated d c j B from rfl,conjugated_entry,hdiag j,hsym j i,sub_zero,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)] at hb
  have hepos:0<Real.exp (c*d i j):=Real.exp_pos _
  have hbound:‖B i j‖≤(2/γ)/Real.exp (c*d i j):=(le_div_iff₀ hepos).mpr (by nlinarith only [hb])
  exact hbound.trans_eq (by rw [div_eq_mul_inv,←Real.exp_neg];congr 1;ring)

end
end XuGap.NativeStationaryHessianInverseDecay947
#print axioms XuGap.NativeStationaryHessianInverseDecay947.conjugated_inverse_mul
#print axioms XuGap.NativeStationaryHessianInverseDecay947.conjugated_error_norm
#print axioms XuGap.NativeStationaryHessianInverseDecay947.hessian_inverse_entry_decay
