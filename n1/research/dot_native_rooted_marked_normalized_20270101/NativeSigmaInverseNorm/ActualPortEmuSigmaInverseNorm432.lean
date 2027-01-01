import ActualPortEmuSigmaInverse432
/-! The exact target→old signed source inverse is an isometry on its
chiral support. No volume-dependent norm loss occurs in the local
spin/color inverse. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped InnerProductSpace
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
set_option maxHeartbeats 700000

theorem actualPortSigmaUpperSignedNorm432(v:n→ℂ):
    ‖(actualPortSigmaUpperSigned432 v).2‖=‖(WithLp.toLp 2 v:Ket n)‖:=by
  unfold actualPortSigmaUpperSigned432
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  simp [norm_star]

theorem actualPortSigmaLowerSignedNorm432(s:Finset n)(J:Op n)(hJ:Jᵀ= -J)(hJr:cc J=J)
    (hSq:J*J= -cutM s)(v:n→ℂ)(hv:∀i∉s,v i=0):
    ‖(actualPortSigmaLowerSigned432 J v).2‖=‖(WithLp.toLp 2 v:Ket n)‖:=by
  let x:Ket n:=WithLp.toLp 2 v
  have hstar:star J= -J:=by
    have h:=congrArg Matrix.transpose hJr
    simpa [cc,transpose_transpose,hJ] using h
  have hfix:acts (cutM s) x=x:=by
    apply PiLp.ext
    intro i
    rw [cut_apply]
    by_cases hi:i∈s
    · simp [hi]
    · simp [hi,x,hv i hi]
  have hi:=act_inner J (acts J x) x
  rw [←act_mul,hstar,neg_mul,hSq,neg_neg,hfix] at hi
  simp only [inner_self_eq_norm_sq_to_K] at hi
  have hs:‖x‖^2=‖acts J x‖^2:=by exact_mod_cast hi
  change ‖acts J x‖=‖x‖
  nlinarith [norm_nonneg x,norm_nonneg (acts J x)]
end
end Paper
#print axioms Paper.actualPortSigmaUpperSignedNorm432
#print axioms Paper.actualPortSigmaLowerSignedNorm432
