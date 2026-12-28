import XuGap.NativeDonorSpinBridge947
import XuGap.NativeReflectedP947
import XuGap.MagneticMixedDerivatives947
import XuGap.MagneticGammaHermitian947
import XuGap.NativeMagneticPerturbBound947
namespace XuGap.NativeReflectedDirac947
noncomputable section
open scoped BigOperators
open XuGap.MagneticSpin947 XuGap.MagneticMixedDerivatives947 XuGap.MagneticGammaHermitian947
open XuGap.NativeDonorSpinBridge947 XuGap.NativeReflectedP947
open XuGap.NativeMagneticPerturbBound947

def rSign (i:Fin 4):ℝ:=if i=2 then -1 else 1

def RCLM : MagCoord→L[ℝ]MagCoord:=
  ({toFun:=R
    map_add':=by intro x y;funext i;by_cases hi:i=2 <;> simp [R,hi,add_comm]
    map_smul':=by intro a x;funext i;by_cases hi:i=2 <;> simp [R,hi]}:MagCoord→ₗ[ℝ]MagCoord).toContinuousLinearMap

def SCLM:Spin→L[ℂ]Spin:=
  ({toFun:=reflectSpin
    map_add':=by intro x y;apply PiLp.ext;intro i;fin_cases i <;> simp [reflectSpin,add_comm]
    map_smul':=by intro a x;apply PiLp.ext;intro i;fin_cases i <;> simp [reflectSpin]}:Spin→ₗ[ℂ]Spin).toContinuousLinearMap

theorem RCLM_e (i:Fin 4):RCLM (e i)=rSign i • e i:=by
  funext j
  change R (e i) j=_
  by_cases hi:i=2 <;> by_cases hj:j=i <;> simp_all [R,rSign,e,Pi.single_apply]

theorem sign_cast (i:Fin 4):(rSign i:ℂ)=reflectSign i:=by
  by_cases hi:i=2 <;> simp [rSign,reflectSign,hi]
theorem sign_sq (i:Fin 4):reflectSign i*reflectSign i=1:=by
  by_cases hi:i=2 <;> simp [reflectSign,hi]

def pullRow (f:MagCoord→Spin) (x:MagCoord):Spin:=reflectSpin (f (R x))
def pullConn (c:Fin 4→MagCoord→ℂ) (i:Fin 4) (x:MagCoord):ℂ:=reflectSign i*c i (R x)

/-- Actual reflected coordinate derivative, with the correct Pin
spin lift and not a renaming of chirality. -/
theorem pullRow_partial (f:MagCoord→Spin) (hf:Differentiable ℝ f) (i:Fin 4) (x:MagCoord):
    pD i (pullRow f) x=reflectSign i • reflectSpin (pD i f (R x)):=by
  let S:=SCLM.restrictScalars ℝ
  have h:= (S.hasFDerivAt.comp x ((hf (R x)).hasFDerivAt.comp x RCLM.hasFDerivAt))
  have he:pullRow f=S ∘ f ∘ R:=rfl
  unfold pD
  rw [he,h.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,RCLM_e]
  rw [map_smul]
  change SCLM ((rSign i:ℝ) • fderiv ℝ f (R x) (e i))=_
  rw [show (rSign i:ℝ) • fderiv ℝ f (R x) (e i)=(rSign i:ℂ) • fderiv ℝ f (R x) (e i) from rfl,
    map_smul,sign_cast]
  rfl

theorem pullRow_cov (c:Fin 4→MagCoord→ℂ) (f:MagCoord→Spin) (hf:Differentiable ℝ f)
    (i:Fin 4) (x:MagCoord):
    cov (pullConn c) i (pullRow f) x=reflectSign i • reflectSpin (cov c i f (R x)):=by
  unfold cov
  rw [pullRow_partial f hf]
  unfold pullConn pullRow
  change _=reflectSign i • SCLM (pD i f (R x)+c i (R x) • f (R x))
  rw [map_add,map_smul,smul_add,smul_smul]
  rfl

/-- Exact physical Dirac covariance under the original permissible
coordinate3 reflection: all gamma signs cancel with the reflected
covariant derivative. -/
theorem pullRow_dirac (c:Fin 4→MagCoord→ℂ) (f:MagCoord→Spin) (hf:Differentiable ℝ f)
    (x:MagCoord):
    (∑ i:Fin 4,gamma i (cov (pullConn c) i (pullRow f) x))=
      reflectSpin (∑ i:Fin 4,gamma i (cov c i f (R x))):=by
  change _=SCLM (∑ i:Fin 4,gamma i (cov c i f (R x)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [pullRow_cov c f hf]
  change (gammaCLM i) (reflectSign i • reflectSpin (cov c i f (R x)))=_
  rw [map_smul]
  change reflectSign i • gamma i (reflectSpin (cov c i f (R x)))=_
  rw [reflectSpin_gamma,smul_smul,sign_sq,one_smul]
  rfl

/-- The same actual offdiagonal color perturbation (gamma axis0)
commutes with the Pin reflection in axis2; no raw color coefficient
or normalization changes. -/
theorem pull_perturb_plus (phi:ℂ) (v:Spin):
    reflectSpin (chargedVariationPlus phi v)=chargedVariationPlus phi (reflectSpin v):=by
  unfold chargedVariationPlus
  change SCLM (_ • gamma 0 v)=_
  rw [map_smul]
  change _ • reflectSpin (gamma 0 v)=_
  have he:=reflectSpin_gamma 0 v
  simp [reflectSign] at he
  rw [←he]

theorem pull_perturb_minus (phi:ℂ) (v:Spin):
    reflectSpin (chargedVariationMinus phi v)=chargedVariationMinus phi (reflectSpin v):=by
  unfold chargedVariationMinus
  change SCLM (_ • gamma 0 v)=_
  rw [map_smul]
  change _ • reflectSpin (gamma 0 v)=_
  have he:=reflectSpin_gamma 0 v
  simp [reflectSign] at he
  rw [←he]

theorem pull_perturb_neutral (phi:ℂ) (p n:Spin):
    reflectSpin (neutralVariation phi p n)=neutralVariation phi (reflectSpin p) (reflectSpin n):=by
  unfold neutralVariation
  change SCLM (_ • gamma 0 p-_ • gamma 0 n)=_
  rw [map_sub,map_smul,map_smul]
  change _ • reflectSpin (gamma 0 p)-_ • reflectSpin (gamma 0 n)=_
  have hp:=reflectSpin_gamma 0 p
  have hn:=reflectSpin_gamma 0 n
  simp [reflectSign] at hp hn
  rw [←hp,←hn]

end
end XuGap.NativeReflectedDirac947
#print axioms XuGap.NativeReflectedDirac947.RCLM_e
#print axioms XuGap.NativeReflectedDirac947.sign_cast
#print axioms XuGap.NativeReflectedDirac947.sign_sq
#print axioms XuGap.NativeReflectedDirac947.pullRow_partial
#print axioms XuGap.NativeReflectedDirac947.pullRow_cov
#print axioms XuGap.NativeReflectedDirac947.pullRow_dirac

#print axioms XuGap.NativeReflectedDirac947.pull_perturb_plus
#print axioms XuGap.NativeReflectedDirac947.pull_perturb_minus
#print axioms XuGap.NativeReflectedDirac947.pull_perturb_neutral
