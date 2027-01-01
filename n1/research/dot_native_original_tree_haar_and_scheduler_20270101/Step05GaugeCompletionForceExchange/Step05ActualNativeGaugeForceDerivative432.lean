import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! Finite actual cubic force receiver: if the original P3 germ
is differentiable and constant along each exact gauge direction
at the actual unaugmented stationary representative, its direct
coordinate fderiv force annihilates Rtot. No nonlinear physical
Ward identity is claimed by this generic receiver. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
variable {I K:Type}[Fintype I][Fintype K][DecidableEq I][DecidableEq K]

theorem rawTopNativeGaugeForceDerivative432
    (F:(I→ℝ)→ℝ)(v:I→ℝ)(R:Matrix I K ℝ)(hF:DifferentiableAt ℝ F v)
    (hWard:∀q:K→ℝ,∀s:ℝ,F (v+s • (R*ᵥq))=F v):
    let f:=fun j:I=>fderiv ℝ (fun s:ℝ=>F (v+s•Pi.single j (1:ℝ))) 0 1
    Rᵀ*ᵥf=0:=by
  intro f
  let d:=fderiv ℝ F v
  have hdir(w:I→ℝ):fderiv ℝ (fun s:ℝ=>F (v+s•w)) 0 1=d w:=by
    let D:ℝ→L[ℝ](I→ℝ):=(1:ℝ→L[ℝ]ℝ).smulRight w
    have hD:HasFDerivAt (fun s:ℝ=>v+s•w) D 0:=by
      simpa [D,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply] using D.hasFDerivAt.const_add v
    have hF':HasFDerivAt F d (v+(0:ℝ)•w):=by simpa [d] using hF.hasFDerivAt
    have hh:=hF'.comp 0 hD
    try simp only [zero_smul,add_zero] at hh
    change (fderiv ℝ (F ∘ fun s:ℝ=>v+s•w) 0) 1=d w
    rw [hh.fderiv]
    simp [D,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.one_apply]
  have hf(j:I):f j=d (Pi.single j (1:ℝ)):=hdir _
  have hw(w:I→ℝ):w=∑j:I,w j•Pi.single j (1:ℝ):=by
    funext i
    simp [Pi.single_apply]
  have hsum(w:I→ℝ):d w=∑j:I,w j*f j:=by
    nth_rw 1 [hw w]
    simp only [map_sum,map_smul,smul_eq_mul,hf]
  have hz(q:K→ℝ):d (R*ᵥq)=0:=by
    rw [←hdir]
    simp_rw [hWard]
    simp
  funext k
  let q:K→ℝ:=Pi.single k (1:ℝ)
  have hq(i:I):(R*ᵥq) i=R i k:=by simp [Matrix.mulVec, dotProduct,q,Pi.single_apply]
  have hh:=hz q
  rw [hsum] at hh
  simp_rw [hq] at hh
  simpa [Matrix.mulVec,dotProduct,Matrix.transpose_apply] using hh

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeGaugeForceDerivative432
