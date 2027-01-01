import Step05ActualNativeImplicitPartitionCore432
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Quantitative implicit first derivative without a dimension
factor. The actual equation Y(A,ψ(A))=0 on a genuine germ and
a true lower bound for its second partial derivative suffice. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Filter
open scoped Topology
variable {E Z:Type}[NormedAddCommGroup E][NormedSpace ℝ E][NormedAddCommGroup Z][NormedSpace ℝ Z]

theorem rawTopNativeImplicitFirstPrice432(Y:E×Z→Z)(ψ:E→Z)(x:E)
    (hψ:DifferentiableAt ℝ ψ x)(hY:DifferentiableAt ℝ Y (x,ψ x))
    (hEq:(fun a=>Y (a,ψ a))=ᶠ[𝓝 x] (fun _=>0))
    (C H:ℝ)(hC:0≤C)(hH:0≤H)(hYcap:‖fderiv ℝ Y (x,ψ x)‖≤C)
    (hLower:∀z:Z,‖z‖≤H*‖fderiv ℝ Y (x,ψ x) (0,z)‖):
    ‖fderiv ℝ ψ x‖≤H*C:=by
  let P:E→L[ℝ](E×Z):=(ContinuousLinearMap.id ℝ E).prod (fderiv ℝ ψ x)
  have hP:HasFDerivAt (fun a:E=>(a,ψ a)) P x:=(hasFDerivAt_id x).prodMk hψ.hasFDerivAt
  have hh:HasFDerivAt (fun a:E=>Y (a,ψ a)) ((fderiv ℝ Y (x,ψ x)).comp P) x:=
    hY.hasFDerivAt.comp x hP
  have hz:(fderiv ℝ Y (x,ψ x)).comp P=0:=by
    rw [←hh.fderiv,hEq.fderiv_eq]
    exact congrFun (fderiv_const (𝕜:=ℝ) (E:=E) (0:Z)) x
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hH hC)
  intro v
  let q:=fderiv ℝ ψ x v
  have hzero:fderiv ℝ Y (x,ψ x) (v,q)=0:=congrArg (fun M:E→L[ℝ]Z=>M v) hz
  have he:fderiv ℝ Y (x,ψ x) (0,q)=-(fderiv ℝ Y (x,ψ x) (v,0)):=by
    have hAdd:(v,q)=(v,(0:Z))+((0:E),q):=by simp
    rw [hAdd,map_add] at hzero
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact hzero)
  calc
    _≤H*‖fderiv ℝ Y (x,ψ x) (0,q)‖:=hLower q
    _=H*‖fderiv ℝ Y (x,ψ x) (v,0)‖:=by rw [he,norm_neg]
    _≤H*(C*‖v‖):=mul_le_mul_of_nonneg_left
      (((fderiv ℝ Y (x,ψ x)).le_opNorm (v,0)).trans (by simpa using mul_le_mul_of_nonneg_right hYcap (norm_nonneg v))) hH
    _=_:=by ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeImplicitFirstPrice432
