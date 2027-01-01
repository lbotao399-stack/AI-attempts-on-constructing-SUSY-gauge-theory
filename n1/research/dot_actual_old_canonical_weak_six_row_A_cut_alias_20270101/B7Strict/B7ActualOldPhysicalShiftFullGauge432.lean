import B7ActualOldPhysicalBlockTransportGauge432
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! Direct actual physical positive shift under full site-color gauge.
The input u is the literal physical stored link with seam transition.
sigma is the original real spin seam (A) or one (P). -/
noncomputable section
namespace B7ActualOldPhysicalColorGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix
variable (n:ℕ)[NeZero n]

def nextRow (μ:Fin 4)(x:Site n×Fin 4):Site n×Fin 4:=(advance x.1 μ,x.2)

def actualPhysicalShift (μ:Fin 4)(u:Site n→SU2)(σ:Site n→ℂ):Op n:=
  Matrix.reindex (slotReindex n 4) (slotReindex n 4)
    (blockTransport (nextRow n μ) (fun x=>σ x.1 • adMatrix (u x.1)))

theorem actualPhysicalShift_apply (μ:Fin 4)(u:Site n→SU2)(σ:Site n→ℂ)(i j:Slot n):
    actualPhysicalShift n μ u σ i j=
      if j.1=advance i.1 μ ∧ i.2.1=j.2.1 then
        σ i.1*(adjColor (u i.1) i.2.2 j.2.2:ℂ) else 0:=by
  simp [actualPhysicalShift,Matrix.reindex_apply,slotReindex,blockTransport,nextRow,
    adMatrix,Prod.mk.injEq,eq_comm]

theorem actualPhysicalShift_congr (μ:Fin 4)(u g:Site n→SU2)(σ:Site n→ℂ):
    actualPhysicalShift n μ (fun x=>g x*u x*(g (advance x μ))⁻¹) σ=
      groupMatrix n 4 g*actualPhysicalShift n μ u σ*groupMatrix n 4 (fun x=>(g x)⁻¹):=by
  let e:=slotReindex n 4
  let D:=fun x:Site n×Fin 4=>adMatrix (g x.1)
  let H:=fun x:Site n×Fin 4=>adMatrix ((g x.1)⁻¹)
  let F:=fun x:Site n×Fin 4=>σ x.1 • adMatrix (u x.1)
  change Matrix.reindexAlgEquiv ℂ ℂ e
      (blockTransport (nextRow n μ) (fun x=>σ x.1 • adMatrix (g x.1*u x.1*(g (advance x.1 μ))⁻¹)))=
      Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal D)*
        Matrix.reindexAlgEquiv ℂ ℂ e (blockTransport (nextRow n μ) F)*
        Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal H)
  rw [←map_mul,←map_mul,block_transport_congr]
  congr 1
  funext x
  simp [D,H,F,nextRow,adjoint_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]

end B7ActualOldPhysicalColorGauge
#print axioms B7ActualOldPhysicalColorGauge.actualPhysicalShift_congr
