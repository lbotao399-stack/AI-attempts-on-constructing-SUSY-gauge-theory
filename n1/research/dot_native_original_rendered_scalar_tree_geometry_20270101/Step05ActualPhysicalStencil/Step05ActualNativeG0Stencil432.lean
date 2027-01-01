import Step05ActualNativeRtotGaugeCurve432
import Step05ReboundOriginalL0Core432

/-! Literal stationary gauge shift G0 is exactly the original
nearest-neighbour positive lattice Laplacian plus L^-2, separately
for each original adjoint color. This action identity, not a
substitute Fourier matrix, enables exact kernel periodization. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
variable (N:ℕ+)
local instance stencilN:NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopNativeRfineTransposeAction432
    (w:RawTopOriginalFineSlot432 N→ℝ)(q:RawTopOriginalGaugeSite432 N):
    ((rawTopOriginalRfine432 N)ᵀ*ᵥw) q=
      ∑j:Fin 4,(w ((q.1,j),q.2)-w ((retreat q.1 j,j),q.2)):=by
  classical
  unfold Matrix.mulVec dotProduct rawTopOriginalRfine432
  simp only [Matrix.transpose_apply]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have hColor(x:Site N.val)(j:Fin 4):
      (∑c:Fin 3,(if c=q.2 then ((if x=q.1 then (1:ℝ) else 0)-(if advance x j=q.1 then 1 else 0)) else 0)*w ((x,j),c))=
      ((if x=q.1 then (1:ℝ) else 0)-(if advance x j=q.1 then 1 else 0))*w ((x,j),q.2):=by
    rw [Finset.sum_eq_single q.2]
    · simp
    · intro c _ hc;simp [hc]
    · simp
  simp_rw [hColor]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [sub_mul,Finset.sum_sub_distrib]
  have hAdv(x:Site N.val):advance x j=q.1↔x=retreat q.1 j:=by
    constructor
    · intro h;rw [←h,retreat_advance]
    · intro h;rw [h,advance_retreat]
  simp_rw [hAdv]
  simp [Finset.sum_ite_eq,ite_mul]

theorem rawTopNativeG0LiteralStencil432(step:ActualOrdinaryHistoryStep)(v:RawTopOriginalGaugeSite432 N→ℝ)(q:RawTopOriginalGaugeSite432 N):
    (rawTopOriginalG0432 N step*ᵥv) q=
      ((step.L:ℝ)⁻¹)^2*v q+
      ∑j:Fin 4,(2*v q-v (advance q.1 j,q.2)-v (retreat q.1 j,q.2)):=by
  unfold rawTopOriginalG0432
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,←Matrix.mulVec_mulVec]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [rawTopNativeRfineTransposeAction432]
  simp_rw [rawTopNativeRfineAction432]
  simp only [advance_retreat]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeRfineTransposeAction432
#print axioms Step17Source.Occupied.Marked.rawTopNativeG0LiteralStencil432
