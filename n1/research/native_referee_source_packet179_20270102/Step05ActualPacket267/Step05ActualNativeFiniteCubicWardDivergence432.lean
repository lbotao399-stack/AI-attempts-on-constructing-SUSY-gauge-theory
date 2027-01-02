import Step05ActualNativeSymmetricRootedWard432
import Step05ActualNativeG0Stencil432

/-! Exact local four-direction divergence of the genuine finite
numbered cubic tensor from the original physical fine incidence.
Only the actual positive and predecessor link label occur. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedPathStokes948
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
variable {M:ℕ+}
local instance cubicWardM:NeZero M.val:=⟨M.ne_zero⟩
variable {R:Type}[Fintype R]
local notation "Z"=>Link M.val×Fin 3
local instance cubicWardDecEq:DecidableEq Z:=Classical.decEq _

theorem rawTopNativeFiniteCubicWardDivergence432(T:R→(Fin 3→Z)→ℝ)(s:Fin 3)(p:Fin 3→Z)
    (q:RawTopOriginalGaugeSite432 M)
    (hWard:(∑j:Z,rawTopOriginalRfine432 M j q*rawTopNativeSymRootedCoefficient432 T (Function.update p s j))=0):
    (∑j:Fin 4,(rawTopNativeSymRootedCoefficient432 T (Function.update p s ((q.1,j),q.2))-
      rawTopNativeSymRootedCoefficient432 T (Function.update p s ((retreat q.1 j,j),q.2))))=0:=by
  let w:Z→ℝ:=fun j=>rawTopNativeSymRootedCoefficient432 T (Function.update p s j)
  have h:((rawTopOriginalRfine432 M)ᵀ*ᵥw) q=0:=by
    unfold Matrix.mulVec dotProduct
    exact hWard
  rw [rawTopNativeRfineTransposeAction432] at h
  exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFiniteCubicWardDivergence432
