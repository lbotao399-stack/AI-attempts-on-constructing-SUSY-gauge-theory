import XuGap.ActualOriginalWindowGaugeSchur
import Mathlib.Tactic.Abel
namespace XuGap
noncomputable section
open Matrix
variable {m n r:Type} [Fintype m] [Fintype n] [Fintype r] [DecidableEq r]
/-- Actual original Window (4) second chart, solving the one coarse
site Laplacian on the fixed folded cut. Held actual transverse v
and original rooted predictor Qr, no arbitrary new gauge-law variable. -/
def actualWindowRootSite (dc:Matrix n r ℝ) (Qr:Matrix n m ℝ) (Li:Matrix r r ℝ)
    (v:m→ℝ) (y:n→ℝ) (z:r→ℝ):r→ℝ:=
  Li.mulVec (z-dc.transpose.mulVec (y+Qr.mulVec v))
def actualWindowRootCoarse (dc:Matrix n r ℝ) (Qr:Matrix n m ℝ) (Li:Matrix r r ℝ)
    (v:m→ℝ) (y:n→ℝ) (z:r→ℝ):n→ℝ:=
  y+Qr.mulVec v+dc.mulVec (actualWindowRootSite dc Qr Li v y z)
/-- The exact change (B,f)→(B−Qr v−dc f,dc*B) has this right
inverse on the original cut. Actual coarse site Laplacian inverse
comes from the primary cut, not inferred off the cut. -/
theorem actualWindowRootChartRight (dc:Matrix n r ℝ) (Qr:Matrix n m ℝ)
    (Li:Matrix r r ℝ) (hLi:(dc.transpose*dc)*Li=1)
    (v:m→ℝ) (y:n→ℝ) (z:r→ℝ):
    let f:=actualWindowRootSite dc Qr Li v y z
    let B:=actualWindowRootCoarse dc Qr Li v y z
    B-Qr.mulVec v-dc.mulVec f=y∧dc.transpose.mulVec B=z:=by
  dsimp [actualWindowRootSite,actualWindowRootCoarse]
  constructor
  · abel
  · rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,hLi,Matrix.one_mulVec]
    abel
/-- Exact left inverse, using the actual other-sided Laplacian law. -/
theorem actualWindowRootChartLeft (dc:Matrix n r ℝ) (Qr:Matrix n m ℝ)
    (Li:Matrix r r ℝ) (hLi:Li*(dc.transpose*dc)=1)
    (v:m→ℝ) (B:n→ℝ) (f:r→ℝ):
    let y:=B-Qr.mulVec v-dc.mulVec f
    let z:=dc.transpose.mulVec B
    actualWindowRootSite dc Qr Li v y z=f∧
      actualWindowRootCoarse dc Qr Li v y z=B:=by
  dsimp only
  have hy:(B-Qr.mulVec v-dc.mulVec f)+Qr.mulVec v=B-dc.mulVec f:=by abel
  have hf:actualWindowRootSite dc Qr Li v (B-Qr.mulVec v-dc.mulVec f) (dc.transpose.mulVec B)=f:=by
    unfold actualWindowRootSite
    rw [hy]
    simp only [Matrix.mulVec_sub,sub_sub_cancel,Matrix.mulVec_mulVec,Matrix.mul_assoc,hLi,Matrix.one_mulVec]
  refine ⟨hf,?_⟩
  unfold actualWindowRootCoarse
  rw [hf]
  abel
#print axioms actualWindowRootChartRight
#print axioms actualWindowRootChartLeft
end
end XuGap
