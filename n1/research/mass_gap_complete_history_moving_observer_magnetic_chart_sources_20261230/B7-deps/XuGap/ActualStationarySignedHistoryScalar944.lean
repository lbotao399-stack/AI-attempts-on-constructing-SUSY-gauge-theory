import XuGap.ActualStationaryRawHistoryRead944
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

/-! One physical scalar across actual backward signed coefficient
read (dual of the physical fine→coarse transfer). The stage maps are
already the actual complete signed reads; only homogeneity used.
Do not use this on a kernel that already includes compensation. -/
namespace XuGap.ActualStationarySignedHistoryScalar944
open XuGap.ActualStationaryRawHistoryRead944
noncomputable section

def compensatedStep (S:ℕ→Type*)(K:∀ j,(S j→ℂ)→S (j+1)→ℂ)(u:ℕ→ℝ)
    (j:ℕ)(F:S j→ℂ)(x:S (j+1)):ℂ:=
  (Real.exp (-(u j-u (j+1))):ℂ)*K j F x

theorem actual_scalar_once (S:ℕ→Type*)(K:∀ j,(S j→ℂ)→S (j+1)→ℂ)(u:ℕ→ℝ)
    (F:S 0→ℂ)
    (hK:∀ j c (f:S j→ℂ),K j (fun x=>c*f x)=fun x=>c*K j f x):
    ∀ (N:ℕ)(x:S N),rawHistory S (compensatedStep S K u) F N x=
      (Real.exp (-(u 0-u N)):ℂ)*rawHistory S K F N x:=by
  intro N
  induction N with
  | zero=>intro x; simp [rawHistory]
  | succ N ih=>
    intro x
    have hh:rawHistory S (compensatedStep S K u) F N=
      fun x=>(Real.exp (-(u 0-u N)):ℂ)*rawHistory S K F N x:=funext ih
    change (Real.exp (-(u N-u (N+1))):ℂ)*K N (rawHistory S (compensatedStep S K u) F N) x=
      (Real.exp (-(u 0-u (N+1))):ℂ)*K N (rawHistory S K F N) x
    rw [hh,hK]
    rw [←mul_assoc,←Complex.ofReal_mul,←Real.exp_add]
    congr 2
    ring

end
end XuGap.ActualStationarySignedHistoryScalar944
#print axioms XuGap.ActualStationarySignedHistoryScalar944.actual_scalar_once
