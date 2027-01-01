import PaperStep14DependentHolomorphicFit
import PaperStep13DependentPhysicalFit
import TargetReconstruction.Statements.EnergyFamily

/-! The actual dependent local return and the solution of the original finite shooting equations. The fields below supply the upstream domains and estimates, not any of the three schedule conclusions. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
structure History (n : ℕ) where
  R : PreparedReturn n
  [ng : ∀ s, NormedAddCommGroup (R.State s)]
  [space : ∀ s, NormedSpace ℂ (R.State s)]
  [conj : ∀ s, Star (R.State s)]
  x : ℝ
  m : ℕ → ℂ
  r : ℕ → ℝ
  d : ℕ → ℝ
  localStep : LocalSource R (fun s => centers x m s.val) (fun s => r s.val) m d
  price : Price (k:=n) (rho:=r) (d:=d)

attribute [local instance] History.ng History.space History.conj
variable {n : ℕ} (A : History n)

def center : Trial n := fun s => centers A.x A.m s.val
def fit (z : ℂ) : Trial n := solved A.localStep A.price z
def terminal (z : ℂ) : ℂ := fit A z (Fin.last n)
def domain (z : ℂ) : Prop := ‖z‖ ≤ A.r 0 / 8

theorem fitted {z : ℂ} (hz : domain A z) :
    fit A z ∈ box (center A) (fun s => A.r s.val) ∧
    phi (center A) z (discrepancy A.R A.m) (fit A z) = fit A z :=
  solved_spec A.localStep A.price z hz

theorem start {z : ℂ} (hz : domain A z) :
    fit A z 0 = A.x + z := by
  have h := congrFun (fitted A hz).2 0
  simpa [phi,center,centers] using h.symm

theorem steps {z : ℂ} (hz : domain A z) (j : Fin n) :
    (A.R.step j (fit A z j.succ) (arrays A.R (fit A z) j.succ)).1 =
      fit A z j.castSucc :=
  actual_output_matches A.R A.x A.m z _ (fitted A hz).2 j

theorem alone {z : ℂ} (hz : domain A z) {b : Trial n}
    (h : b ∈ box (center A) (fun s => A.r s.val))
    (e : phi (center A) z (discrepancy A.R A.m) b = b) :
    b = fit A z := by
  have k := actual_lip A.localStep A.price z b h (fit A z) (fitted A hz).1
  change ‖phi (center A) z _ b - phi (center A) z _ (fit A z)‖ ≤ _ at k
  rw [e,(fitted A hz).2] at k
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.History
#print axioms TargetScheduleSuffix.center
#print axioms TargetScheduleSuffix.fit
#print axioms TargetScheduleSuffix.terminal
#print axioms TargetScheduleSuffix.domain
#print axioms TargetScheduleSuffix.fitted
#print axioms TargetScheduleSuffix.start
#print axioms TargetScheduleSuffix.steps
#print axioms TargetScheduleSuffix.alone
