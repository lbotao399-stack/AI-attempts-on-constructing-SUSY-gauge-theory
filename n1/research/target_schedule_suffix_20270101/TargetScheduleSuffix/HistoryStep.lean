import TargetScheduleSuffix.Center

/-! Admissible recursive state and converse to the matching equations. The additive normalization is not part of the coupling return. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n : ℕ} (A : History n)

def inside (b : Trial n) : Prop :=
  b ∈ box (center A) (fun s => A.r s.val)

def cell (s : Fin (n+1)) :=
  slot (center A) (fun t => A.r t.val) s

theorem inside_cell {b : Trial n} (h : inside A b) (s : Fin (n+1)) :
    b s ∈ cell A s := (h s).trans_lt (by linarith [A.price.pos s.val])

theorem in_room {b : Trial n} (h : inside A b) (s : Fin (n+1)) :
    arrays A.R b s ∈ A.localStep.room s := by
  induction s using Fin.reverseInduction with
  | last =>
    rw [arrays_last]
    exact A.localStep.startRoom (inside_cell A h _)
  | cast i ih =>
    rw [arrays_step]
    exact A.localStep.stepRoom i _ _ (inside_cell A h _) ih

def consecutive (b : Trial n) : Prop :=
  ∀ j : Fin n, (A.R.step j (b j.succ) (arrays A.R b j.succ)).1 = b j.castSucc

theorem equation {z : ℂ} {b : Trial n} (startAt : b 0 = A.x + z)
    (e : consecutive A b) :
    phi (center A) z (discrepancy A.R A.m) b = b := by
  funext s
  induction s using Fin.induction with
  | zero => simpa [phi,center,centers] using startAt.symm
  | succ i ih =>
    have d : discrepancy A.R A.m b i.val = b i.succ + A.m i.val - b i.castSucc := by
      rw [discrepancy,dif_pos i.isLt,e]
    simp only [phi,center,centers,Fin.val_castSucc] at ih
    simp only [phi,center,centers,Fin.val_succ,Finset.sum_range_succ,d]
    rw [← ih]
    abel

theorem shooting {z : ℂ} (hz : domain A z) {b : Trial n} (hb : inside A b)
    (startAt : b 0 = A.x + z) (e : consecutive A b) : b = fit A z :=
  alone A hz hb (equation A startAt e)

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.inside
#print axioms TargetScheduleSuffix.cell
#print axioms TargetScheduleSuffix.inside_cell
#print axioms TargetScheduleSuffix.in_room
#print axioms TargetScheduleSuffix.consecutive
#print axioms TargetScheduleSuffix.equation
#print axioms TargetScheduleSuffix.shooting
