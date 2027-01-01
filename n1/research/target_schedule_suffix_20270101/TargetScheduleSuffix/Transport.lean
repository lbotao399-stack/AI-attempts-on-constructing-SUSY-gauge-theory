import TargetScheduleSuffix.HistoryStep

/-! A suffix comparison by local relations between the two dependent state spaces. Only real inputs and returns in the overlap are compared. The relation may depend on the incoming coupling and on the level. -/

namespace TargetScheduleSuffix
open Paper.Step13TraceCore Paper.Step13ScalarAssembly Paper.Step13DependentLocalReturn
open Paper.Step13DependentLocalFit Paper.Step14DependentHolomorphicFit
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] History.ng History.space History.conj
variable {n K : ℕ} (A : History n) (B : History (K+n))

def up (K : ℕ) (s : Fin (n+1)) : Fin (K+n+1) := ⟨K + s.val,by omega⟩
def later (K : ℕ) (j : Fin n) : Fin (K+n) := ⟨K + j.val,by omega⟩
def tail (K : ℕ) (b : Trial (K+n)) : Trial n := fun s => b (up K s)

structure Relates where
  eqv : (s : Fin (n+1)) → ℂ → A.R.State s → B.R.State (up K s) → Prop
  top : ∀ z : ℂ, z.im = 0 → z ∈ cell A (Fin.last n) → z ∈ cell B (Fin.last (K+n)) →
    eqv (Fin.last n) z (A.R.startup z) (B.R.startup z)
  step : ∀ (j : Fin n) (z : ℂ) (a : A.R.State j.succ) (b : B.R.State (later K j).succ),
    z.im = 0 → z ∈ cell A j.succ → z ∈ cell B (later K j).succ →
    a ∈ A.localStep.room j.succ → b ∈ B.localStep.room (later K j).succ →
    eqv j.succ z a b →
    ∀ y : ℂ, (B.R.step (later K j) z b).1 = y → y.im = 0 →
    y ∈ cell A j.castSucc → y ∈ cell B (later K j).castSucc →
    (A.R.step j z a).1 = y ∧
    eqv j.castSucc y (A.R.step j z a).2.2 (B.R.step (later K j) z b).2.2

variable (r : Relates A B) {b : Trial (K+n)} (ha : inside A (tail K b)) (hb : inside B b)
  (real : ∀ s, (b s).im = 0) (history : consecutive B b)

include ha hb real history in
theorem states (s : Fin (n+1)) :
    r.eqv s (b (up K s)) (arrays A.R (tail K b) s) (arrays B.R b (up K s)) := by
  induction s using Fin.reverseInduction with
  | last =>
    change r.eqv _ _ (arrays _ _ (Fin.last n)) (arrays _ _ (Fin.last (K+n)))
    rw [arrays_last,arrays_last]
    exact r.top _ (real _) (inside_cell A ha _) (inside_cell B hb _)
  | cast i ih =>
    change r.eqv _ _ (arrays _ _ i.castSucc) (arrays _ _ (later K i).castSucc)
    rw [arrays_step,arrays_step]
    exact (r.step i _ _ _ (real _) (inside_cell A ha _) (inside_cell B hb _)
      (in_room A ha _) (in_room B hb _) ih _ (history (later K i)) (real _)
      (inside_cell A ha _) (inside_cell B hb _)).2

include ha hb r real history in
theorem transferred : consecutive A (tail K b) := by
  intro j
  exact (r.step j _ _ _ (real _) (inside_cell A ha _) (inside_cell B hb _)
    (in_room A ha _) (in_room B hb _) (states A B r ha hb real history j.succ) _
    (history (later K j)) (real _) (inside_cell A ha _) (inside_cell B hb _)).1

end
end TargetScheduleSuffix

#print axioms TargetScheduleSuffix.up
#print axioms TargetScheduleSuffix.later
#print axioms TargetScheduleSuffix.tail
#print axioms TargetScheduleSuffix.Relates
#print axioms TargetScheduleSuffix.states
#print axioms TargetScheduleSuffix.transferred
