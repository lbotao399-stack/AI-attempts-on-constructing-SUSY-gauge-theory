import ChargeLimit.Demands

/-! Finite simultaneous satisfiability. The tests to be imposed form
one set, chosen before the finite sublist. The box may depend on that
sublist. In particular no limit or single-regulator claim is hidden
in the definition of passing one test. -/
noncomputable section
open Paper Filter
namespace ChargeLimit.Feasibility
open Physical Ordered Reflection Reconstruction Coordinates Rotation GNS
variable {B : TestFamily}

def holds (C : Choice) (x : Box) : Demand B → Prop
  | .scale r => x.a < node r ∧ (r:ℝ) ≤ (x.N:ℝ) * x.a ∧ (r:ℝ) ≤ x.β
  | .distribution l n J M => Ordered.Panel.Check x.N x.a (x.table C.c) l n J M
  | .frequency l J M s a r =>
    ‖mix s (coefficients s a) (response (x.table C.c) l)‖ ≤
      Reconstruction.cost (control _ J M) (mix s (coefficients s a) (vector l)) + node r
  | .reflection F r =>
    -node r ≤ (F.val (x.table C.c)).re ∧ |(F.val (x.table C.c)).im| ≤ node r
  | .rotation _ _ p r t =>
    chartError p.val.val.1 p.val.val.2 (x.table C.c) t ≤ node r
  | .row l M d u r n j t =>
    evaluate C.P (residual B l M d u n j) (x.table C.c) t ≤ node r
  | .clock r t => evaluate C.P (clockError C.z C.y) (x.table C.c) t ≤ node r
  | .ward i b r t => evaluate C.P (wardError B C.z C.y C.w i b) (x.table C.c) t ≤ node r
  | .pair r q =>
    ‖Free.normPair (x.table C.c) C.g (C.r q) (C.d q) - Free.mean C.g‖ ≤ node r
  | .double j r q =>
    (Free.normDouble (x.table C.c) C.g (C.r q) (C.d q) j).re ≤ (Free.doubleMean C.g j).re + node r

structure Complete (S : Set (Demand B)) : Prop where
  scaling : ∀ r, Demand.scale r ∈ S
  panels : ∀ {k} (l : Fin k → Paper.Field) n, ∃ J M, Demand.distribution l n J M ∈ S
  envelope : ∀ {k} (l : Fin k → Paper.Field), ∃ J M, ∀ s a r, Demand.frequency l J M s a r ∈ S
  reflection : ∀ F r, Demand.reflection F r ∈ S
  charts : ∀ k, ∃ n, ∀ p r, ∃ᶠ t in atTop, Demand.rotation k n p r t ∈ S
  projection : ∀ {k} (l : Fin k → Paper.Field), ∃ M d, ∀ u r, ∃ n j,
    ∃ᶠ t in atTop, Demand.row l M d u r n j t ∈ S
  vacuum : ∀ r, ∃ᶠ t in atTop, Demand.clock r t ∈ S
  equations : ∀ i b r, ∃ᶠ t in atTop, Demand.ward i b r t ∈ S
  pair : ∀ r, ∀ᶠ q in atTop, Demand.pair r q ∈ S
  double : ∀ᶠ j in atTop, ∀ r, ∀ᶠ q in atTop, Demand.double j r q ∈ S

def Feasible (B : TestFamily) (C : Choice) : Prop :=
  ∃ S : Set (Demand B), Complete S ∧
    ∀ F : Finset (Demand B), (F : Set (Demand B)) ⊆ S → ∃ x : Box, ∀ q ∈ F, holds C x q

def achieved (B : TestFamily) (C : Choice) (u : ℕ → Box) : Set (Demand B) :=
  {q | ∀ᶠ m in atTop, holds C (u m) q}

end ChargeLimit.Feasibility
