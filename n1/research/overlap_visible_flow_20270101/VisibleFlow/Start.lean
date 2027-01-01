import VisibleFlow.Origin

/-! The equivariant representative preserves the starting readings exactly on the specified homogeneous space. No assertion of agreement is needed on any other input. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
namespace VisibleFlow

variable {d : ℕ} (A : Start d)

def adjust (h : Ready A) : Start d where
  level := revision A.level h.1
  Ω := A.Ω
  Q := A.Q
  law := A.law
  stencil := A.stencil
  lift := A.lift
  transfer := fun n => complete A.level.tests rawQuarter (A.transfer n)

theorem fourth (x : Raw) :
    (rawQuarter : Module.End ℂ Raw) ((rawQuarter : Module.End ℂ Raw)
      ((rawQuarter : Module.End ℂ Raw) ((rawQuarter : Module.End ℂ Raw) x))) = x :=
  rawQuarter_four x

theorem rotation_at (x : Raw) : rawQuarter x = (rawQuarter : Module.End ℂ Raw) x := rfl

theorem exact_seed {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {X : Type} [AddCommGroup X] [Module ℂ X] (T : Tests X V)
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (G : Module.End ℂ Y) (F : Y →ₗ[ℂ] Responses X)
    (x y : Y) (e : G (G (G (G x))) = x) (a : y = G x) :
    complete T G F y = (period T).act (complete T G F x) :=
  (congrArg (complete T G F) a).trans (complete_turn T G F e).symm

theorem regular (h : Ready A) : (adjust A h).regular := by
  constructor
  · exact aligned A.level h.1
  constructor
  · exact h.2.1
  intro m _ _ x
  exact exact_seed A.level.tests rawQuarter (A.transfer m) x (rawQuarter x) (fourth x) (rotation_at x)

theorem same_seed (h : Ready A) {v : Label} (p : WeightTurn.PureWeight d v) :
    Seen A.level.tests d ((adjust A h).seed d v) (A.seed d v) := by
  have b := (enough A).mp h.2.2
  have g : ∀ w, (rawQuarter : Module.End ℂ Raw) (origin A w) = origin A (lQuarter w) :=
    fun w => (origin_turn A h.2.1 w).symm
  apply retained A.level.tests rawQuarter (A.transfer d) (rawQuarter_four (origin A v))
  · rw [g]
    exact b _ p.phase
  · rw [g,g]
    exact b _ p.phase.phase
  · rw [g,g,g]
    exact b _ p.phase.phase.phase

theorem same_match (h : Ready A) {v : Label} (p : WeightTurn.PureWeight d v)
    (y : Inputs Field true d) :
    A.matches d v y ↔ (adjust A h).matches d v y := by
  have b := ((unchanged_columns A.level h.1).full le_rfl).span y
  unfold LevelFlow.Start.matches
  rw [show readings A.level.tests.read true d (spanMap A.level.columns true d y) =
      readings (adjust A h).level.tests.read true d
        (spanMap (adjust A h).level.columns true d y) from b,
    show readings A.level.tests.read true d (A.seed d v) =
      readings (adjust A h).level.tests.read true d ((adjust A h).seed d v) from
      (same_seed A h p).symm]

theorem only_fit (h : Ready A) {v : Label} (p : WeightTurn.PureWeight d v)
    (y : Inputs Field true d) :
    A.matches d v y ↔ y = A.e d v := by
  have u := (same_match A h p y).trans ((adjust A h).unique (regular A h) le_rfl v y)
  have k := ((unchanged_columns A.level h.1).full (b := true) le_rfl)
  have r : A.e d v = (adjust A h).e d v := by
    have t := (same_seed A h p).symm
    exact k.fit_at le_rfl t
  rw [r]
  exact u

end VisibleFlow

#print axioms VisibleFlow.fourth
#print axioms VisibleFlow.rotation_at
#print axioms VisibleFlow.exact_seed
#print axioms VisibleFlow.regular
#print axioms VisibleFlow.same_seed
#print axioms VisibleFlow.same_match
#print axioms VisibleFlow.only_fit
