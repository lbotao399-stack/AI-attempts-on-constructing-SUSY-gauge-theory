import XuGap.ForwardSelect

/-!
# One path sum with masks, fitted wave normalization and finite branch data
-/

noncomputable section
open MeasureTheory
open scoped BigOperators Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure.Occupied XuGap.OriginalMeasure.Occupied.Mass
namespace XuGap.Forward

variable {Ω I L : Type} [MeasurableSpace Ω] [Fintype I] [MeasurableSpace I]
    [MeasurableSingletonClass I] [Fintype L]
    {m n k : ℕ} (U : Ω → Config k)
    (p : Site m → Site n → L → I → Route k)
    (s : Ω → Site m → Site n → L → I)
    (w : Ω → Site m → Site n → L → ℝ)

def pathSum (z : ℝ) (ω : Ω) : Stencil m n := fun i j =>
  Real.exp (z/2) * ∑ e : L, w ω i.1 j.1 e *
    signedColour (p i.1 j.1 e (s ω i.1 j.1 e)) i.2 j.2 (U ω)

variable (hu : Measurable U)
    (hs : ∀ i j e, Measurable fun ω => s ω i j e)
    (hw : ∀ i j e, Limited fun ω => (w ω i j e : ℂ))
include hu hs hw

theorem path_bound (z : ℝ) (i : Space m) (j : Space n) :
    Limited fun ω => (pathSum U p s w z ω i j : ℂ) := by
  simp only [pathSum,Complex.ofReal_mul,Complex.ofReal_sum]
  apply (limited_const _).times
  exact limited_sum _ _ fun e => (hw i.1 j.1 e).times
    (branch_limited hu (hs i.1 j.1 e) (p i.1 j.1 e) i.2 j.2)

theorem path_transport (z : ℝ) :
    Transport (fun ω => spinBlind (pathSum U p s w z ω)) :=
  from_stencil (path_bound U p s w hu hs hw z)

omit hu hs hw in
theorem finite_masks {D : Type} [Fintype D] [MeasurableSpace D] [MeasurableSingletonClass D]
    {a : Ω → D} (ha : Measurable a) (q : D → ℝ) :
    Limited (fun ω => (q (a ω) : ℂ)) :=
  choose_limited (f := fun _ i => (q i : ℂ)) ha (fun i => limited_const (q i : ℂ))

#print axioms XuGap.Forward.pathSum
#print axioms XuGap.Forward.path_bound
#print axioms XuGap.Forward.path_transport
#print axioms XuGap.Forward.finite_masks

end XuGap.Forward
