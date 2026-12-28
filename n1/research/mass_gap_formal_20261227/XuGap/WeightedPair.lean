import XuGap.ChartTurnPair
import XuGap.InnerRadial

/-!
# The weight of the rescaled pair is the sum of the factor weights
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
variable (C : MultipletChart Z F) (e : GapScale) {x y : Spatial}

variable {C} {a b a' b' : V} {x' y' : Spatial} {g : Λ} {z w : ℂ}
  {p q : Bool} {u v : WeylPair} {i j : ℝ} {T : SpinFrame Z u v}

theorem MultipletChart.scaledPair_as (k : x ≠ -x) (Δ : ℝ)
    (s : SingleParity F p a) (t : SingleParity F q b) :
    C.scaledPair x a b Δ e = (↑(((e:ℝ)⁻¹)^Δ) : ℂ) • C.pair e k a b :=
  funext fun c => C.scaledPair_eq e s t k Δ c

theorem SpinFrame.component.pair (ha : T.component C i a a') (hb : T.component C j b b')
    (k : T.separation x y) (hx : x ≠ 0)
    (s : SingleParity F p a) (t : SingleParity F q b)
    (s' : SingleParity F p a') (t' : SingleParity F q b')
    (Δ : ℝ) :
    T.weight (i+j) (C.scaledPair x a b Δ) (C.scaledPair y a' b' Δ) := by
  have h : x ≠ -x := by simpa only [one_smul] using two_sites zero_lt_one hx
  have h' : y ≠ -y := by simpa only [one_smul] using two_sites zero_lt_one (k.nonzero hx)
  intro e E
  rw [C.scaledPair_as e h Δ s t,C.scaledPair_as e h' Δ s' t',boostFactor_add]
  intro c d r₁ r₂ hc hd h₁ h₂ h₃ h₄
  exact SliceTurn.scale (PointTurn.pair e (ha E) (hb E) (boostFactor_ne _ _) (boostFactor_ne _ _)
    s t (k E) (k.neg E) h h') (↑(((e:ℝ)⁻¹)^Δ) : ℂ) hc hd h₁ h₂ h₃ h₄

#print axioms XuGap.MultipletChart.scaledPair_as
#print axioms XuGap.SpinFrame.component.pair

end XuGap
