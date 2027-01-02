import ExactContacts.RelativeLimit
import ExactContacts.SimultaneousTests

/-!
# Simultaneous stability of the signal, the prescribed pair, and the separated upper test
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb
namespace TiltLaw

variable {P : Bool} (l : TiltLaw n P) {x y h : ℝ}

open scoped ComplexOrder
variable {Q : Programme} {X : Auxiliary Q} {f g : GoT.Test} {i N : ℕ}

open MagneticVacuum

theorem bounded_tests {B : ℝ} (p : 0 < B)
    (F : ℕ → ℕ → GoT.Test → GoT.Test → ℝ)
    (h : ∀ {f g : GoT.Test}, Marked.Profiles X.d f g →
      ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      ‖X.pair i N f g‖ ≤ B * F i N f g ∧ F i N f g ≤ B * ‖X.pair i N f g‖) :
    PhysicalTests X F := by
  have a := comparable_tests X (fun i N f g => ‖X.pair i N f g‖) (by
    intro f g _
    exact .of_forall fun i => .of_forall fun N => by
      dsimp only
      constructor <;> linarith only [norm_nonneg (X.pair i N f g)])
  unfold PhysicalTests at a ⊢
  rw [a.1,a.2.1,a.2.2]
  refine ⟨?_,?_,?_⟩
  · constructor <;> rintro ⟨f,g,v,b,u,j⟩ <;>
      refine ⟨f,g,v,b/B,div_pos u p,eventually_rect j ?_⟩ <;>
      filter_upwards [h v] with i m <;> filter_upwards [m] with N e <;>
      intro w <;> apply (div_le_iff₀' p).mpr
    · exact w.trans e.1
    exact w.trans e.2
  · constructor <;> rintro ⟨b,u,j⟩ <;> refine ⟨b/B,div_pos u p,?_⟩ <;>
      filter_upwards [h (original_profiles X),j] with i m v <;>
      filter_upwards [m,v] with N e w <;> apply (div_le_iff₀' p).mpr
    · exact w.trans e.1
    exact w.trans e.2
  constructor <;> intro j f g v <;> obtain ⟨b,r⟩ := j f g v <;> refine ⟨B*b,?_⟩ <;>
    filter_upwards [h v,r] with i m u <;> filter_upwards [m,u] with N e w
  · exact e.2.trans (mul_le_mul_of_nonneg_left w p.le)
  exact e.1.trans (mul_le_mul_of_nonneg_left w p.le)

theorem coupling_tests {K : ℝ} (t : ℕ → ℕ → ℝ)
    (h : ∀ᶠ i in atTop, ∀ᶠ N in atTop, |t i N| * (X.size N:ℝ)^4 ≤ K*Q.tr.β i N) :
    PhysicalTests X (fun i N f g => (magneticPair X i N f g (Q.tr.β i N+(t i N:ℂ))).re) := by
  obtain ⟨B,p,s⟩ := bounded_shift K
  apply bounded_tests p
  intro f g v
  filter_upwards [h,Q.tr.side_lim.eventually_ge_atTop (2*X.d)] with i r d
  filter_upwards [r,s v i d] with N e j
  exact j _ e

end TiltLaw

end ExactContacts.Curvature
