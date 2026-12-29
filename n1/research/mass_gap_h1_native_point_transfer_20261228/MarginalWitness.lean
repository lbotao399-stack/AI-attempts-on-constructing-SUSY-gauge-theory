import D4Bridge.MarginalReading
import ScatterDichotomy

/-! Choose the profiles before any period, cutoff, local comparison, or scalar. The finite lower bound is recorded separately from its possible uniform persistence. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open XuGap.MagneticGrid
open XuGap.MagneticMixedDerivatives947 (MagCoord)

variable {S : MagneticScales} {f g : MagCoord → ℝ}
    {ι : Type*} {s : Filter ι} {D : ι → Micro S} {ξ : ℂ}

def recurringWeight (D : ι → Micro S) (s : Filter ι) (f g : MagCoord → ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ᶠ t in s, r ≤ commonWeight (D t) f g

theorem recurring_iff_escape [s.NeBot]
    (e : ∀ᶠ t in s, Even (D t).side) (h : shortValue D s ξ)
    (u : cutProfiles f g) (v : commonBox f g) (p : 0 < profileValue S f g) :
    recurringWeight D s f g ↔ originalEscape D s :=
  (common_weight_iff e h u v p).1.symm.trans (scalar_escape_iff e h).2

theorem fixed_profiles (z : PatchChoice) :
    ∃ (f g : MagCoord → ℝ) (ε : ℝ) (M J : ℕ), cutProfiles f g ∧ commonBox f g ∧
      0 < ε ∧ 0 < M ∧ (∀ S : MagneticScales, 0 < profileValue S f g) ∧
      (∀ S : MagneticScales, ∀ Y : Boxes S, ∀ l j, J ≤ j →
        let b := Y.fixed l j
        0 < localFloor b z M ε ∧ localFloor b z M ε ≤ commonWeight b f g) ∧
      (∀ (S : MagneticScales) (D : ι → Micro S) (s : Filter ι) [s.NeBot] (ξ : ℂ),
        (∀ᶠ t in s, Even (D t).side) → shortValue D s ξ →
        ((0 < ξ.re ↔ recurringWeight D s f g) ∧
         (recurringWeight D s f g ↔ originalEscape D s))) := by
  obtain ⟨f,g,_,_,ε,M,J,u,v,_,he,hm,p,a⟩ := short_finite_witness z
  refine ⟨f,g,ε,M,J,u,v,he,hm,p,?_,?_⟩
  · intro S Y l j hj
    obtain ⟨t,k,_⟩ := a S Y l j hj
    exact ⟨t,k.trans (common_weight_bounds (fixed_even Y l j)
      u.1.continuous u.2.1.continuous u.2.2.2.2.1 u.2.2.2.2.2.1).1⟩
  intro S D s _ ξ e h
  exact ⟨(common_weight_iff e h u v (p S)).1, recurring_iff_escape e h u v (p S)⟩

#print axioms XuGap.NativeSchwartz.recurringWeight
#print axioms XuGap.NativeSchwartz.recurring_iff_escape
#print axioms XuGap.NativeSchwartz.fixed_profiles
end XuGap.NativeSchwartz
