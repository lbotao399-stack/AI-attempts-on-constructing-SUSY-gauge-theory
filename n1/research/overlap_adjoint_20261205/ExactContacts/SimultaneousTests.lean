import ExactContacts.ExponentialMass
import ExactContacts.MassTests

/-!
# Lower and upper tests for the same physical readings
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open XuGap.ActualFiniteSU2OverlapU01 LatticeGap LatticeGap.Xi
open Marked MagneticVacuum
variable {P : Programme} (X : Xi.Auxiliary P)
  (F : ℕ → ℕ → GoT.Test → GoT.Test → ℝ)

def PhysicalTests : Prop :=
  (Signal X ↔ ∃ f g : GoT.Test, ExactContacts.Marked.Profiles X.d f g ∧ ∃ b : ℝ, 0 < b ∧
    Rectangles fun i N => b ≤ F i N f g) ∧
  (LatticeDag.Xi.TwistedPair X ↔ ∃ b : ℝ, 0 < b ∧
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, b ≤ F i N X.f X.g) ∧
  ((∀ f g : GoT.Test, SepP X.d [f,g] →
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.pair i N f g‖ ≤ C) ↔
   (∀ f g : GoT.Test, ExactContacts.Marked.Profiles X.d f g →
    ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, F i N f g ≤ C))

theorem comparable_tests (h : Comparable X F) : PhysicalTests X F := by
  refine ⟨⟨?_,?_⟩,?_,⟨?_,?_⟩⟩
  · intro s
    obtain ⟨j,b,u,r⟩ := (signal_iff_probe X).mp s
    refine ⟨_,_,probes j,b/2,half_pos u,eventually_rect r ?_⟩
    filter_upwards [eventually_matched X,h (probes j)] with i a e
    filter_upwards [e] with N z
    intro v
    exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
      (((pair_lower_iff N a (probes j) b).mpr v).trans z.1)
  · rintro ⟨f,g,t,b,u,r⟩
    refine signal_lower (eventually_matched X) t (half_pos u) (eventually_rect r ?_)
    filter_upwards [eventually_matched X,h t] with i a e
    filter_upwards [e] with N z
    intro v
    exact (pair_lower_iff N a t _).mp ((div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
      (v.trans z.2))
  · rw [original_iff]
    constructor <;> rintro ⟨b,u,r⟩ <;> refine ⟨b/2,half_pos u,?_⟩ <;>
      filter_upwards [r,eventually_matched X,h (original_profiles X)] with i k a e <;>
      filter_upwards [k,e] with N v z
    · exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
        (((pair_lower_iff N a (original_profiles X) b).mpr v).trans z.1)
    exact (pair_lower_iff N a (original_profiles X) _).mp
      ((div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr (v.trans z.2))
  · intro y f g t
    obtain ⟨C,v⟩ := y f g t.sep
    refine ⟨2*C,?_⟩
    filter_upwards [v,h t] with i b e
    filter_upwards [b,e] with N u z
    exact z.2.trans (mul_le_mul_of_nonneg_left u (by norm_num))
  intro y f g s
  obtain ⟨j,d,v⟩ := cofinal (LatticeDag.Split.isOpen_cube _)
    (LatticeDag.Split.isOpen_apart X.d_pos) s
  obtain ⟨C,w⟩ := y _ _ (probes j)
  refine ⟨2*C,?_⟩
  filter_upwards [w,eventually_matched X,h (probes j)] with i b a e
  filter_upwards [b,e] with N u z
  exact (pair_domination N a s (probes j) d v).trans
    (z.1.trans (mul_le_mul_of_nonneg_left u (by norm_num)))

theorem exponential_tests :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ {P : Programme} (X : Xi.Auxiliary P) (m : ℕ → ℕ → ℝ),
    (∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 ≤ m i N ∧ m i N ≤ r^((X.size N)^4)) →
    PhysicalTests X (fun i N f g => (massivePair X i N f g (m i N)).re) := by
  obtain ⟨r,h,k,t⟩ := volume_comparison
  exact ⟨r,h,k,fun X m e => comparable_tests X _ (t X m e)⟩

end ExactContacts.Radial
