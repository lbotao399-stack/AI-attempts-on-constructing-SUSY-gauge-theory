import ExactContacts.MassCompare
import ExactContacts.Surviving

/-!
# One positive mass for detection, the prescribed pair and all complex upper tests
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open MagneticVacuum
variable {P : Programme} (X : Xi.Auxiliary P)

def MassiveMargin : Prop :=
  ∃ f g : GoT.Test, Profiles X.d f g ∧ ∃ b : ℝ, 0 < b ∧ Rectangles fun i N =>
    b ≤ (massivePair X i N f g (smallMass (X.size N))).re

def MassiveBound : Prop :=
  ∀ f g : GoT.Test, Profiles X.d f g → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    (massivePair X i N f g (smallMass (X.size N))).re ≤ C

theorem signal_iff_massive : Signal X ↔ MassiveMargin X := by
  constructor
  · intro s
    obtain ⟨j,b,h,r⟩ := (signal_iff_probe X).mp s
    refine ⟨_,_,probes j,b/2,half_pos h,eventually_rect r ?_⟩
    filter_upwards [eventually_matched X,mass_compare (X:=X) (probes j)] with i a e
    filter_upwards [e] with N z
    intro u
    exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
      (((pair_lower_iff N a (probes j) b).mpr u).trans (z _ (mass_interval _).1.le le_rfl).1)
  rintro ⟨f,g,t,b,h,r⟩
  refine signal_lower (eventually_matched X) t (half_pos h) (eventually_rect r ?_)
  filter_upwards [eventually_matched X,mass_compare t] with i a e
  filter_upwards [e] with N z
  intro u
  exact (pair_lower_iff N a t _).mp ((div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
    (u.trans (z _ (mass_interval _).1.le le_rfl).2))

theorem original_iff_massive :
    LatticeDag.Xi.TwistedPair X ↔ ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      b ≤ (massivePair X i N X.f X.g (smallMass (X.size N))).re := by
  rw [original_iff]
  constructor <;> rintro ⟨b,h,r⟩ <;> refine ⟨b/2,half_pos h,?_⟩ <;>
    filter_upwards [r,eventually_matched X,mass_compare (original_profiles X)] with i k a e <;>
    filter_upwards [k,e] with N u z
  · exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
      (((pair_lower_iff N a (original_profiles X) b).mpr u).trans
        (z _ (mass_interval _).1.le le_rfl).1)
  exact (pair_lower_iff N a (original_profiles X) _).mp
    ((div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
      (u.trans (z _ (mass_interval _).1.le le_rfl).2))

theorem pairs_iff_massive :
    (∀ f g : GoT.Test, SepP X.d [f,g] →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.pair i N f g‖ ≤ C) ↔ MassiveBound X := by
  constructor
  · intro h f g t
    obtain ⟨C,v⟩ := h f g t.sep
    refine ⟨2*C,?_⟩
    filter_upwards [v,mass_compare t] with i b e
    filter_upwards [b,e] with N u z
    exact (z _ (mass_interval _).1.le le_rfl).2.trans
      (mul_le_mul_of_nonneg_left u (by norm_num))
  intro h f g s
  obtain ⟨j,d,v⟩ := cofinal (LatticeDag.Split.isOpen_cube _)
    (LatticeDag.Split.isOpen_apart X.d_pos) s
  obtain ⟨C,w⟩ := h _ _ (probes j)
  refine ⟨2*C,?_⟩
  filter_upwards [w,eventually_matched X,mass_compare (X:=X) (probes j)] with i b a e
  filter_upwards [b,e] with N u z
  exact (pair_domination N a s (probes j) d v).trans
    ((z _ (mass_interval _).1.le le_rfl).1.trans (mul_le_mul_of_nonneg_left u (by norm_num)))

end ExactContacts.Marked
