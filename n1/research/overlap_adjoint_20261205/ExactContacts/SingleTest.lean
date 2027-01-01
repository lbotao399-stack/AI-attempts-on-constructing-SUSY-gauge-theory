import ExactContacts.TailFloor
import ExactContacts.Surviving

/-!
# The same determinant strength works for every separation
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

theorem away_anti (i N : ℕ) {r s : ℝ} (h : r ≤ s) :
    awayMass X i N s ≤ awayMass X i N r := by
  unfold awayMass
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases a : s ≤ radius x y
  · rw [if_pos a,if_pos (h.trans a)]
  rw [if_neg a]
  split
  · exact site_nonneg _ _ _ _ _
  exact le_rfl

theorem one_source :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ r : ℝ, 0 < r →
      awayMass X i N r ≤ singleTail X r i N ∧
      singleTail X r i N ≤ 2 * awayMass X i N (min R r) := by
  obtain ⟨R,p,h⟩ := strength_tail X
  refine ⟨R,p,?_⟩
  filter_upwards [P.tr.side_lim.eventually_ge_atTop (2*X.d)] with i b
  filter_upwards [h 1 one_pos,running_ceiling X i] with N a t
  intro r l
  obtain ⟨v,w⟩ := a i b t r l
  rw [one_pow,one_mul] at w
  exact ⟨v,by rw [two_mul]; exact w.trans (add_le_add (away_anti X i N (min_le_right R r))
    (away_anti X i N (min_le_left R r)))⟩

def SingleMargin : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ, 0 < b ∧ Rectangles fun i N => b ≤ singleTail X r i N

def SingleBound : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, singleTail X r i N ≤ C

theorem signal_iff_single : Signal X ↔ SingleMargin X := by
  obtain ⟨R,p,e⟩ := one_source X
  rw [signal_iff_tail]
  constructor
  · rintro ⟨r,a,b,u,t⟩
    refine ⟨r,a,b,u,eventually_rect t ?_⟩
    exact e.mono fun i w => w.mono fun N v h =>
      ((away_lower_iff X i N r b).mpr h).trans (v r a).1
  rintro ⟨r,a,b,u,t⟩
  refine ⟨min R r,lt_min p a,b/2,half_pos u,eventually_rect t ?_⟩
  exact e.mono fun i w => w.mono fun N v h => (away_lower_iff X i N _ _).mp
    ((div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr (h.trans (v r a).2))

theorem pairs_iff_single :
    (∀ f g : GoT.Test, SepP X.d [f,g] →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.pair i N f g‖ ≤ C) ↔ SingleBound X := by
  obtain ⟨R,p,e⟩ := one_source X
  rw [pairs_iff_tail]
  constructor
  · intro h r a
    obtain ⟨C,t⟩ := h (min R r) (lt_min p a)
    refine ⟨2*C,?_⟩
    filter_upwards [t,e] with i w u
    filter_upwards [w,u] with N v z
    refine (z r a).2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rwa [away_formula,div_le_iff₀ (original_pos X i N)]
  intro h r a
  obtain ⟨C,t⟩ := h r a
  refine ⟨C,?_⟩
  filter_upwards [t,e] with i w u
  filter_upwards [w,u] with N v z
  have b := (z r a).1.trans v
  rwa [away_formula,div_le_iff₀ (original_pos X i N)] at b

end ExactContacts.Marked
