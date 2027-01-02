import SelectedSector.ChiralPoint
import SelectedSector.SlabFormula

/-! The chiral scalar is already read on a pair of disjoint
Euclidean slabs, with no shrinking-support or large-time limit.
All four exterior and interior waits are retained. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable (R : Primary D W L J)

variable [Countable J] {i : Bool × W} {ξ : ℂ}

omit [CompleteSpace H] in
theorem heat_left {u : H} (hu : S.cut 0 u = u) {t : ℝ} (ht : 0 ≤ t) (v : H) :
    ⟪u,originalU06HeatOp851 S t v⟫_ℂ = ⟪u,v⟫_ℂ :=
  (originalU06Heat_self851 ht u v).symm.trans (congrArg (fun z => ⟪z,v⟫_ℂ) (heat_fixed hu ht))

omit [CompleteSpace H] in
theorem heat_twice {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (v : H) :
    originalU06HeatOp851 S t (originalU06HeatOp851 S r v) =
      originalU06HeatOp851 S (t+r) v := by
  rw [originalU06HeatOp_add851 S ht hr]
  rfl

theorem Primary.shifted_pair (hc : Chiral R.fields i) (hv : PairValue R.fields i ξ)
    (h : ℕ) (a b : Node (Bool × W)) (ha : a.i = i) (hb : b.i = i) (x y : Momentum) :
    ⟪(R.Ω:H),a.shifted R.M h x (b.shifted R.M h y R.Ω)⟫_ℂ = ξ := by
  have steps (k) : euclideanStep S k = originalU06HeatOp851 S k := rfl
  simp only [Node.shifted,ContinuousLinearMap.mul_apply,steps,delay,ha,hb]
  rw [heat_left R.ground (Nat.cast_nonneg _),heat_left R.ground (le_max_right _ _),
    heat_fixed R.ground (Nat.cast_nonneg _),heat_fixed R.ground (le_max_right _ _),
    heat_twice (Nat.cast_nonneg _) (le_max_right _ _),
    heat_twice (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (le_max_right _ _)),
    heat_twice (le_max_right _ _) (add_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Nat.cast_nonneg _) (le_max_right _ _)))]
  exact R.point_pair hc hv (half_pos (originalWordHeatTime_pos851 h))
    (add_nonneg (le_max_right _ _) (add_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Nat.cast_nonneg _) (le_max_right _ _)))) _ _

#print axioms XuGap.SelectedSector.heat_left
#print axioms XuGap.SelectedSector.heat_twice
#print axioms XuGap.SelectedSector.Primary.shifted_pair
end XuGap.SelectedSector
