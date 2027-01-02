import Su2Weighted.Slope
import Su2Construction.Hopping

/-! The truncated signed-hop distance to a set works on every thermal torus and for empty sets. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable [NeZero n] {k : ℕ} {x y : Site n}

def Apart (k : ℕ) (X Y : Finset (Site n)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ j, reachable j x y → k ≤ j

theorem attained (k : ℕ) (Y : Finset (Site n)) (x : Site n) :
    ∃ r, r = k ∨ ∃ y ∈ Y, reachable r x y :=
  ⟨k,Or.inl rfl⟩

open scoped Classical in
def distance (k : ℕ) (Y : Finset (Site n)) (x : Site n) : ℕ :=
  Nat.find (attained k Y x)

theorem dist_le (k : ℕ) (Y : Finset (Site n)) (x : Site n) : distance k Y x ≤ k := by
  classical
  exact Nat.find_min' (attained k Y x) (Or.inl rfl)

theorem dist_zero (k : ℕ) (Y : Finset (Site n)) (hy : y ∈ Y) : distance k Y y = 0 := by
  classical
  exact Nat.eq_zero_of_le_zero (Nat.find_min' (attained k Y y) (Or.inr ⟨_,hy,here y 0⟩))

theorem dist_full {X Y : Finset (Site n)} (h : Apart k X Y) (hx : x ∈ X) :
    distance k Y x = k := by
  classical
  refine le_antisymm (dist_le _ _ _) ?_
  rcases Nat.find_spec (attained k Y x) with he|⟨y,hy,hr⟩
  · exact he.ge
  exact h _ hx _ hy _ hr

theorem dist_neighbor (k : ℕ) (Y : Finset (Site n)) (h : reachable 1 x y) :
    distance k Y x ≤ 1 + distance k Y y := by
  classical
  rcases Nat.find_spec (attained k Y y) with he|⟨z,hz,hr⟩
  · change distance k Y y = k at he
    rw [he]
    exact (dist_le _ _ _).trans (Nat.le_add_left _ _)
  exact Nat.find_min' (attained k Y x) (Or.inr ⟨_,hz,h.follow hr⟩)

theorem separator (k : ℕ) (Y : Finset (Site n)) {t : ℝ} (ht : 0 ≤ t) :
    Slope t (fun x => t * (distance k Y x : ℝ)) := by
  intro x μ
  have ha : (distance k Y x : ℝ) ≤ 1 + distance k Y (advance x μ) := by
    exact_mod_cast dist_neighbor k Y (forward x μ)
  have hb : (distance k Y (advance x μ) : ℝ) ≤ 1 + distance k Y x := by
    exact_mod_cast dist_neighbor k Y (backward x μ)
  dsimp only
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left ha ht,mul_le_mul_of_nonneg_left hb ht]

def fibers (X : Finset (Site n)) : Finset (Slot n) := X ×ˢ Finset.univ

omit [NeZero n] in
theorem fiber_size (X : Finset (Site n)) : (fibers X).card = 12 * X.card := by
  simp [fibers,Finset.card_product]
  omega

omit [NeZero n] in
theorem in_fiber {X : Finset (Site n)} {i : Slot n} : i ∈ fibers X ↔ i.1 ∈ X := by
  simp [fibers]

end XuGap.Su2Construction.Weighted
end
