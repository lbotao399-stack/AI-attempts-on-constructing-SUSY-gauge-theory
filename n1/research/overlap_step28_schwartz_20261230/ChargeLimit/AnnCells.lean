import ChargeLimit.AnnFourth

/-! Disjoint half-open AP cells of volume one, with their actual centered labels. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Annulus

variable {i j : Fin 4} {R : ℝ} {x : Space}
open Propagator (label momentum)
variable {N : ℕ+} {k l : Lattice N}

def index (k : Lattice N) : Space :=
  WithLp.toLp 2 fun i => ((label (k i) : ℝ) + 1/2)

def window (k : Lattice N) : Set Dispersion.Momentum :=
  Set.univ.pi (fun i => Set.Ico (label (k i) : ℝ) ((label (k i) : ℝ) + 1))

def cell (k : Lattice N) : Set Space := WithLp.ofLp ⁻¹' window k

def boxes (N : ℕ+) : Set Space := ⋃ k : Lattice N, cell k

lemma window_meas (k : Lattice N) : MeasurableSet (window k) :=
  (measurableSet_pi (Set.countable_univ : (univ : Set (Fin 4)).Countable)).mpr
    (Or.inl fun _ _ => measurableSet_Ico)

lemma cell_meas (k : Lattice N) : MeasurableSet (cell k) :=
  (window_meas k).preimage (PiLp.volume_preserving_ofLp (Fin 4)).measurable

lemma boxes_meas (N : ℕ+) : MeasurableSet (boxes N) := MeasurableSet.iUnion cell_meas

lemma unit_volume (k : Lattice N) : volume (cell k) = 1 := by
  rw [cell,(PiLp.volume_preserving_ofLp (Fin 4)).measure_preimage (window_meas k).nullMeasurableSet,
    window,volume_pi_pi]
  simp [Real.volume_Ico]

lemma inside (h : x ∈ cell k) (i : Fin 4) :
    (label (k i) : ℝ) ≤ x i ∧ x i < (label (k i) : ℝ) + 1 := h i (mem_univ _)

lemma floor_mem (h : x ∈ cell k) (i : Fin 4) : ⌊x i⌋ = label (k i) :=
  Int.floor_eq_iff.mpr (inside h i)

lemma disjoint (N : ℕ+) : Pairwise (Function.onFun Disjoint (cell (N:=N))) := by
  intro k l he
  apply Set.disjoint_left.mpr
  intro x hk hl
  apply he
  funext i
  rw [← Propagator.label_mod (k i),← Propagator.label_mod (l i),← floor_mem hk i,← floor_mem hl i]

end ChargeLimit.Annulus
