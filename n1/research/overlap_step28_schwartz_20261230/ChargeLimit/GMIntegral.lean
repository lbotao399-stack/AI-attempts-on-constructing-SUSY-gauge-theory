import ChargeLimit.GMFields

/-! Exact integral identities in mesh coordinates with the closed Brillouin cube and the half-open momentum cells kept separate. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.MeshLimit

open Annulus (axis index cell boxes)
open Screening (mesh mesh_pos)
open FiniteDet (momentum corner)
variable {i j : Fin 4} {r s t l h g μ L C D δ : ℝ} {x y u v w : Space}
  {p : Base} {N : ℕ+} {k : Lattice N}
open FiniteScreen (center period_pos real_top mesh_limit eventually_four)
variable {m R : ℝ}

def gridPart (N : ℕ+) (i j : Fin 4) (m : ℝ) :=
  (boxes N).indicator (fun x => value i j m (mesh N) (sample x))

def cubePart (N : ℕ+) (i j : Fin 4) (m : ℝ) :=
  (rect N).indicator (coefficient i j (mesh N) m)

def length (N : ℕ+) (m : ℝ) := (mesh N * m)⁻¹

lemma length_pos (N : ℕ+) (hm : 0 < m) : 0 < length N m :=
  inv_pos.mpr (mul_pos (mesh_pos N) hm)

lemma cube_eq (N : ℕ+) (i j : Fin 4) (m : ℝ) :
    cubePart N i j m = scaled (mesh N) (zone.indicator (raw i j (length N m))) := by
  ext x
  rw [cubePart,scaled]
  by_cases h : mesh N • x ∈ zone
  · rw [Set.indicator_of_mem (show x ∈ rect N from h),Set.indicator_of_mem h,raw,
      length,one_div,inv_inv,raw_entry (mesh_pos N).ne']
    field_simp [(mesh_pos N).ne']
  rw [Set.indicator_of_notMem (show x ∉ rect N from h),Set.indicator_of_notMem h,mul_zero]

lemma cube_int (N : ℕ+) (i j : Fin 4) (hm : 0 < m) : Integrable (cubePart N i j m) := by
  rw [cube_eq]
  exact scaled_int ((raw_int i j (length_pos N hm)).integrable_indicator zone_meas) (mesh_pos N)

lemma grid_int (N : ℕ+) (i j : Fin 4) (m : ℝ) : Integrable (gridPart N i j m) :=
  (FiniteScreen.centers_int (fun x => value i j m (mesh N) (x-corner)) N).integrable_indicator
    (Annulus.boxes_meas N)

lemma low_int (N : ℕ+) (i j : Fin 4) (hm : 0 < m) : Integrable (low N i j m) := by
  have hg : IntegrableOn (fun x => value i j m (mesh N) (sample x)) (boxes N) :=
    FiniteScreen.centers_int (fun x => value i j m (mesh N) (x-corner)) N
  have hc := (integrable_indicator_iff (rect_meas N)).mp (cube_int N i j hm)
  exact ((hg.mono_set inter_subset_left).sub (hc.mono_set inter_subset_right)).integrable_indicator
    ((Annulus.boxes_meas N).inter (rect_meas N))

lemma grid_sum (N : ℕ+) (i j : Fin 4) (m : ℝ) :
    (∫ x, gridPart N i j m x) =
      ∑ k : Lattice N, value i j m (mesh N) (index k - corner) := by
  rw [gridPart,integral_indicator (Annulus.boxes_meas N)]
  exact FiniteScreen.centers_sum (fun x => value i j m (mesh N) (x-corner)) N

lemma cube_integral (N : ℕ+) (i j : Fin 4) (m : ℝ) :
    (∫ x, cubePart N i j m x) / zoneVolume = reference i j (length N m) := by
  rw [cube_eq,scaled_integral (mesh_pos N),integral_indicator zone_meas]
  rfl

end ChargeLimit.VectorLoop.MeshLimit
