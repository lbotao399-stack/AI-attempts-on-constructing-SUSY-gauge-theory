import ChargeLimit.FastBounds

/-! Tile and shift the actual joint grid. There are no cells outside
the fundamental domain and no periodic extension of the test. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {d j m : ℕ} {K R : ℝ} {f : 𝓢(Points k,ℂ)} {u : Points k}

def offset (N : ℕ+) (a : ℝ) (f : 𝓢(Points k,ℂ)) (u : Points k) : ℂ :=
  quadrature N a (fun y => f (y+u))

def tiled (N : ℕ+) (a : ℝ) (f : 𝓢(Points k,ℂ)) (u y : Points k) : ℂ :=
  ∑ x : Fin k → Lattice N, (cell a (sample a x)).indicator (fun z => f (z+u)) y

lemma tiled_integrable (N : ℕ+) (a : ℝ) (f : 𝓢(Points k,ℂ)) (u : Points k) :
    Integrable (tiled N a f u) :=
  integrable_finsetSum _ fun _ _ =>
    ((integrable f).comp_add_right u).indicator (cell_measurable _ _)

lemma tiled_eq (ha : 0 < a) (f : 𝓢(Points k,ℂ)) (u : Points k)
    {x : Fin k → Lattice N} {y : Points k} (hx : y ∈ cell a (sample a x)) :
    tiled N a f u y = f (y+u) := by
  rw [tiled,Finset.sum_eq_single_of_mem x (Finset.mem_univ _),indicator_of_mem hx]
  intro z _ hz
  exact indicator_of_notMem (fun h' => hz (unique ha h' hx)) _

lemma tiled_zero (N : ℕ+) (a : ℝ) (f : 𝓢(Points k,ℂ)) (u : Points k) {y : Points k}
    (hx : ∀ x : Fin k → Lattice N, y ∉ cell a (sample a x)) : tiled N a f u y = 0 :=
  Finset.sum_eq_zero fun x _ => indicator_of_notMem (hx x) _

lemma cell_add (a : ℝ) (p y : Points k) : p + y ∈ cell a p ↔ y ∈ cell a 0 := by
  simp only [mem_cell,mem_box,Pi.add_apply,Pi.zero_apply,PiLp.add_apply,PiLp.zero_apply,
    le_add_iff_nonneg_right,add_lt_add_iff_left,zero_add]

lemma shift_cell (a : ℝ) (f : 𝓢(Points k,ℂ)) (p u : Points k) :
    (∫ h, (cell a 0).indicator (fun h => f (p + (u+h))) h) =
      ∫ y, (cell a p).indicator (fun y => f (y+u)) y := by
  rw [← integral_add_left_eq_self ((cell a p).indicator (fun y => f (y+u))) p]
  apply integral_congr_ae
  filter_upwards with h
  by_cases he : h ∈ cell a 0
  · rw [indicator_of_mem he,indicator_of_mem ((cell_add a p h).mpr he),add_assoc,add_comm h]
  rw [indicator_of_notMem he,indicator_of_notMem (mt (cell_add a p h).mp he)]

end ChargeLimit.Cubes
