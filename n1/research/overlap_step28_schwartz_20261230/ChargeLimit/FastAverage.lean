import ChargeLimit.FastShift

/-! Exact averaging over the displacement of the sampling origin. -/
noncomputable section
open Paper Filter Set MeasureTheory
open scoped Topology SchwartzMap
namespace ChargeLimit.Cubes
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ}

variable {d j m : ℕ} {K R : ℝ} {f : 𝓢(Points k,ℂ)} {u : Points k}

def scan (N : ℕ+) (a : ℝ) (f : 𝓢(Points k,ℂ)) (u : Points k) :=
  (cell a 0).indicator (fun h => offset N a f (u+h))

lemma scan_sum (N : ℕ+) (a : ℝ) (f : 𝓢(Points k,ℂ)) (u : Points k) :
    scan N a f u = fun h => ∑ x : Fin k → Lattice N,
      (a:ℂ)^(4*k) * (cell a 0).indicator (fun h => f (sample a x + (u+h))) h := by
  funext h
  by_cases he : h ∈ cell a 0
  · simp only [scan,indicator_of_mem he,offset,quadrature,sum,Function.comp_apply]
  simp only [scan,indicator_of_notMem he,mul_zero,Finset.sum_const_zero]

lemma scan_one (a : ℝ) (f : 𝓢(Points k,ℂ)) (p u : Points k) :
    Integrable (fun h =>
      (a:ℂ)^(4*k) * (cell a 0).indicator (fun h => f (p + (u+h))) h) :=
  ((((integrable f).comp_add_left p).comp_add_left u).indicator
    (cell_measurable _ _)).const_mul _

lemma scan_integrable (N : ℕ+) (a : ℝ) (f : 𝓢(Points k,ℂ)) (u : Points k) :
    Integrable (scan N a f u) := by
  rw [scan_sum]
  exact integrable_finsetSum _ fun _ _ => scan_one _ _ _ _

lemma scan_integral (N : ℕ+) (a : ℝ) (f : 𝓢(Points k,ℂ)) (u : Points k) :
    (∫ h, scan N a f u h) = (a:ℂ)^(4*k) * ∫ y, tiled N a f u y := by
  rw [scan_sum,integral_finsetSum _ (fun _ _ => scan_one _ _ _ _)]
  unfold tiled
  rw [integral_finsetSum _ (fun _ _ =>
    ((integrable f).comp_add_right u).indicator (cell_measurable _ _)),Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [integral_const_mul,shift_cell]

end ChargeLimit.Cubes
