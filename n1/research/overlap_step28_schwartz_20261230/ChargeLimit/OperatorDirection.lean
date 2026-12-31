import ChargeLimit.WordEvolution

/-! Differentiate on a complex line through an interior
point of the contraction tube. At each positive height the
derivative is a bounded operator on the Hilbert space. -/
noncomputable section
open Paper Filter MeasureTheory Set Complex
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
open Physical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Flow E} {s t r : ℝ} {μ : Fin 4} {d : X}

def basis (μ : Fin 4) : X := EuclideanSpace.single μ 1

lemma real_line (t r : ℝ) (d : X) :
    tick t + (r:ℂ) • coord d = front t (r • d) := by
  ext
  simp [front,coord]

lemma imaginary_line (t r : ℝ) :
    tick t + ((r:ℂ) * I) • coord (basis 3) = tick (t+r) := by
  rw [tick_add]
  congr 1
  ext μ
  by_cases h : μ = 3 <;> simp [coord,basis,tick,atTime,h]

lemma spatial_line (t r : ℝ) (k : Fin 3) :
    tick t + (r:ℂ) • coord (basis k.castSucc) =
      tick t + locate (r • spatialAxis k) := by
  rw [real_line,front]
  congr 1
  ext i
  cases i using Fin.lastCases with
  | last =>
    have he : (3:Fin 4) ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
    change ((r • basis k.castSucc) 3 : ℝ) = ((point (r • spatialAxis k).ofLp 3 : ℝ) : ℂ)
    simp [basis,he]
  | cast i => simp [locate,coord,basis,spatialAxis,Pi.single_apply,Fin.ext_iff]

namespace Flow
variable (K : Flow E)

def line (t : ℝ) (d : X) (z : ℂ) : EndOp E := K.act (tick t + z • coord d)
def rate (t : ℝ) (d : X) := deriv (K.line t d) 0

lemma line_deriv (ht : 0 < t) (d : X) :
    HasDerivAt (K.line t d) (K.rate t d) 0 := by
  apply DifferentiableAt.hasDerivAt
  refine (K.holomorphic.differentiableAt (future_open.mem_nhds ?_)).comp (𝕜 := ℂ)
    (0:ℂ) (f := fun z => tick t + z • coord d) (by fun_prop)
  simpa using tick_future ht

theorem directional (ht : 0 < t) (d : X) (v : E) (z : ℂ) :
    HasDerivAt (fun r : ℝ => K.line t d (r*z) v) (z • K.rate t d v) 0 := by
  have hg := (ContinuousLinearMap.apply ℂ E v).hasFDerivAt.comp_hasDerivAt _
    (K.line_deriv ht d)
  have hh := (ofRealCLM.hasDerivAt (x := 0)).mul_const z
  simpa [Function.comp_def] using hg.scomp_of_eq (0:ℝ) hh (by simp)

end Flow
end ChargeLimit.Heat
