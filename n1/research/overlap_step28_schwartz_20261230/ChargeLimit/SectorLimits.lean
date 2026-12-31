import ChargeLimit.SectorSamples
import ChargeLimit.LatticeLinear

/-! A test-by-test limit criterion on the original regulators.
There are no uncountable Cauchy tests in the index weight. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
open Ordered
open scoped SchwartzMap
variable {L : Regulators} {g : 𝓢(Points k,ℂ)}

theorem observed_sum (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (g : Points k → ℂ) :
    observed N a β c f Z l g =
      ∑ j : Range k, f j.val * observed N a β c (pick j.val) Z l g := by
  simp only [observed,resolution β hc f,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def probe (L : Regulators) (l : Fin k → Paper.Field) (g : 𝓢(Points k,ℂ))
    (f : ℂ → ℂ) (n : ℕ) :=
  observed (L.N n) (L.a n) (L.β n) L.c f (L.Z n) l g

def rotated (L : Regulators) (l : Fin k → Paper.Field) (g : 𝓢(Points k,ℂ))
    (t : ℝ) (n : ℕ) :=
  latticeCorrelation (N:=L.N n) (L.a n) (L.β n) L.c (twist t (L.Z n)) l g

theorem probe_eq (hl : L.Scaling) (hg : TimeOrdered g) (l : Fin k → Paper.Field) (t : ℝ) :
    probe L l g (phase t) = rotated L l g t := by
  funext n
  rw [probe,literal_ordered _ _ _ _ _ _ _ hg,ordered_theta _ _ _ hl.cutoff _ _ _ hg,rotated]

theorem probe_sum (hl : L.Scaling) (l : Fin k → Paper.Field) (g : 𝓢(Points k,ℂ))
    (f : ℂ → ℂ) (n : ℕ) :
    probe L l g f n = ∑ j : Range k, f j.val * probe L l g (pick j.val) n :=
  observed_sum _ _ _ hl.cutoff _ _ _ _

theorem sector_limits (hl : L.Scaling) {v : Range k → ℂ}
    (h : ∀ j : Range k, Tendsto (probe L l g (pick j.val)) atTop (𝓝 (v j)))
    (f : ℂ → ℂ) : Tendsto (probe L l g f) atTop (𝓝 (∑ j, f j.val * v j)) := by
  simp_rw [show probe L l g f = fun n => ∑ j : Range k, f j.val * probe L l g (pick j.val) n
    from funext (probe_sum hl l g f)]
  exact tendsto_finsetSum _ fun j _ => (h j).const_mul _

end ChargeLimit.Sector
