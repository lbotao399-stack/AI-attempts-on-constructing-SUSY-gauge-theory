import ChargeLimit.SectorTheta
import ChargeLimit.ContactHierarchy

/-! Smear at the actual lattice positions. For ordered tests the
simultaneous prescription agrees with literal multiplication in
every term carrying a nonzero sampling coefficient. -/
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

def correlation (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (g : Points k → ℂ) :=
  ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) * g (fun j => position a (x j)) * source β c f Z l x

theorem smear (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (g : Points k → ℂ) :
    correlation N a β c f Z l g = ∑ m, (f (total m) * entry Z l m) *
      hierarchy N a β c 1 m g := by
  simp only [correlation,formula β hc,hierarchy,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem theta_sum (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (t : ℝ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) (g : Points k → ℂ) :
    correlation N a β c (phase t) Z l g = hierarchy N a β c (twist t Z) l g := by
  simp only [correlation,theta β hc,hierarchy]

theorem ordered_sum (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (f : ℂ → ℂ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) {g : 𝓢(Points k,ℂ)} (hg : TimeOrdered g) :
    correlation N a β c f Z l g = ∑ m, (f (total m) * entry Z l m) *
      latticeCorrelation (N:=N) a β c 1 m g := by
  simp only [smear N a β hc,Contact.ordered _ _ _ _ _ hg]

theorem ordered_theta (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (t : ℝ) (Z : MatrixZ)
    (l : Fin k → Paper.Field) {g : 𝓢(Points k,ℂ)} (hg : TimeOrdered g) :
    correlation N a β c (phase t) Z l g =
      latticeCorrelation (N:=N) a β c (twist t Z) l g :=
  (theta_sum N a β hc t Z l g).trans (Contact.ordered _ _ _ _ _ hg)

end ChargeLimit.Sector
