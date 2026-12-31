import ChargeLimit.SectorInterpolation

/-! Recover signed sector restrictions purely on the output labels
of the ordinary, ordered lattice table. No auxiliary samples. -/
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
variable {C : MatrixZ}

def unmixed (N : ℕ+) (a β : ℝ) (c : SU2 → ℝ) (g : 𝓢(Points k,ℂ)) : Rows k :=
  fun l => latticeCorrelation (N:=N) a β c 1 l g

lemma matrix_source (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (Z : MatrixZ)
    (hg : TimeOrdered g) (f : ℂ → ℂ) :
    (fun l => observed N a β c f Z l g) =
      transfer Z (fun m => f (total m) * unmixed N a β c g m) := by
  funext l
  rw [literal_ordered _ _ _ _ _ _ _ hg,ordered_sum _ _ _ hc _ _ _ hg,transfer]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [unmixed,mul_left_comm,mul_assoc]

theorem matrix_ordinary (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (Z : MatrixZ)
    (hg : TimeOrdered g) :
    (fun l => latticeCorrelation (N:=N) a β c Z l g) = transfer Z (unmixed N a β c g) := by
  simpa only [literal_unweighted,one_mul] using
    matrix_source N a β hc Z hg (fun _ => 1)

theorem matrix_recovery (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (h : Implements C Z)
    (hg : TimeOrdered g) (j : Range k) :
    (fun l => observed N a β c (pick j.val) Z l g) =
      evaluate C j (fun l => latticeCorrelation (N:=N) a β c Z l g) (roots j) := by
  rw [matrix_ordinary _ _ _ hc _ hg,evaluate_expand h,matrix_source _ _ _ hc _ hg]
  congr 1
  funext m
  let q : Range k := ⟨total m,Finset.mem_Icc.mpr (abs_le.mp (total_abs m))⟩
  exact congrArg (fun z => z * unmixed N a β c g m) (lagrange_pick j q).symm

theorem matrix_action (N : ℕ+) (a β : ℝ) (hc : IsCutoff c) (h : Implements C Z)
    (hg : TimeOrdered g) (f : ℂ → ℂ) :
    generator C (fun l => observed N a β c f Z l g) =
      (fun l => observed N a β c (fun z => z * f z) Z l g) := by
  rw [matrix_source _ _ _ hc _ hg,matrix_source _ _ _ hc _ hg]
  funext l
  rw [generator_transfer h,transfer]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

end ChargeLimit.Sector
