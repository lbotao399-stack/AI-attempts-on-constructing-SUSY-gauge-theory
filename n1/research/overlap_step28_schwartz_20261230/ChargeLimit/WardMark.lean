import ChargeLimit.WardSlide

/-! Separate the position of the current in the test from the
multiplication order of the Grassmann factors. The two orders are
related by signedRow in a calibrated limit. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}
variable {g : 𝓢(Points (k+1),ℂ)} {j : Fin (k+1)}
open ChargeLimit.Finite Contact
variable {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {J : Current N}

def inserted (β : ℝ) (c : SU2 → ℝ) (Z : MatrixZ) (J : Current N)
    (μ α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) : Weights N (k+1) :=
  fun y => pair β c (letters Z l (y ∘ j.succAbove)) (J (y j) μ α)

lemma inserted_place (β : ℝ) (c : SU2 → ℝ) (Z : MatrixZ) (J : Current N)
    (μ α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field)
    (x : Fin k → Lattice N) (p : Lattice N) :
    inserted β c Z J μ α j l (place j p x) =
      pair β c (letters Z l x) (J p μ α) := by
  simp only [inserted,place_self,Function.comp_def,place_skip]

def measured (β : ℝ) (hc : IsCutoff c) (a : ℝ) (Z : MatrixZ) (J : Current N)
    (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) (g : Points (k+1) → ℂ) :=
  (4/β:ℂ) * (a:ℂ)^(4*k+3) *
    ∑ x : Fin k → Lattice N, defect β hc α J (letters Z l x) (probe a g j x)

lemma measured_eq (a : ℝ) (hb : β ≠ 0) (hc : IsCutoff c) (hz : Graded Z)
    (hj : Admissible J) (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field)
    (hg : TimeOrdered g) :
    measured β hc a Z J α j l g =
      ∑ μ, stepped a (inserted β c Z J μ α j l) j μ g := by
  have he (x : Fin k → Lattice N) := disjoint hz hj β hc α l (probe_zero hg a j x)
  have hb' : (β:ℂ) ≠ 0 := by exact_mod_cast hb
  rw [measured]
  simp_rw [he]
  rw [← Finset.mul_sum,mul_comm (4/β:ℂ),mul_assoc,← mul_assoc (4/β:ℂ),
    show (4/β:ℂ) * -(β/4:ℂ) = -1 by field_simp,neg_one_mul]
  unfold flux
  rw [Finset.sum_comm,← Finset.sum_neg_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [stepped,sum_place j]
  simp only [edge_place,inserted_place,neg_mul,Finset.sum_neg_distrib]

end ChargeLimit.LatticeWard
