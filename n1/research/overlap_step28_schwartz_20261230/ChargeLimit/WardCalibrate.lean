import ChargeLimit.WardPeriodic
import ChargeLimit.WardMark
import ChargeLimit.WardBreaking

/-! Comparison is on ordinary, undifferentiated current insertions at
fixed separated tests. The normalizers of a bare current may diverge. -/
noncomputable section
open Paper Filter Set Metric
open scoped SchwartzMap Topology
namespace ChargeLimit.LatticeWard
open Ordered
variable {N : ℕ+} {a : ℝ} {k : ℕ} {f : 𝓢(Points k,ℂ)} {L : Regulators}
variable {g : 𝓢(Points (k+1),ℂ)} {j : Fin (k+1)}
open ChargeLimit.Finite Contact
variable {β : ℝ} {c : SU2 → ℝ} {Z : MatrixZ} {J : Current N}
variable {D : Data} {R : Coefficients} {A : ℕ → Coefficients}

abbrev Auxiliary (L : Regulators) := ∀ n, Current (L.N n)

def insertWeights (L : Regulators) (J : Auxiliary L) (μ α : Fin 4)
    (j : Fin (k+1)) (l : Fin k → Paper.Field) : Marks L (k+1) :=
  fun n => inserted (L.β n) L.c (L.Z n) (J n) μ α j l

def rowTest (D : Data) (R : Coefficients) (μ α : Fin 4)
    (j : Fin (k+1)) (l : Fin k → Paper.Field) (g : 𝓢(Points (k+1),ℂ)) :=
  ∑ b, signedRow j l R μ α b * D.get (place j b l) g

def Calibrated (L : Regulators) (J : Auxiliary L) (D : Data) (R : Coefficients)
    (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) :=
  ∀ μ, Reads L (insertWeights L J μ α j l) (rowTest D R μ α j l)

def measuredSequence (L : Regulators) (hc : IsCutoff L.c) (J : Auxiliary L)
    (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) (g : 𝓢(Points (k+1),ℂ))
    (n : ℕ) := measured (L.β n) hc (L.a n) (L.Z n) (J n) α j l g

variable {M : Auxiliary L} {α : Fin 4} {l : Fin k → Paper.Field}

theorem Calibrated.divergence (h : Calibrated L M D R α j l)
    (hl : L.Scaling) (hj : ∀ n, Admissible (M n)) (hg : TimeOrdered g) :
    Tendsto (measuredSequence L hl.cutoff M α j l g) atTop
      (𝓝 (divergenceAt D R α j l g)) := by
  have hh := tendsto_finsetSum Finset.univ fun μ (_ : μ ∈ Finset.univ) =>
    (h μ).stepped_limit hl hg j μ
  refine hh.congr' ?_
  filter_upwards [hl.coupling.eventually (eventually_gt_atTop 0)] with n hn
  exact (measured_eq (L.a n) (ne_of_gt hn) hl.cutoff (hl.parity n) (hj n) α j l hg).symm

end ChargeLimit.LatticeWard
