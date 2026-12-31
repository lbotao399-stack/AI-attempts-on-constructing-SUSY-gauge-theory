import ChargeLimit.WardCalibrate
import ChargeLimit.WardZero

/-! Countably many scalar comparisons, on the very same mesh as
the external fields, are equivalent to calibration. -/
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
variable {M : Auxiliary L} {α : Fin 4} {l : Fin k → Paper.Field}

def external (L : Regulators) (R : Coefficients) (μ α : Fin 4)
    (j : Fin (k+1)) (l : Fin k → Paper.Field) (n : ℕ) :
    𝓢(Points (k+1),ℂ) →L[ℂ] ℂ :=
  ∑ b, signedRow j l R μ α b • L.functional (place j b l) n

lemma external_eq (L : Regulators) (R : Coefficients) (μ α : Fin 4)
    (j : Fin (k+1)) (l : Fin k → Paper.Field) (n : ℕ) (g : 𝓢(Points (k+1),ℂ)) :
    external L R μ α j l n g =
      ∑ b, signedRow j l R μ α b * L.correlation (place j b l) g n := by
  simp only [external,sum_apply,smul_apply,smul_eq_mul]
  rfl

def Compared (L : Regulators) (M : Auxiliary L) (R : Coefficients)
    (α : Fin 4) (j : Fin (k+1)) (l : Fin k → Paper.Field) :=
  ∀ μ, SampleZero (sampled L (insertWeights L M μ α j l) - external L R μ α j l)

theorem compared_iff (ht : ConvergesAt L D (k+1)) :
    Compared L M R α j l ↔ Calibrated L M D R α j l := by
  unfold Compared Calibrated Reads
  apply forall_congr'
  intro μ
  rw [sampleZero_iff]
  refine forall_congr' fun g => forall_congr' fun hg => ?_
  have hh : Tendsto (fun n => external L R μ α j l n g) atTop
      (𝓝 (rowTest D R μ α j l g)) := by
    simp only [external_eq,rowTest]
    exact tendsto_finsetSum _ fun _ _ => (ht _ _ hg).const_mul _
  simp only [Pi.sub_apply,sub_apply]
  constructor
  · intro h
    simpa only [sub_add_cancel,zero_add] using h.add hh
  intro h
  simpa only [sub_self] using h.sub hh

end ChargeLimit.LatticeWard
