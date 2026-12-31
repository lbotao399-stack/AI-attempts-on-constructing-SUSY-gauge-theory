import TargetProductReadings.EvenWords

/-! A relative error criterion on bare finite-volume numerators with their common original denominator. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {R : ℕ → Regulator} {k : ℕ} {l : Fin k → Paper.Field}

def vacuumIntegral (r : Regulator) (c : SU2 → ℝ) :=
  latticeIntegral (N := r.size) r.beta c (fun _ => 1)

def markedIntegral (r : Regulator) (c : SU2 → ℝ) (l : Fin k → Paper.Field)
    (b : Factors k) :=
  latticeIntegral (N := r.size) r.beta c
    (insertions r.mesh r.Z l (covered (lengthOf r) l (fun i => b i)))

theorem relative_error (r : Regulator) (hc : IsCutoff c) (l : Fin k → Paper.Field)
    (b : Factors k) (z : ℂ) (ε : ℝ) :
    dist (physicalWord r c l (fun i => b i)) z < ε ↔
    ‖markedIntegral r c l b - z * vacuumIntegral r c‖ < ε * ‖vacuumIntegral r c‖ := by
  have hd : vacuumIntegral r c ≠ 0 := partition_ne r.size r.beta hc
  change dist (markedIntegral r c l b / vacuumIntegral r c) z < ε ↔ _
  rw [dist_eq_norm,div_sub' hd,mul_comm (vacuumIntegral r c) z,norm_div,div_lt_iff₀ (norm_pos_iff.mpr hd)]

def RelativeReads (q : ℕ) (G : Points V) (j : (Paper.Field → ℂ) →ₗ[ℂ] V)
    (c : SU2 → ℝ) (R : ℕ → Regulator) : Prop :=
  ∀ k, q ≤ k → ∀ l : Fin k → Paper.Field, wordSign l = 1 → ∀ b : Factors k, Cuts b →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ‖markedIntegral (R n) c l b - target G j l (Boundary.tensor b) * vacuumIntegral (R n) c‖ <
        ε * ‖vacuumIntegral (R n) c‖

theorem even_iff_relative (hc : IsCutoff c) (q : ℕ) :
    EvenWords q G j c R ↔ RelativeReads q G j c R := by
  unfold EvenWords RelativeReads
  simp_rw [Metric.tendsto_nhds,relative_error _ hc]

end
end TargetReconstruction.UniformOrder
