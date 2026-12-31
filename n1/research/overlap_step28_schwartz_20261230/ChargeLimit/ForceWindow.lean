import ChargeLimit.ForceFull

/-! Each actual article cutoff is bounded below on a fixed identity
neighborhood. Other plaquettes can be anywhere, even at cutoff zeros. -/

noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Force
open Equation (Edge)
variable {N : ℕ+} {e : Edge (N*2)} {r : Bool} {a : Fin 3}

structure Window (c : SU2 → ℝ) where
  valid : IsCutoff c
  R : ℝ
  pos : 0 < R
  lower : ∀ g, chord g ≤ R → c 1/2 ≤ c g

variable {c : SU2 → ℝ} {p : Face N}

theorem window (hc : IsCutoff c) : Nonempty (Window c) := by
  obtain ⟨K⟩ := collar hc
  obtain ⟨δ,d,h⟩ := Metric.continuousAt_iff.mp
    (K.smooth.continuous.continuousAt (x:=tr 1)) (c 1/2) (half_pos hc.one)
  refine ⟨hc,min 1 (δ/2),lt_min zero_lt_one (half_pos d),fun g hg => ?_⟩
  have ht : tr 1 = 2 := by norm_num [tr,Matrix.trace_one]
  have s : dist (tr g) (tr 1) < δ := by
    rw [Real.dist_eq,ht,abs_lt]
    obtain ⟨a,b⟩ := le_min_iff.mp hg
    have u := chord_nonneg g
    have l := energy_eq g
    unfold energy at l
    constructor <;> nlinarith
  have v := h s
  rw [Real.dist_eq,← K.eq,← K.eq,abs_lt] at v
  linarith

theorem recovered (J : Window c) (hp : p ∈ faces N) (z : ℂ) (U : GaugeField (N*2))
    (h : chord (loop p U) ≤ J.R) : c 1/2 * ‖spare z c U p‖ ≤ ‖density z c U‖ := by
  rw [← restore_norm J.valid hp,mul_comm]
  exact mul_le_mul_of_nonneg_left (J.lower _ h) (norm_nonneg _)

end ChargeLimit.Force
