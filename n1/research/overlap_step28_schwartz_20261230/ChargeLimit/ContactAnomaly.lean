import ChargeLimit.ContactChiral
import ChargeLimit.AxialModel

/-! Fixed-field anomalous phase and the unconditioned identity on the
admissible window, without an inverse at fixed links. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Contact
variable {N : ℕ+}
open ChargeLimit.Finite

open Complex MeasureTheory Filter

def reading (cut : Lattice N) (V : GaugeField N) (A : Grassmann N) :=
  berezin (gaussian (C N * overlap cut V) * A)

def anomaly (cut : Lattice N) (V : GaugeField N) : ℂ :=
  Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ) * latticeIndex cut V)

theorem anomalous (cut : Lattice N) (V : GaugeField N) (hr : Paper.Regular V)
    (A : Grassmann N) :
    reading cut V (rotateLiteral N A) = anomaly cut V * reading cut V A := by
  let X := wick N (-1) A
  have hx : average N X = A := by rw [← wick_one]; exact wick_right 1 A
  have h := fiber_rotation cut V hr (Real.pi / 2) X
  rw [site_quarter,average_fiber,average_fiber,hx] at h
  have he : average N (Paper.subst (diagonal quarter) X) = rotateLiteral N A :=
    (rotate_average X).symm.trans (congrArg _ hx)
  rw [he,mul_left_comm (Complex.exp _)] at h
  exact mul_left_cancel₀ (partition_ne N) h

lemma anomaly_one {cut : Lattice N} {V : GaugeField N} {j : ℤ}
    (h : latticeIndex cut V = 4*j) : anomaly cut V = 1 := by
  rw [anomaly,h,show I * ((Real.pi / 2 : ℝ) : ℂ) * (4*j) =
    j * (2*Real.pi*I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I j

theorem integral_invariant {c : SU2 → ℝ} (hw : IndexWindow N c) (β : ℝ)
    (O : GaugeField (N*2) → Grassmann N) :
    latticeIntegral β c (fun U => rotateLiteral N (O U)) = latticeIntegral β c O := by
  apply integral_congr_ae
  refine Eventually.of_forall fun U => ?_
  change (wilsonWeight β c U : ℂ) *
    reading (opposite N) (fermionLinks U) (rotateLiteral N (O U)) =
    _ * reading (opposite N) (fermionLinks U) (O U)
  by_cases h : wilsonWeight β c U = 0
  · simp [h]
  obtain ⟨hr,j,hj⟩ := hw β U h
  rw [anomalous _ _ hr,anomaly_one hj,one_mul]

theorem physical_invariant {c : SU2 → ℝ} (hw : IndexWindow N c) (β : ℝ)
    (O : GaugeField (N*2) → Grassmann N) :
    expectation β c (fun U => wick N 2 (turn N (O U))) = expectation β c O := by
  simp_rw [← rotate_apply]
  rw [expectation,expectation,integral_invariant hw]

end ChargeLimit.Contact
