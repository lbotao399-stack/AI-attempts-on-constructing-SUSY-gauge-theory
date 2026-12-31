import ChargeLimit.SectorCalculus
import ChargeLimit.SectorLiteral

/-! The corrected source observable has precisely the signed density
of the original literal polynomial times the prescribed index weight.
The observable itself is smooth whenever the input is smooth. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
variable {A : Grassmann N} {O : GaugeField (N*2) → Grassmann N}

theorem calculus_read (ha : Degree (2*k) A) (f : ℂ → ℂ)
    (cut : Lattice N) (V : GaugeField N) (hr : Paper.Regular V) :
    reading cut V (calculus N k f A) = f (latticeIndex cut V) * reading cut V A := by
  let F := berezin.comp (LinearMap.mulLeft ℂ (gaussian (C N * overlap cut V)))
  apply ha.ext_on (F.comp (calculus N k f)) (f (latticeIndex cut V) • F)
  intro q Y hq hY
  rw [LinearMap.comp_apply,calculus_charged hY hq,map_smul,LinearMap.smul_apply]
  by_cases h : F (average N Y) = 0
  · simp [h]
  rw [hY.support cut V hr h]

theorem calculus_weighted (hc : IsCutoff c) (ho : ∀ U, Degree (2*k) (O U)) (f : ℂ → ℂ)
    (U : GaugeField (N*2)) :
    weighted β c (fun V => calculus N k f (O V)) U =
      f (index U) * weighted β c O U := by
  change (wilsonWeight β c U : ℂ) * reading (opposite N) (fermionLinks U) _ =
    _ * ((wilsonWeight β c U : ℂ) * reading (opposite N) (fermionLinks U) _)
  by_cases h : wilsonWeight β c U = 0
  · simp [h]
  rw [calculus_read (ho U) f _ _ ((wilsonFamily N β hc).regular U h),index,mul_left_comm]

theorem calculus_integrable (β : ℝ) (hc : IsCutoff c) (hs : Smooth O)
    (ho : ∀ U, Degree (2*k) (O U)) (f : ℂ → ℂ) :
    Integrable (fun U => f (index U) * weighted β c O U) (gaugeMeasure (N*2)) := by
  simp_rw [← calculus_weighted hc ho]
  exact smooth_integrable β hc (hs.map _)

theorem calculus_expectation (β : ℝ) (hc : IsCutoff c)
    (ho : ∀ U, Degree (2*k) (O U)) (f : ℂ → ℂ) :
    expectation β c (fun U => calculus N k f (O U)) =
      (∫ U, f (index U) * weighted β c O U ∂gaugeMeasure (N*2)) /
        latticeIntegral (N:=N) β c (fun _ => 1) := by
  change (∫ U, weighted β c (fun V => calculus N k f (O V)) U ∂gaugeMeasure (N*2)) / _ = _
  simp_rw [calculus_weighted hc ho]

end ChargeLimit.Sector
