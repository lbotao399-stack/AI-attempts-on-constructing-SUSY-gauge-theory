import ChargeLimit.Bulk.Read

/-! Pass between normalized finite ensembles in either direction, without assuming bounded absolute correlations. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}
open ChargeLimit.Finite Ordered
open Contact (weighted)
open scoped SchwartzMap
variable {k : ℕ} {O : GaugeField (N*2) → Grassmann N}
open Cubes
variable {L : Regulators}
variable {w : ℕ → ℝ}

theorem equivalence (hl : L.Scaling) (H : Estimates L.c) (hw : Fits L w)
    (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)) (u : ℂ) :
    Tendsto (fun n => L.functional l n f) atTop (𝓝 u) ↔
      Tendsto (normalized (L:=L) H w l f) atTop (𝓝 u) := by
  have he := truncation hl H hw l f
  have hs : Tendsto (fun n => (share H (L.N n) (L.β n) (w n):ℂ)) atTop (𝓝 1) := by
    rw [← Complex.ofReal_one]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp (fraction hl H hw)
  constructor
  · intro ht
    have hr := ht.sub he
    simp only [sub_sub_cancel,sub_zero] at hr
    have hh := hr.div hs one_ne_zero
    rw [div_one] at hh
    exact hh
  intro ht
  have hr := he.add (ht.mul hs)
  rw [mul_one,zero_add] at hr
  refine hr.congr' ?_
  filter_upwards [hs.eventually_ne one_ne_zero] with n hn
  simp only [normalized,div_mul_cancel₀ _ hn,sub_add_cancel]

theorem normalizers (hl : L.Scaling) (H : Estimates L.c) (hw : Fits L w) :
    ∀ᶠ n in atTop,
      sliced H (L.β n) (w n) (fun _ : GaugeField (L.N n*2) => 1) ≠ 0 := by
  filter_upwards [hl.coupling.eventually (eventually_ge_atTop (2*H.threshold)),
    hw.grows.eventually (eventually_gt_atTop 0)] with n hn hw'
  exact sliced_ne H _ hl.cutoff hn hw'

end ChargeLimit.Bulk
