import SeaZero.Edge

/-! Reading the link sign and a height simultaneously gives exactly half the transported reading. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaZero

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaEndpoint
variable (r : FixedRegulator) (x : Site r.geometry.n) (i l : Fin 4) (a b : Fin 3)
variable {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1)

include hv bv in
theorem bit_filter :
    raw (bare r) x i l a b (fun P => signTag (.edge x i) a b P * v P.2) =
    hit (bare r) x i l a v / 2 := by
  have h := raw_limit r x i l a b
    ((tag_meas (s:=bare r) (.edge x i) a b).mul (hv.comp measurable_snd))
    (fun P => by rw [norm_mul,tag_norm,one_mul]; exact bv P.2)
  have e (j : ℕ) :
      raw (stage r j) x i l a b (fun P => signTag (s:=bare r) (.edge x i) a b P * v P.2) =
        hit (stage r j) x i l a v / 2 :=
    bit_product (stage_rho r j) (.edge x i) (otherSpin i l) l a b
      (edge_open r.geometry.lower x i) hv bv
  have eh := h.congr' (Eventually.of_forall e)
  have ht := value_limit (r:=r) (transport_control (.edge x i) (otherSpin i l) a)
    (paired_control (read_control (x,l,a))) (hv.comp measurable_snd) (fun z => bv z.2)
  apply tendsto_nhds_unique eh
  simp_rw [hit_stage,hit_bare]
  exact ht.div_const 2

theorem signed_window {W : Set ℝ} (hW : MeasurableSet W) :
    ‖raw (bare r) x i l a b (fun P => signTag (.edge x i) a b P * select W P.2)‖ =
      (endpoint r).real W / 2 := by
  have t := congrArg norm (endpoint_read r x i l a (select_meas hW) (select_bdd W))
  rw [norm_neg,norm_mul,coefficient_unit,one_mul,SeaFilter.select,
    indicator_value _ hW,Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg] at t
  rw [bit_filter r x i l a b (select_meas hW) (select_bdd W),norm_div,Complex.norm_two]
  exact congrArg (· / 2) t

theorem central_bit :
    retained r.geometry.n / 16 ≤
      ‖raw (bare r) x i l a b (fun P => signTag (.edge x i) a b P * select middle P.2)‖ := by
  rw [signed_window r x i l a b middle_meas]
  linarith only [endpoint_middle r]

#print axioms XuGap.SeaZero.bit_filter
#print axioms XuGap.SeaZero.signed_window
#print axioms XuGap.SeaZero.central_bit

end XuGap.SeaZero
