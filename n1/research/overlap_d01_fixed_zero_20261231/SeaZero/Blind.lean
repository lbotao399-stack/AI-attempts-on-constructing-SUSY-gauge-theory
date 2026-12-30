import SeaZero.Edge

/-! A pure height report loses all signal on the bare pair. The constant test is already optimal after transport. -/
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
variable {Y : Type*} [MeasurableSpace Y] (R : ℝ → Y) (hr : Measurable R)

theorem transport_ceiling {v : ℝ → ℂ} (hv : Measurable v) (bv : ∀ c, ‖v c‖ ≤ 1) :
    ‖hit (bare r) x i l a v‖ ≤ strength r := by
  haveI := endpoint_finite r
  have t := norm_integral_le_of_norm_le_const (μ:=endpoint r) (f:=v) (Eventually.of_forall bv)
  rw [← endpoint_read r x i l a hv bv,norm_neg,norm_mul,coefficient_unit,one_mul,
    one_mul] at t
  exact t

include hr

theorem transport_optimum :
    IsGreatest (magnitudes (bare r) (transport (.edge x i) (otherSpin i l) a)
      (mateAt (bare r) x l a) (SeaHopping.bins (bare r) R)) (strength r) := by
  constructor
  · refine ⟨fun _ => 1,measurable_const,fun _ => (norm_one (α:=ℂ)).le,?_⟩
    change ‖hit (bare r) x i l a (fun _ => 1)‖ = _
    have t := congrArg norm (endpoint_read r x i l a
      (v:=fun _ => 1) measurable_const (fun _ => (norm_one (α:=ℂ)).le))
    rw [norm_neg,norm_mul,coefficient_unit,one_mul,integral_const,Complex.real_smul,mul_one,
      Complex.norm_real,Real.norm_of_nonneg measureReal_nonneg] at t
    exact t
  · rintro _ ⟨q,hq,bq,rfl⟩
    unfold SeaHopping.bins at hq
    obtain ⟨v,hv,bv,rfl⟩ := bounded_factor hq bq
    rw [mateAt]
    change ‖hit (bare r) x i l a (fun c => v (R c))‖ ≤ strength r
    exact transport_ceiling r x i l a (v:=fun c => v (R c)) (hv.comp hr) (fun c => bv (R c))

theorem height_blind {q : Spectator (bare r)}
    (hq : Measurable[SeaHopping.bins (bare r) R] q) (bq : ∀ z, ‖q z‖ ≤ 1) :
    raw (bare r) x i l a b q = 0 := by
  have t := raw_limit r x i l a b (hq.mono (bins_le R hr) le_rfl) bq
  refine tendsto_nhds_unique t (tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_))
  have hs := stage_rho r j
  have ho := restricted_optimum hs (read_control (advance x i,otherSpin i l,b))
    (paired_control (read_control (x,l,a))) measurable_snd.comap_le
  rw [height_alone hs _ _ _ _ (edge_open r.geometry.lower x i)] at ho
  have h : SeaHopping.bins (bare r) R ≤ MeasurableSpace.comap Prod.snd inferInstance :=
    (hr.comp (Measurable.of_comap_le le_rfl)).comap_le
  exact (norm_le_zero_iff.mp (ho.2 ⟨q,hq.mono h le_rfl,bq,rfl⟩)).symm

#print axioms XuGap.SeaZero.transport_ceiling
#print axioms XuGap.SeaZero.transport_optimum
#print axioms XuGap.SeaZero.height_blind

end XuGap.SeaZero
