import SeaHopping.Products

/-! A measurable record may keep any prescribed compression of the height, including a constant, bins or the identity. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaHopping

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
open SeaEndpoint
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (i l : Fin 4) (a b : Fin 3)
variable {Y : Type*} [MeasurableSpace Y] (R : ℝ → Y)

theorem bounded_factor {X Z : Type*} [MeasurableSpace Z] {d : X → Z} {q : X → ℂ}
    (hq : Measurable[MeasurableSpace.comap d inferInstance] q)
    (bq : ∀ x, ‖q x‖ ≤ 1) :
    ∃ v : Z → ℂ, Measurable v ∧ (∀ z, ‖v z‖ ≤ 1) ∧ q = v ∘ d := by
  obtain ⟨w,hw,e⟩ := hq.exists_eq_measurable_comp
  refine ⟨fun z => if ‖w z‖ ≤ 1 then w z else 0,
    Measurable.ite (measurableSet_le hw.norm measurable_const) hw measurable_const, ?_, ?_⟩
  · intro z
    dsimp only
    split
    · assumption
    · simp
  · funext t
    have ee : q t = w (d t) := congrFun e t
    simp only [Function.comp_apply,← ee,if_pos (bq t)]

def bins (s : ActualU1ResidualStage) (R : ℝ → Y) : MeasurableSpace (Field s × ℝ) :=
  MeasurableSpace.comap (fun P => R P.2) inferInstance

def jointBins : MeasurableSpace (Field s × ℝ) :=
  MeasurableSpace.comap (fun P => (readPath P.1 p, R P.2)) inferInstance

theorem bins_meas : Measurable[bins s R] (fun P : Field s × ℝ => R P.2) :=
  Measurable.of_comap_le le_rfl

theorem bins_le (hR : Measurable R) : bins s R ≤ full s :=
  (hR.comp measurable_snd).comap_le

theorem joint_bins_le (hR : Measurable R) : jointBins (s:=s) p R ≤ full s :=
  (((read_cont p).measurable.comp measurable_fst).prodMk (hR.comp measurable_snd)).comap_le

theorem contains_bins : bins s R ≤ jointBins p R := by
  have h : Measurable[jointBins (s:=s) p R] (fun P => (readPath P.1 p, R P.2)) :=
    Measurable.of_comap_le le_rfl
  exact h.snd.comap_le

theorem contains_sign : Measurable[jointBins p R] (signTag (s:=s) p a b) := by
  have h : Measurable[jointBins (s:=s) p R] (fun P => (readPath P.1 p, R P.2)) :=
    Measurable.of_comap_le le_rfl
  exact Measurable.ite (measurableSet_lt ((channel_cont a b).measurable.comp h.fst) measurable_const)
    measurable_const measurable_const

#print axioms XuGap.SeaHopping.bounded_factor
#print axioms XuGap.SeaHopping.bins
#print axioms XuGap.SeaHopping.jointBins
#print axioms XuGap.SeaHopping.bins_meas
#print axioms XuGap.SeaHopping.bins_le
#print axioms XuGap.SeaHopping.joint_bins_le
#print axioms XuGap.SeaHopping.contains_bins
#print axioms XuGap.SeaHopping.contains_sign

end XuGap.SeaHopping
