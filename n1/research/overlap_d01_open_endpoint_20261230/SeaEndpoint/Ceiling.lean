import SeaEndpoint.Diagonal

/-! The full joint record cannot exceed the mean absolute adjoint coefficient times the original chiral budget. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaEndpoint

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)
variable {f w v : Family s}
variable {A B C : ℝ}
variable {x y : Site s.reference.geometry.n} (p : Walk x y) (a b : Fin 3)
variable (i : Fin 4)

def firstAbs : ℝ := ∫ u, |channel a b u| ∂gaugeHaar

theorem first_nonneg : 0 ≤ firstAbs a b := integral_nonneg fun _ => abs_nonneg _

def reports : MeasurableSpace (Field s × ℝ) :=
  MeasurableSpace.comap (jointReport (s:=s) p) inferInstance

theorem reports_le : reports (s:=s) p ≤ full s := (joint_meas p).comap_le

theorem disk_factor {q : Spectator s} (hq : Measurable[reports p] q) (bq : ∀ z, ‖q z‖ ≤ 1) :
    ∃ φ : Test, Measurable φ ∧ (∀ z, ‖φ z‖ ≤ 1) ∧ q = φ ∘ jointReport p := by
  unfold reports at hq
  obtain ⟨v,hv,e⟩ := hq.exists_eq_measurable_comp
  refine ⟨fun z => if ‖v z‖ ≤ 1 then v z else 0,
    Measurable.ite (measurableSet_le hv.norm measurable_const) hv measurable_const, ?_, ?_⟩
  · intro z
    dsimp only
    split
    · assumption
    · simp
  · funext P
    have ee : q P = v (jointReport p P) := congrFun e P
    simp only [Function.comp_apply,← ee,if_pos (bq P)]

include hs in
theorem ceiling (hne : x ≠ y) {q : Spectator s} (hq : Measurable[reports p] q)
    (bq : ∀ z, ‖q z‖ ≤ 1) :
    ‖value s (readRow s (x,i,a)) (pairedFamily s (incoming p i b)) q‖ ≤
      firstAbs a b * budget s (readRow s (x,i,a)) := by
  obtain ⟨φ,hφ,bφ,rfl⟩ := disk_factor p hq bq
  rw [reduce_to_diagonal hs p a b i hne hφ bφ,firstAbs,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((cont_int (channel_cont a b).abs).mul_const _)
  refine Filter.Eventually.of_forall fun u => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have e := value_bound hs (read_control (x,i,a)) (paired_control (read_control (x,i,a)))
    (q:=hold s φ u) (M:=1) (fun _ _ c _ => bφ (u,c))
  rw [one_mul,partner_tv hs (read_chiral _)] at e
  exact mul_le_mul_of_nonneg_left e (abs_nonneg _)

#print axioms XuGap.SeaEndpoint.firstAbs
#print axioms XuGap.SeaEndpoint.first_nonneg
#print axioms XuGap.SeaEndpoint.reports
#print axioms XuGap.SeaEndpoint.reports_le
#print axioms XuGap.SeaEndpoint.disk_factor
#print axioms XuGap.SeaEndpoint.ceiling

end XuGap.SeaEndpoint
