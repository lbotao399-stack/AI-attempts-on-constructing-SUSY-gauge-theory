import SeaEndpoint.Joint

/-! Averaging the full endpoint independently also works for joint Borel functions of holonomy and spectral height. -/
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

theorem swap_path (hne : x ≠ y) {D : SU2 → Field s → ℂ}
    (fixed : ∀ v u U, D v (gauge (endChange y u) U) = D v U)
    (hD : Integrable (Function.uncurry D) (gaugeHaar.prod (links s)))
    (hT : Integrable (fun z : SU2 × Field s => D (readPath z.2 p * z.1) z.2)
      (gaugeHaar.prod (links s))) :
    (∫ U, D (readPath U p) U ∂links s) = ∫ u, ∫ U, D u U ∂links s ∂gaugeHaar := by
  letI : IsProbabilityMeasure (links s) := by unfold links linkMeasure; infer_instance
  have step (u : SU2) : (∫ U, D (readPath U p * u) U ∂links s) =
      ∫ U, D (readPath U p) U ∂links s := by
    conv_rhs => rw [links,← gauge_integral (endChange y u) (fun U => D (readPath U p) U)]
    simp only [right_change p hne,fixed]
  have e := integral_integral_swap (μ:=gaugeHaar) (ν:=links s)
    (f:=fun u U => D (readPath U p * u) U) hT
  simp_rw [step] at e
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at e
  rw [e,integral_integral_swap hD]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    integral_mul_left_eq_self (μ:=gaugeHaar) (fun u => D u U) (readPath U p))

def jointReport (P : Field s × ℝ) : SU2 × ℝ := (readPath P.1 p,P.2)

theorem joint_meas : Measurable (jointReport (s:=s) p) :=
  ((read_cont p).measurable.comp measurable_fst).prodMk measurable_snd

include hs in
theorem marked_haar (hne : x ≠ y) (hf : Controlled s f A) (hw : Controlled s w B)
    (ff : FixedAt y f) (fw : FixedAt y w) {φ : Test} (hφ : Measurable φ)
    (bφ : ∀ z, ‖φ z‖ ≤ 1) :
    value s f (pairedFamily s w) (φ ∘ jointReport (s:=s) p) =
      ∫ u, value s f (pairedFamily s w) (hold s φ u) ∂gaugeHaar := by
  have e := lifted_int hs hf (paired_control hw) hφ bφ
  have hh := swap_path p hne (D:=lifted s f (pairedFamily s w) φ)
    (fun v => raw_fixed hs ff fw (q:=hold s φ v) (fun _ => rfl))
    (e Prod.fst measurable_fst) (e (fun z => readPath z.2 p * z.1)
      (((read_cont p).measurable.comp measurable_snd).mul measurable_fst))
  unfold value
  rw [integral_div]
  exact congrArg (· / (s.Z.re:ℂ)) hh

#print axioms XuGap.SeaEndpoint.swap_path
#print axioms XuGap.SeaEndpoint.jointReport
#print axioms XuGap.SeaEndpoint.joint_meas
#print axioms XuGap.SeaEndpoint.marked_haar

end XuGap.SeaEndpoint
