import Su2Construction.Finite
import Su2Construction.HaarStatement
import Su2Construction.SmoothRows
import Su2Construction.Translation

/-! Combine the finite construction and the differentiated full Haar law. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open Measured

theorem proveHaarLaw (r : FixedRegulator) (m : ℝ) (hm : 0 ≤ m) : HaarLaw r m where
  generator := fun l a => ⟨color_nontrivial l a, single_tangent l a⟩
  smooth_test := smooth_test
  uniform_test := uniform_test
  smooth_currents := fun R U => smooth_currents R U
  smooth_equation := fun R U g hg h =>
    smooth_equation R U r.spacing m g hg ((closed_slack r U h).trans_lt (by norm_num))
  hit_bump := hit_bump
  hit_collar := hit_collar
  hit_density := fun R => hit_density R r.beta
  full_gauge_hit := fun R => full_gauge_hit R r.beta
  mass_hit := fun R U h =>
    mass_hit R U m ((actual_slack_admitted r.beta U h).trans_lt (by norm_num))
  dead_hit := fun R q => dead_hit r R m q.rows
  translated_request := fun R => translated_request r R m
  haar_undivided := fun R q => haar_undivided r R m q.rows
  translated_derivative := fun R q c => translated_derivative r R m q c hm

theorem regulated_construction : RegulatedConstruction :=
  ⟨finite_construction,fun r m hm => ⟨finite_stage r m hm,proveHaarLaw r m hm⟩,
    fun s => ⟨finite_stage s.reference s.mass (residual_mass_nonneg s),
      proveHaarLaw s.reference s.mass (residual_mass_nonneg s), measured_residual s⟩⟩

#print axioms regulated_construction

end XuGap.Su2Construction
end
