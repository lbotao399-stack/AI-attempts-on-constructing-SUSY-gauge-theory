import TwistedVacuum.Layer

/-! Continuity of all original and partially twisted densities and their factorizations. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]
variable {a μ ν : Fin 4} {x : Site n}


theorem route_cont (S : Axes) (x : Site n) (μ ν : Fin 4) :
    Continuous (fun U => route S U x μ ν) :=
  (continuous_apply _).mul ((glue_cont S x μ).comp (continuous_apply _))

theorem cell_cont (β : ℝ) (S : Axes) (x : Site n) (μ ν : Fin 4) :
    Continuous (fun U => cell β S U x μ ν) := by
  have hp : Continuous (fun u => plaquetteWeight β u) :=
    (Real.continuous_exp.comp (continuous_const.mul traceReal_continuous)).mul collar_continuous
  exact hp.comp (fundamental_continuous.comp
    ((route_cont S x ν μ).inv.mul (route_cont S x μ ν)))

theorem density_cont (β : ℝ) (S : Axes) :
    Continuous (density (n := n) β S) := by
  unfold density
  refine continuous_finset_prod _ fun x _ => continuous_finset_prod _ fun μ _ =>
    continuous_finset_prod _ fun ν _ => ?_
  split
  · exact cell_cont _ _ _ _ _
  · exact continuous_const

theorem cut_cont (hn : EvenBox n) (β : ℝ) (a : Fin 4) (S : Axes) :
    Continuous (Function.uncurry (cut (across β a) (board (n := n) a) (bulk β a S))) := by
  have h := (density_cont β (S.erase a) (n := n)).comp (paste_cont a)
  simpa only [Function.comp_def,Function.uncurry,factor_identity hn] using h

theorem exit_cont (hn : EvenBox n) (β : ℝ) (a : Fin 4) (S : Axes) :
    Continuous (Function.uncurry
      (exit (across β a) (rotate a S) (board (n := n) a) (bulk β a S))) := by
  have h := (density_cont β S (n := n)).comp (paste_cont a)
  simpa only [Function.comp_def,Function.uncurry,factor hn] using h

#print axioms TwistedVacuum.route_cont
#print axioms TwistedVacuum.cell_cont
#print axioms TwistedVacuum.density_cont
#print axioms TwistedVacuum.cut_cont
#print axioms TwistedVacuum.exit_cont

end TwistedVacuum
end
