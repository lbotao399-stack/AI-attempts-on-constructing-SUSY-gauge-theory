import TwistedVacuum.Fix
import TwistedVacuum.Invert

/-! Two copies of the original Haar space supply the two halves. -/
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


abbrev inside (a : Fin 4) (l : Link n) := low a l.1

def paste (a : Fin 4) (U V : Config n) : Config n :=
  clear a (stitch (inside a) U (mirror a V))

omit [NeZero n] in
theorem clear_cont (a : Fin 4) : Continuous (clear (n := n) a) :=
  (stitch_cont (hinge a)).comp (continuous_const.prodMk continuous_id)

theorem paste_cont (a : Fin 4) : Continuous (Function.uncurry (paste (n := n) a)) :=
  (clear_cont a).comp ((stitch_cont (inside a)).comp
    (continuous_fst.prodMk ((mirror_cont a).comp continuous_snd)))

theorem halves_integral (hn : EvenBox n) (a : Fin 4) (S : Axes)
    {F : Config n → ℝ} (hc : Continuous F)
    (hi : ∀ (g : Site n → SU2) (U : Config n), F (gauge S g U) = F U) :
    (∫ U, ∫ V, F (paste a U V) ∂linkMeasure n ∂linkMeasure n) = ∫ U, F U ∂linkMeasure n := by
  let H (U : Config n) := F (clear a U)
  have hh : Continuous H := hc.comp (clear_cont a)
  have e (U : Config n) : (∫ V, F (paste a U V) ∂linkMeasure n) =
      ∫ V, H (stitch (inside a) U V) ∂linkMeasure n := by
    have hm : Continuous (fun V => H (stitch (inside a) U V)) :=
      hh.comp ((stitch_cont (inside a)).comp (continuous_const.prodMk continuous_id))
    exact mp_integral (mirror_law a) hm.measurable
  simp_rw [e]
  exact (stitch_integral (ρ := gaugeHaar) (inside a) hh).trans (fixed_integral hn a S hc hi)

#print axioms TwistedVacuum.inside
#print axioms TwistedVacuum.paste
#print axioms TwistedVacuum.clear_cont
#print axioms TwistedVacuum.paste_cont
#print axioms TwistedVacuum.halves_integral

end TwistedVacuum
end
