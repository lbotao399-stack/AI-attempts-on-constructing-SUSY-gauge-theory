import ExactContacts.SquareTrace
import ExactContacts.BulkLog
import ExactContacts.WordDegree

/-!
# Uniform visibility of an arbitrarily shifted squared plaquette trace
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

def faceDifference (z : ℂ) (U : Config n) := (face U 0 0 1 : ℂ) - z

theorem faceDifference_visible (he : Even n) (p : 1 ≤ R) (z : ℂ) :
    Visible R (1/(2*R^2)) (faceDifference (n:=n) z) := by
  intro f
  obtain ⟨u,h,w⟩ := scaled_link p
  have e : traceReal (fundamental 1) = 2 := by
    change traceReal (1 : Mat2) = 2
    norm_num [traceReal,Matrix.trace,Fin.sum_univ_two]
  have m (v : SU2) (k : ‖(1:Mat2)-fundamental v‖ ≤ 2/R) (l : Link n) :
      ‖(1:Mat2)-fundamental (alternating n v l)‖ ≤ 2/R := by
    rw [alternating]
    split
    · exact k
    rw [show fundamental 1 = 1 from rfl, sub_self, norm_zero]
    positivity
  let V := fun v => TwistedVacuum.gauge ∅ f (alternating n v)
  have s : faceDifference z (V u) - faceDifference z (V 1) =
      ((4 - traceReal (fundamental u)^2 : ℝ) : ℂ) := by
    simp only [faceDifference,V,plaquette_trace,face,stripe_face he,e]
    norm_num
  have t := norm_sub_le (faceDifference z (V u)) (faceDifference z (V 1))
  rw [s,Complex.norm_real,Real.norm_eq_abs] at t
  have q := w.trans ((le_abs_self _).trans t)
  rw [show 1/R^2 = 2*(1/(2*R^2)) by ring] at q
  by_cases l : 1/(2*R^2) ≤ ‖faceDifference z (V u)‖
  · exact ⟨alternating n u,m u h,l⟩
  refine ⟨alternating n 1,m 1 ?_,?_⟩
  · rw [show fundamental 1 = 1 from rfl,sub_self,norm_zero]
    positivity
  change _ ≤ ‖faceDifference z (V 1)‖
  linarith only [q,l]

theorem face_family (he : Even n) (p : 1 ≤ β) (z : Site n → ℂ) :
    localFamily 8 1 β (1/(2*(β+1))) 0 (fun x => faceDifference (z x)) := by
  intro x
  refine ⟨?_,?_,?_,?_⟩
  · exact (Complex.continuous_ofReal.comp
      (continuous_const.sub ((traceReal_continuous.comp (plaquette_continuous _ _ _)).pow 2))).sub
      continuous_const
  · exact fun h u => (face_section h u 0).sub (Section.const h _ _)
  · intro U V e
    have t := Near.same (0 : Site n)
    change faceDifference (z x) U = faceDifference (z x) V
    rw [faceDifference,faceDifference,face,face,plaquette,plaquette,
      e _ (t.at_link (by decide) 0),e _ ((t.next 0).at_link le_rfl 1),
      e _ ((t.next 1).at_link le_rfl 0),e _ (t.at_link (by decide) 1)]
  have t := faceDifference_visible he (Real.one_le_sqrt.mpr (by linarith : 1 ≤ β+1)) (z x)
  rwa [Real.sq_sqrt (by linarith)] at t

end ExactContacts.Fluctuation
