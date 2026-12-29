import XuGap.WardCenteredLink
import XuGap.WardCutoff
import XuGap.WardLocalWords

/-!
# The gauge equation with moving exterior tests

Both smoothness and the derivative of a test are needed only in the
open Wilson neighborhood. The weighted integrand is locally zero on
the rest of the compact link group.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable {n : ℕ} [NeZero n] (R : LinkRotation n)

def Carried (x dx : Config n → Bra (Slot n)) : Prop :=
  ∀ U, WilsonOpen U →
    Span (localDomain n R.flow U) x ∧ Moving (fun t => x (R.flow.move t U)) (dx U) 0

variable {R} {x dx : Config n → Bra (Slot n)} (β m : ℝ)

theorem carried_one (R : LinkRotation n) :
    Carried R (fun _ => 1) (fun _ => 0) := fun _ _ => ⟨.unit, Moving.fixed _⟩

theorem Carried.along (h : Carried R x dx) (U : Config n) :
    Along R.flow (fun V => centeredValue β m V (x V)) U := by
  by_cases hu : WilsonOpen U
  · exact (h U hu).1.regular (centeredValue β m) (fun a => centered_along R β m U a)
  · apply along_congr (along_const (0:ℂ))
    filter_upwards [supported_ball U hu β] with V hv
    rw [(centered_dead R β m V hv).1,LinearMap.zero_apply]

def carriedResponse (R : LinkRotation n) (β m : ℝ) (x dx : Config n → Bra (Slot n))
    (U : Config n) : ℂ :=
  centeredValue β m U (dx U) + centeredResponse R β m U (x U)

theorem Carried.derivative (h : Carried R x dx) (U : Config n) :
    HasDerivAt (fun t => centeredValue β m (R.flow.move t U) (x (R.flow.move t U)))
      (carriedResponse R β m x dx U) 0 := by
  by_cases hu : WilsonOpen U
  · have hd := (h U hu).2 (fun t => centeredValue β m (R.flow.move t U))
      (centeredResponse R β m U) (centered_fixed R β m U)
    simpa only [carriedResponse,R.flow.zero] using hd
  · have hh := supported_ball U hu β
    obtain ⟨hv,hg⟩ := centered_dead R β m U hh.self_of_nhds
    rw [carriedResponse,hv,hg,LinearMap.zero_apply,LinearMap.zero_apply,zero_add]
    have ht : Tendsto (fun t => R.flow.move t U) (𝓝 0) (𝓝 U) := by
      simpa only [ContinuousAt,R.flow.zero] using (R.flow.path U).continuousAt (x := 0)
    apply (hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [ht.eventually hh] with t ht'
    rw [(centered_dead R β m _ ht').1,LinearMap.zero_apply]

theorem Carried.velocity_eq (h : Carried R x dx) :
    velocity R.flow (fun V => centeredValue β m V (x V)) = carriedResponse R β m x dx :=
  funext fun U => (h.derivative β m U).deriv

theorem Carried.continuous (h : Carried R x dx) :
    Continuous (carriedResponse R β m x dx) := by
  rw [← h.velocity_eq β m]
  exact continuous_iff_continuousAt.mpr fun U => (h.along β m U).2.1

theorem Carried.ward (h : Carried R x dx) :
    (∫ U, carriedResponse R β m x dx U ∂linkMeasure n) = 0 := by
  rw [← h.velocity_eq β m]
  exact along_haar R (h.along β m)

#print axioms XuGap.Measured.Carried
#print axioms XuGap.Measured.carried_one
#print axioms XuGap.Measured.Carried.along
#print axioms XuGap.Measured.carriedResponse
#print axioms XuGap.Measured.Carried.derivative
#print axioms XuGap.Measured.Carried.velocity_eq
#print axioms XuGap.Measured.Carried.continuous
#print axioms XuGap.Measured.Carried.ward

end XuGap.Measured
