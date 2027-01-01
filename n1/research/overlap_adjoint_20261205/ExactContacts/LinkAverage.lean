import ExactContacts.FaceIntegral
import ExactContacts.APTree

/-!
# Integrating out one freely multiplicative link
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}

def rotateLink (l : Link n) (u : SU2) : Config n ≃ᵐ Config n :=
  MeasurableEquiv.piCongrRight fun j : Link n =>
    MeasurableEquiv.mulLeft (Pi.mulSingle (f:=fun _ => SU2) l u j)

omit [NeZero n] in
theorem rotateLink_at (u : SU2) (A : Config n) : rotateLink l u A l = u*A l := by
  change Pi.mulSingle (f:=fun _ => SU2) l u l * A l = _
  rw [Pi.mulSingle_eq_same]

omit [NeZero n] in
theorem rotateLink_off (u : SU2) (A : Config n) (a : j ≠ l) : rotateLink l u A j = A j := by
  change Pi.mulSingle (f:=fun _ => SU2) l u j * A j = _
  rw [Pi.mulSingle_eq_of_ne a,one_mul]

omit [NeZero n] in
theorem rotateLink_preserving (l : Link n) (u : SU2) :
    MeasurePreserving (rotateLink l u) (linkMeasure n) (linkMeasure n) :=
  measurePreserving_pi (α:=fun _ : Link n => SU2) (β:=fun _ => SU2)
    (fun _ => gaugeHaar) (fun _ => gaugeHaar)
    (f:=fun j v => Pi.mulSingle (f:=fun _ => SU2) l u j * v)
    fun _ => measurePreserving_mul_left _ _

omit [NeZero n] in
theorem freely_multiply (l : Link n) (R : ℝ)
    (f : Config n → ℝ) (w a b : Config n → SU2)
    (d : Continuous f) (ha : Continuous a) (hb : Continuous b)
    (e : ∀ u A, f (rotateLink l u A) = f A)
    (v : ∀ u A, w (rotateLink l u A) = a A * u * b A) :
    ∫ A, gaussian R (w A) * f A ∂linkMeasure n =
      faceAverage R * ∫ A, f A ∂linkMeasure n := by
  let F := fun A u => gaussian R (a A * u * b A) * f A
  have i : Integrable (Function.uncurry F) ((linkMeasure n).prod gaugeHaar) := by
    have k : Continuous (Function.uncurry F) :=
      ((gaussian_continuous R).comp (((ha.comp continuous_fst).mul continuous_snd).mul
        (hb.comp continuous_fst))).mul (d.comp continuous_fst)
    exact k.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have x (u : SU2) : (∫ A, F A u ∂linkMeasure n) =
      ∫ A, gaussian R (w A) * f A ∂linkMeasure n := by
    conv_rhs => rw [←(rotateLink_preserving l u).integral_comp']
    simp only [F,e,v]
  have y (A : Config n) : (∫ u, F A u ∂gaugeHaar) = faceAverage R * f A := by
    unfold F
    rw [integral_mul_const,integral_mul_left_eq_self (fun u => gaussian R (u*b A)),
      integral_mul_right_eq_self]
    rfl
  have q := integral_integral_swap i
  simp_rw [x,y] at q
  simpa only [integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul] using q.symm

end ExactContacts.Radial
