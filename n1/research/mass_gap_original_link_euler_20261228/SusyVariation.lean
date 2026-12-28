import XuGap.TransportDivergence
import XuGap.EulerTests

/-!
# Both endpoints of the original untwisted variation

Use g times (11) of ward20_current_and_defect.md. Thus the link
factor is g²/2 and the shift is 2 γ(F) ξ. The spinor carries all
four components, in the same fundamental domain as the field.
At the far endpoint both AP signs cancel in the spinor bilinear.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open ActualMicroscopicRowsU01
variable (r : ActualU1FiniteRegulator) (ξ : Site r.geometry.n → Fin 4 → ℂ)
    (g : ℝ) (l : Link r.geometry.n) (a : Fin 3)

def susyEndpoint (x : Site r.geometry.n) (μ s : Fin 4) : ℂ :=
  ((chargeSpin * gammaSpin μ) *ᵥ ξ x) s

def susyTransport (V : r.gaugeConfig) (i : r.slots) : ℂ :=
  ((g:ℂ)^2 / 2) * (
    (if i.1 = l.1 ∧ i.2.2 = a then susyEndpoint r ξ l.1 l.2 i.2.1 else 0) +
    (if i.1 = advance l.1 l.2 then
      (ActualFiniteSU2OverlapU01.adjColor (V l) a i.2.2 : ℂ) *
        susyEndpoint r ξ (advance l.1 l.2) l.2 i.2.1 else 0))

def susyShift (V : r.gaugeConfig) (i : r.slots) : ℂ :=
  2 * (curvatureSpin V i.1 i.2.2 *ᵥ ξ i.1) i.2.1

theorem susyEndpoint_seam (s : Fin 4) (z : ℂ) :
    (ActualFiniteSU2OverlapU01.spinSeam l.1 l.2 * z) *
      (ActualFiniteSU2OverlapU01.spinSeam l.1 l.2 * susyEndpoint r ξ (advance l.1 l.2) l.2 s) =
      z * susyEndpoint r ξ (advance l.1 l.2) l.2 s := by
  unfold ActualFiniteSU2OverlapU01.spinSeam
  split <;> ring

theorem susyTransport_stationary (V : r.gaugeConfig) (t : ℝ) :
    susyTransport r ξ g l a (oneLinkPath l a (t,V)) = susyTransport r ξ g l a V := by
  funext i
  simp only [susyTransport,oneLink_adjoint_fixed]

theorem susyTransport_divergence (V : r.gaugeConfig) (i : r.slots) :
    linkAction l a (fun W => susyTransport r ξ g l a W i) V = 0 :=
  linkAction_stationary l a _ V (fun t => congrFun (susyTransport_stationary r ξ g l a V t) i)

theorem susyTransport_row : LinkRow r l a (susyTransport r ξ g l a) := by
  intro i p _
  unfold susyTransport
  refine (pathC1_const _).mul ((pathC1_const _).add (pathC1_ite _ ?_ (pathC1_const _)))
  exact (moving_adjoint (u := fun z => oneLinkPath l a z l)
    (oneLink_regular l a p l) _ _).complex.mul (pathC1_const _)

theorem susyShift_row : LinkRow r l a (susyShift r ξ) := by
  intro i p _
  unfold susyShift mulVec dotProduct
  refine (pathC1_const _).mul (pathC1_sum _ (fun j _ => ?_))
  exact (((oneLink_regular l a).spin _ _).entry _ _).mul (pathC1_const _)

theorem susyEquation_row : LinkRow r l a
    (fun V => susyShift r ξ V ᵥ* actualU1Form r V) := by
  intro i p hp
  unfold vecMul dotProduct
  exact pathC1_sum _ fun j _ =>
    (susyShift_row r ξ l a j p hp).mul ((linkForm_C1 r l a p hp).entry j i)

end XuGap

#print axioms XuGap.susyEndpoint_seam
#print axioms XuGap.susyTransport_stationary
#print axioms XuGap.susyTransport_divergence
#print axioms XuGap.susyTransport_row
#print axioms XuGap.susyShift_row
#print axioms XuGap.susyEquation_row
