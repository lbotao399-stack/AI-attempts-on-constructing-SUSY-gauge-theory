import YM.CF.Kennel.Alive
import ActualAuthorCubeLinkGermTwoJet432
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Actual author raw stationary curve at any stage, the very baby F z
used in the matter estimates. The ordinary raw gauge stationarity
receipt gives the local matrix smoothness, not a new independent curve.
No identification of the full BlockStep law is asserted. -/
noncomputable section
set_option autoImplicit false
namespace YM.CF.Kennel
open YM Function Filter Lattice Wilson Laurent Precision Tree Finset Exterior Extra
  Bloch Lat Rush Cube Scroll SU Peaks Dial Fock Thera Nacre Branch Drapes Tulip Paige
  Spire Vault Font
open scoped Topology ContDiff BigOperators Matrix.Norms.L2Operator MatrixOrder
attribute [local instance] opCStarAlgebra

variable {N X : Side} {T : RG.StepData (More N) (More X)}
  {F : Forest T.ratio} {z : Cloud N → AxisChart SU.group F}

/-- The actual physical smoothness of each raw stationary bond, in the
same op-matrix norm as the local Cube.links derivative. -/
theorem actualAuthorBabyRawFundSmooth432 (H : Nativity F z)
    (e : Edge (Site (More X))) :
    ContDiffAt ℝ ω (fun x => SU.fund (baby F z x e)) 0 := by
  exact wind_q (baby F z) 0 H.army.1 e

theorem actualAuthorBabyRayFundSmooth432 (H : Nativity F z)
    (x : Cloud N) (e : Edge (Site (More X))) :
    ContDiffAt ℝ ω (fun t : ℝ => SU.fund (baby F z (t • x) e)) 0 := by
  have h := actualAuthorBabyRawFundSmooth432 H e
  have hr : ContDiffAt ℝ ω (fun t : ℝ => t • x) 0 :=
    contDiffAt_id.smul contDiffAt_const
  have h' : ContDiffAt ℝ ω (fun y => SU.fund (baby F z y e)) ((0:ℝ) • x) := by
    simpa only [zero_smul] using h
  exact h'.comp 0 hr

/-- The actual raw Gold stationary chart's known installed linear response. -/
theorem actualAuthorBabyChartTangent432 (H : Nativity F z)
    {A0 : Matrix (Body 1 (More X)) (Body 1 (More N)) ℝ}
    (hGuess : Guessed F A0 z) (x : Cloud N) :
    fderiv ℝ (Iteration.chartOf F z) 0 x = Iteration.Channel.rising F A0 x := by
  obtain ⟨_,_,_,_,_,_,_,hc,_,_,_,_⟩ := H.was
  exact Iteration.chart_tangent z hc hGuess x

/-- The measured raw matrix jets of the actual stationary curve. -/
def actualAuthorBabyRay432 (x : Cloud N) (e : Edge (Site (More X))) :
    ℝ → Op SU.F :=
  fun t => SU.fund (baby F z (t • x) e)

/-- No assumed global differentiability and no arbitrary missing
physical derivative: the true local Gold stationary curve supplies the
two raw jets, then the literal author hard-link product gives the
retained second derivative. -/
theorem actualAuthorBabyHardSecond432 (H : Nativity F z)
    (x : Cloud N) (y : Site X) (i : Axis) :
    let a := actualAuthorBabyRay432 (F:=F) (z:=z) x (node y,i)
    let b := actualAuthorBabyRay432 (F:=F) (z:=z) x (node y+step i,i)
    HasDerivAt (deriv (fun t : ℝ => SU.fund (links (baby F z (t • x)) (y,i))))
      (deriv (deriv a) 0 + deriv (deriv b) 0 +
        (2:ℕ) • (deriv a 0 * deriv b 0)) 0 := by
  dsimp only
  let V : ℝ → RLink (More X) SU.E := fun t => baby F z (t • x)
  let a := actualAuthorBabyRay432 (F:=F) (z:=z) x (node y,i)
  let b := actualAuthorBabyRay432 (F:=F) (z:=z) x (node y+step i,i)
  have hV : V 0 = 1 := by simp [V,H.flat]
  have h₀ : SU.fund (V 0 (node y,i)) = 1 := by rw [hV]; exact fund_one
  have h₁ : SU.fund (V 0 (node y+step i,i)) = 1 := by rw [hV]; exact fund_one
  have ha : ContDiffAt ℝ ω a 0 := actualAuthorBabyRayFundSmooth432 H x _
  have hb : ContDiffAt ℝ ω b 0 := actualAuthorBabyRayFundSmooth432 H x _
  have ha' : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt a (deriv a t) t := by
    filter_upwards [ha.eventually (by simp)] with t ht
    exact (ht.differentiableAt (by simp)).hasDerivAt
  have hb' : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt b (deriv b t) t := by
    filter_upwards [hb.eventually (by simp)] with t ht
    exact (ht.differentiableAt (by simp)).hasDerivAt
  have haa : HasDerivAt (deriv a) (deriv (deriv a) 0) 0 := by
    exact ((ha.derivWithin (m:=1) (by simp)).differentiableAt (by simp)).hasDerivAt
  have hbb : HasDerivAt (deriv b) (deriv (deriv b) 0) 0 := by
    exact ((hb.derivWithin (m:=1) (by simp)).differentiableAt (by simp)).hasDerivAt
  exact actualAuthorCubeLinkSecondGerm432 V y i (deriv a) (deriv b)
    (deriv (deriv a) 0) (deriv (deriv b) 0) h₀ h₁ ha' hb' haa hbb

end YM.CF.Kennel
#print axioms YM.CF.Kennel.actualAuthorBabyHardSecond432
