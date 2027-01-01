import ChargeLimit.FourthSpin

/-! The color subspace singled out by the physical sine and cosine probes. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}
open Chart (Fiber Free seed sq)
variable {A : Tree.Links N} {j₀ : Fin 3}

def Monochrome (X : Chart.Field N) : Prop := (turns N).act (some 2) X = X
def Polarized (A : Tree.Links N) : Prop := Monochrome (seed N A)

lemma Monochrome.scale (h : Monochrome X) (t : ℝ) : Monochrome (t • X) := by
  unfold Monochrome at *
  rw [map_smul,h]

lemma Polarized.scale (h : Polarized A) (t : ℝ) : Polarized (t • A) := by
  rw [Polarized,map_smul]
  exact Monochrome.scale h t

lemma Monochrome.reverse (h : Monochrome X) (hj : j₀ ≠ 2) :
    (turns N).act (some j₀) X = -X := by
  funext i
  change Laplace.Probe.flip (some j₀) i.2 (X i) = -(X i)
  by_cases he : j₀ = i.2
  · have hi : 2 ≠ i.2 := by rwa [← he,ne_comm]
    have hh : Laplace.Probe.flip (some 2) i.2 (X i) = X i := congrFun h i
    simp only [Laplace.Probe.flip,reduceCtorEq,Option.some.injEq,hi,or_self,if_false] at hh
    rw [Laplace.Probe.flip,if_pos (Or.inr (congrArg some he))]
    exact hh.symm
  simp [Laplace.Probe.flip,he]

lemma Monochrome.reversed (h : Monochrome X) : Reversed X :=
  h.reverse (by decide : (0:Fin 3) ≠ 2)

lemma Polarized.fiber (h : Polarized A) (hf : Fiber A X) :
    Fiber A ((turns N).act (some 2) X) := by
  unfold Polarized Monochrome at h
  unfold Fiber
  intro x hx
  have he := congrFun h x
  have hi : X x = seed N A x := sub_eq_zero.mp (hf x hx)
  rw [Pi.sub_apply,sub_eq_zero]
  change Laplace.Probe.flip (some 2) x.2 (X x) = _
  rw [hi]
  exact he

lemma polarized_probe (i : Fin 4) (f : Screening.Sites N) :
    Polarized (Screening.probe i f) := by
  funext x
  change Laplace.Probe.flip (some 2) x.2 (seed N _ x) = _
  rw [Chart.component]
  by_cases hx : x.2 = 2
  · simp [Laplace.Probe.flip,hx]
  simp [Laplace.Probe.flip,Screening.probe,hx,Ne.symm hx]

end ChargeLimit.BoxLaw
