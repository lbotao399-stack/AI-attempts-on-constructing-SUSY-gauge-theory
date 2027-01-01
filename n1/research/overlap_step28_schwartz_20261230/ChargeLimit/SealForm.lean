import ChargeLimit.SealCoefficient
import ChargeLimit.JetCorrection

/-! The exact finite-temperature coarse bilinear form after subtracting the classical Schur energy. -/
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
open Force (chord)
open Haar (Links law Edge)
open TreeHaar (fill Free)
variable {U : GaugeField (N*2)} {V : GaugeField N} {A : Tree.Links N}
  {G : Links (Free N)} {η : ℝ}

def extension (N : ℕ+) : Tree.Links N →L[ℝ] Chart.Field N :=
  LinearMap.toContinuousLinearMap {
    toFun A := Chart.encode (Forest.optimum N A)
    map_add' A B := by rw [map_add]; rfl
    map_smul' t A := by rw [map_smul]; rfl }

abbrev Form (N : ℕ+) := Tree.Links N →L[ℝ] Tree.Links N →L[ℝ] ℝ

def classical (N : ℕ+) : Form N :=
  (hessian wilson 0).bilinearComp (extension N) (extension N)

def correction (r β : ℝ) (c : SU2 → ℝ) (N : ℕ+) : Form N :=
  (hessian (freeEnergy (confined r β c)) 0).bilinearComp (extension N) (extension N)
    - β • classical N

lemma correction_eq (r β : ℝ) (c : SU2 → ℝ) (A B : Tree.Links N) :
    correction r β c N A B =
      hessian (freeEnergy (confined r β c)) 0 (extension N A) (extension N B) -
      β * hessian wilson 0 (extension N A) (extension N B) := rfl

theorem Fit.diagonal (J : Fit η r) (h : Profile η c) (hb : 0 < β) (A : Tree.Links N) :
    correction r β c N A A / 2 = Fluctuation.shift β c (Tree.lift A) A := by
  obtain ⟨L⟩ := Chart.bounds h.valid
  have he := (J.coefficient h hb (Chart.optimum_mem A)).2
  rw [correction_eq,Fluctuation.shift]
  change (hessian _ 0 (Chart.encode (Forest.optimum N A)) (Chart.encode (Forest.optimum N A))
    - β * hessian wilson 0 (Chart.encode (Forest.optimum N A)) (Chart.encode (Forest.optimum N A))) / 2 = _
  rw [optimum_cost L]
  linarith only [he]

theorem Fit.symmetric (J : Fit η r) (h : Profile η c) (β : ℝ) (A B : Tree.Links N) :
    correction r β c N A B = correction r β c N B A := by
  have he := (J.smooth h N β).isSymmSndFDerivAt (by norm_num)
  have hw := (ordinary (0:Chart.Field N)).isSymmSndFDerivAt (by norm_num)
  rw [correction_eq,correction_eq]
  exact congrArg₂ (· - ·) (he _ _) (congrArg (β * ·) (hw _ _))

end ChargeLimit.BoxLaw
