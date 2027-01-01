import ChargeLimit.VacuumProjector
import ChargeLimit.VacuumWilson

/-! Ambient continuation of the actual massless overlap and its oriented Pfaffian at every regular field. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Vacuum
open Laplace (point Ambient)
open Tree (Tangent)
open Model (Smooth)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

open YM.CF

def dirac (cut : Lattice N) (X : Bundle N) :=
  (1/2:ℝ) • (1 - onSpin (N:=N) gammaFive) +
    onSpin gammaFive * projector (herm cut X)

lemma dirac_value (cut : Lattice N) (h : Regular V) :
    dirac cut (point V) = overlap cut V := by
  rw [dirac,herm_eq,← overlap_is cut V h,overlap_split,hermitian_is]

lemma dirac_smooth (cut : Lattice N) (h : Regular V) (m : ℕ) :
    ContDiffAt ℝ m (dirac cut) (point V) := by
  have he : ContDiffAt ℝ m (projector (n:=Component N)) (herm cut (point V)) := by
    rw [herm_eq]
    exact at_regular m cut h
  exact contDiffAt_const.add (contDiffAt_const.mul
    (he.comp (point V) (herm_smooth cut m).contDiffAt))

def factor (cut : Lattice N) (X : Bundle N) : ℝ :=
  (pfaffian (pairs N) (onSpin chargeConj * dirac cut X) /
    pfaffian (pairs N) (onSpin chargeConj)).re

lemma factor_value (cut : Lattice N) (h : Regular V) :
    factor cut (point V) = (gluinoIntegral cut V 0 0).re := by
  rw [factor,dirac_value cut h,gluinoIntegral,massless,add_zero]

lemma factor_smooth (cut : Lattice N) (h : Regular V) (m : ℕ) :
    ContDiffAt ℝ m (factor cut) (point V) := by
  have hd : ContDiffAt ℝ m (fun X => onSpin chargeConj * dirac cut X) (point V) :=
    contDiffAt_const.mul (dirac_smooth cut h m)
  exact Complex.reCLM.contDiff.contDiffAt.comp (point V)
    (((pfaffian_smooth (pairs N) m).contDiffAt.comp (point V) hd).div_const _)

lemma positive (cut : Lattice N) :
    0 < factor cut (point (1:GaugeField N)) := by
  rw [factor_value cut (V:=1) trivial_regular]
  exact (Complex.lt_def.mp (gluino_free cut)).1

def potential (cut : Lattice N) (X : Bundle N) := Real.log (factor cut X)

lemma regularity (cut : Lattice N) (m : ℕ) :
    ContDiffAt ℝ m (potential cut) (point (1:GaugeField N)) :=
  (factor_smooth cut (V:=1) trivial_regular m).log (positive cut).ne'

end Vacuum

end ChargeLimit.Thermal
