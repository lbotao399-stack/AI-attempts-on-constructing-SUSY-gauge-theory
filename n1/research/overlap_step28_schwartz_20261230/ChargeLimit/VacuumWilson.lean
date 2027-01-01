import ChargeLimit.VacuumMatrix

/-! A smooth extension of the same doubled adjoint Wilson operator, including the prescribed antiperiodic sign. -/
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

open Matrix

abbrev Bundle (N : ℕ+) := Ambient (Haar.Edge N)

def color (a b : Fin 3) (X : Tree.Mat) :=
  (1/2:ℂ) * trace (pauli a * (X * pauli b * star X))

lemma color_smooth (a b : Fin 3) (m : ℕ) : ContDiff ℝ m (color a b) :=
  contDiff_const.mul ((traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap.contDiff.comp
    (contDiff_const.mul ((contDiff_id.mul contDiff_const).mul (starL' ℝ).contDiff)))

def hop (cut : Lattice N) (i : Fin 4) (X : Bundle N) : FieldOp N :=
  Matrix.of fun p q => if p.1 + unitStep i = q.1 then
    (if p.1 i = cut i then -1 else 1) * ((1 : Matrix (Fin 4) (Fin 4) ℂ) p.2.1 q.2.1 *
      color p.2.2 q.2.2 (X (p.1,i))) else 0

lemma hop_smooth (cut : Lattice N) (i : Fin 4) (m : ℕ) : ContDiff ℝ m (hop cut i) := by
  apply matrix_smooth
  intro p q
  simp only [hop,Matrix.of_apply]
  by_cases h : p.1 + unitStep i = q.1
  · simp only [if_pos h]
    exact contDiff_const.mul (contDiff_const.mul
      ((color_smooth _ _ m).comp (contDiff_apply ℝ _ _)))
  simp only [if_neg h]
  exact contDiff_const

def herm (cut : Lattice N) (X : Bundle N) : FieldOp N :=
  onSpin gammaFive * (-1 + ∑ i,
    ((1 - (1/2:ℝ) • (hop cut i X + star (hop cut i X))) +
      onSpin (gamma i) * ((1/2:ℝ) • (hop cut i X - star (hop cut i X)))))

lemma herm_eq (cut : Lattice N) (V : GaugeField N) :
    herm cut (point V) = hermitianWilson cut V := rfl

lemma herm_smooth (cut : Lattice N) (m : ℕ) : ContDiff ℝ m (herm cut) := by
  unfold herm
  refine contDiff_const.mul (contDiff_const.add (ContDiff.sum fun i _ => ?_))
  have h := hop_smooth cut i m
  have hs : ContDiff ℝ m (fun X => star (hop cut i X)) := (starL' ℝ).contDiff.comp h
  exact (contDiff_const.sub ((h.add hs).const_smul (1/2:ℝ))).add
    (contDiff_const.mul ((h.sub hs).const_smul (1/2:ℝ)))

end Vacuum

end ChargeLimit.Thermal
