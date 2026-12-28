import LocalBounds.Continuum
import UnitTime

/-!
# Uniform full-output estimates for time-line smearing

The input is restricted once to energy 1. The output norm uses the
entire sum of spectral shells, including in the adjoint column.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

def price (C : ℝ) (n : ℕ) (f : TimeTest) :=
  2 * (unitCost 2 n (C*2^n) * blockTest volume (1:ℝ) (2+n+2) f *
    (1+(1:ℝ))^(2+n+2))

theorem price_nonneg {C : ℝ} (h : 0 ≤ C) (n : ℕ) (f : TimeTest) :
    0 ≤ price C n f := by
  have h' := unitCost_nonneg 2 n (by positivity : 0 ≤ C*2^n)
  have i := apply_nonneg (blockTest volume (1:ℝ) (2+n+2)) f
  unfold price
  positivity

theorem read_bound (g : Generators m) (pos : ∀ u : D, 0 ≤ (⟪u,s.energy u⟫_ℂ).re)
    (A : Point s) (x : Spacetime) (f : TimeTest) (B : Ops D)
    (eq : B.act = (Chart.line x).smear g pos A f) :
    ‖s.right zero_le_one B‖ ≤ price A.cost A.order f := by
  let a := s.input (e:=1) zero_le_one (n:=1) (by decide) (by simp)
  let T := Temporal.atPoint g pos A x
  apply ContinuousLinearMap.opNorm_le_bound _ (price_nonneg A.nonneg _ _)
  intro v
  change ‖B.act (a.includeBand v)‖ ≤ _
  rw [eq]
  refine (s.summation_bound _).trans ?_
  have b := T.energy 2 f (a.includeBand v)
  have hn := unitCost_nonneg 2 A.order T.nonneg
  have hi := apply_nonneg (blockTest volume (1:ℝ) (2+A.order+2)) f
  have z := a.bound (2+A.order+2) v
  rw [Nat.cast_one] at z
  refine (mul_le_mul_of_nonneg_left
    (b.trans (mul_le_mul_of_nonneg_left z (mul_nonneg hn hi))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold price
  simp only [mul_assoc]
  rfl

def left (g : Generators m) : BandFlow H 1 :=
  flow (g.left 1 zero_lt_one 0) (by
    rw [norm_smul Complex.I _,Complex.norm_I,one_mul]
    exact g.cone _ zero_lt_one 0)
    (m.tr 1).l0 (m.tr 1).normL (m.tr 1).mulL

def right (g : Generators m) : BandFlow H 1 :=
  flow (g.right 1 zero_lt_one 0) (by
    rw [norm_smul (-Complex.I) _,norm_neg,Complex.norm_I,one_mul]
    exact g.cone _ zero_lt_one 0)
    (m.tr 1).r0 (m.tr 1).normR (fun x y => by rw [add_comm,(m.tr 1).mulR])

theorem time (g : Generators m) (Y : OpH) (x : Spacetime) (t : ℝ) :
    (m.tr 1).orbit Y (x + t • Continuum.basis 0) =
      (left g).U t * (m.tr 1).orbit Y x * (right g).U t :=
  split_orbit _ _ _ _

#print axioms XuGap.EnergyUnits.price_nonneg
#print axioms XuGap.EnergyUnits.read_bound
#print axioms XuGap.EnergyUnits.time
end EnergyUnits
end XuGap
