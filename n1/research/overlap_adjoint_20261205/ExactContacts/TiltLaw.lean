import ExactContacts.CouplingDisk
import ExactContacts.WarmPair

/-!
# Nonnegative real weights with the original Wilson tilt
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb

structure TiltLaw (n : ℕ) [NeZero n] (P : Bool) where
  W : ℝ → Config n → ℝ
  cont : ∀ β, Continuous (W β)
  nn : ∀ β U, 0 ≤ W β U
  positive : ∀ β, 0 ≤ β → 0 < ∫ U, W β U ∂linkMeasure n
  tilt : ∀ β t U, Real.exp (t*deficit P U) * W β U =
    Real.exp t^(6*n^4) * W (β-t) U

variable {P : Bool}

def vacuumLaw (b : Geometry) (P : Bool) : TiltLaw b.n P where
  W := weight P
  cont := weight_continuous b P
  nn := weight_nonneg P
  positive := fun β y => by rw [weight_mass b];exact positive b P y
  tilt := weight_shift P

namespace TiltLaw

variable (l : TiltLaw n P)

def Z (β : ℝ) := ∫ U, l.W β U ∂linkMeasure n

def average (β : ℝ) :=
  (∫ U, deficit P U * l.W β U ∂linkMeasure n) / l.Z β

theorem integrable (β : ℝ) : Integrable (l.W β) (linkMeasure n) :=
  (l.cont β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem average_nonneg (β : ℝ) : 0 ≤ l.average β :=
  div_nonneg (integral_nonneg fun U => mul_nonneg (deficit_nonneg _ _) (l.nn β U))
    (integral_nonneg (l.nn β))

theorem average_int (β : ℝ) (p : 0 ≤ β) :
    l.average β * l.Z β = ∫ U, deficit P U * l.W β U ∂linkMeasure n :=
  div_mul_cancel₀ _ (l.positive β p).ne'

theorem vacuum_Z (b : Geometry) (P : Bool) (β : ℝ) :
    (vacuumLaw b P).Z β = mass P b.n β := weight_mass b P β

theorem vacuum_average (b : Geometry) (P : Bool) (β : ℝ) :
    (vacuumLaw b P).average β = mean P b.n β := by
  rw [average,vacuum_Z];rfl

theorem coupled (β t : ℝ) (U : Config n) :
    Real.exp (-t*deficit P U) * l.W β U =
    Real.exp (-t*(6*(n:ℝ)^4)) * l.W (β+t) U := by
  rw [l.tilt,←Real.exp_nat_mul,sub_neg_eq_add]
  push_cast
  ring_nf

end TiltLaw

end ExactContacts.Curvature
