import SeaChiral.Closed
import SeaChiral.Point

/-! A different finite mass partition and pair of rows can be chosen at each singular height. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaChiral

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
variable (r : FixedRegulator) {ι : Type*} (I : Finset ι) (F : ι → Row r.geometry.n)
variable (U : r.gaugeConfig) {t D : ℝ}

structure Scan {n : ℕ} [NeZero n] {ι : Type*} (I : Finset ι) (U : Config n) (t D : ℝ) where
  coeff : ℝ → ι → ℂ
  right : ℝ → Row n
  size : ℝ → ℕ
  mass : ℝ → ℕ → ℝ
  sorted : ∀ c ∈ spectrumRows U, Monotone (mass c)
  start : ∀ c ∈ spectrumRows U, 0 ≤ mass c 0
  stop : ∀ c ∈ spectrumRows U, mass c (size c) ≤ t
  unit : ∀ c ∈ spectrumRows U, ∑ i ∈ I, ‖coeff c i‖^2 ≤ 1
  total : ∑ c ∈ spectrumRows U, component U (dual (right c)) c ^ 2 ≤ D

def rawAt (p : Scan I U t D) (c m : ℝ) :=
  value r (synthesis I F (p.coeff c)) (p.right c) U m c

def amount (p : Scan I U t D) :=
  ∑ c ∈ spectrumRows U, ‖rawAt r I F U p c (p.mass c 0)‖

def travel (p : Scan I U t D) :=
  ∑ c ∈ spectrumRows U, length (rawAt r I F U p c) (p.size c) (p.mass c)

def splitBound (d H D k : ℝ) := (1 / (2*k)) * (d * D) + (k / 2) * H

theorem accountable (ht : 0 < t) (hu : t ≤ 1) {d k : ℝ} (hd : 0 ≤ d) (hk : 0 < k)
    (p : Scan I U t D) (v : ℝ → ℝ)
    (h : ∀ c ∈ spectrumRows U,
      v c ^ 2 ≤ (d * component U (dual (p.right c)) c ^ 2) *
      (density r t U * speed U t (dual (synthesis I F (p.coeff c))) c ^ 2)) :
    ∑ c ∈ spectrumRows U, v c ≤ splitBound d (SeaIsotropy.aggregate r I F t U) D k := by
  apply le_trans (Finset.sum_le_sum (s:=spectrumRows U) (fun c hc =>
    split_cost (mul_nonneg hd (sq_nonneg _)) (mul_nonneg
      (density_nn r U ht hu) (sq_nonneg _)) hk (h c hc)))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,splitBound]
  exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p.total hd)
    (by positivity)) (mul_le_mul_of_nonneg_left
      (aggregate_bound r I F ht hu U p.coeff p.unit) (by positivity))

#print axioms XuGap.SeaChiral.Scan
#print axioms XuGap.SeaChiral.rawAt
#print axioms XuGap.SeaChiral.amount
#print axioms XuGap.SeaChiral.travel
#print axioms XuGap.SeaChiral.splitBound
#print axioms XuGap.SeaChiral.accountable

end XuGap.SeaChiral
