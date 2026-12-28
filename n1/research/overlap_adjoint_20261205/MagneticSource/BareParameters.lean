import BareReadings

/-!
# Original cutoff, running mass-line eigenvalues and common compensation
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}
open MeasureTheory Filter Topology
variable {α : Type} [MeasurableSpace α] {m k : ℕ}
set_option synthInstance.maxHeartbeats 180000
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Link Mat2 fundamental colorBasis traceReal collar
  cutoffBump gaugeHaar linkMeasure plaquetteWeight)
variable {S : MagneticScales} {K : ℕ}
local instance (S : MagneticScales) : NeZero S.n := ⟨S.hn.ne'⟩

structure Micro (S : MagneticScales) where
  k : ℕ
  N : ℕ
  positive : 0 < k
  depth : 0 < N
  β : ℝ
  nonneg : 0 ≤ β
  eigenvalue : Fin N → ℝ
  wave : ∀ j, 0 < eigenvalue j
  u : ℝ

def Micro.L (a : Micro S) := 3^a.k
def Micro.side (a : Micro S) := S.n*a.L^a.N
def Micro.spacing (a : Micro S) := S.a/(a.L:ℝ)^a.N
def Micro.running (a : Micro S) := (a.L:ℝ)^(3*a.N) / ∏ j, a.eigenvalue j
def Micro.mass (a : Micro S) := a.spacing^4*S.h⁻¹^2*a.running

theorem micro_side (a : Micro S) : 0 < a.side := by
  unfold Micro.side Micro.L
  have p := S.hn
  positivity

theorem micro_period (a : Micro S) : (a.side:ℝ)*a.spacing = S.period := by
  have e : 0 < a.L := by unfold Micro.L; positivity
  rw [Micro.spacing,Micro.side,MagneticScales.period,Nat.cast_mul,Nat.cast_pow]
  field_simp
  ring

theorem micro_mass (a : Micro S) :
    a.mass = S.a^4*S.h⁻¹^2/((a.L:ℝ)^a.N * ∏ j, a.eigenvalue j) ∧ 0 < a.mass := by
  have e : 0 < a.L := by unfold Micro.L; positivity
  have l : 0 < ∏ j, a.eigenvalue j := prod_pos fun i _ => a.wave i
  have q := S.ha
  have z := S.hh
  refine ⟨?_,?_⟩
  · rw [Micro.mass,Micro.spacing,Micro.running,mul_comm 3,pow_mul]
    field_simp
    ring
  · unfold Micro.mass Micro.running Micro.spacing
    positivity

theorem running_identity (a : Micro S) :
    (∏ j, ((a.L:ℝ)^3)⁻¹ * a.eigenvalue j) * a.running = 1 := by
  have e : 0 < a.L := by unfold Micro.L; positivity
  have l : 0 < ∏ j, a.eigenvalue j := prod_pos fun i _ => a.wave i
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,inv_pow,←pow_mul,Micro.running]
  field_simp

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.micro_side
#print axioms XuGap.MagneticGrid.micro_period
#print axioms XuGap.MagneticGrid.micro_mass
#print axioms XuGap.MagneticGrid.running_identity
