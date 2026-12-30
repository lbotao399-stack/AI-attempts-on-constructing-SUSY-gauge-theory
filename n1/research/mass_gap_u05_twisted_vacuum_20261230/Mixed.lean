import TwistedVacuum.Color

/-! The two endpoints are the original Wilson kernels of A and P. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
variable {n : ℕ} [NeZero n]
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01

def walk (S : Axes) (U : Config n) (μ : Fin 4) : Op n :=
  if μ ∈ S then Magnetic.shift U μ else shift U μ

def dressed (S : Axes) (U : Config n) (μ : Fin 4) (x : Site n) : ColorM :=
  if μ ∈ S then adMatrix (Magnetic.seamLink U x μ) else
    spinSeam x μ • adMatrix (U (x,μ))

def mixed (S : Axes) (U : Config n) : Op n :=
  chir * (-1 + ∑ μ : Fin 4, ((1 - (1/2:ℂ) • (walk S U μ + star (walk S U μ))) +
    liftSpin (gammaSpin μ) * ((1/2:ℂ) • (walk S U μ - star (walk S U μ)))))

theorem mixed_A (U : Config n) : mixed ∅ U = wilsonH U := by
  simp only [mixed,walk,Finset.not_mem_empty,ite_false]
  rfl

theorem mixed_P (U : Config n) : mixed Finset.univ U = Magnetic.wilsonH U := by
  simp only [mixed,walk,Finset.mem_univ,ite_true]
  rfl

theorem walk_block (S : Axes) (U : Config n) (μ : Fin 4) :
    walk S U μ = blockShift (advancePerm μ) (fun x => fiberColor (dressed S U μ x)) := by
  ext i j
  by_cases h : μ ∈ S <;> by_cases h1 : j.1 = advance i.1 μ <;>
    by_cases h2 : i.2.1 = j.2.1 <;>
      simp [walk,dressed,h,Magnetic.shift,shift,blockShift,advancePerm,fiberColor,adMatrix,
        Matrix.kronecker,Matrix.kroneckerMap,Matrix.one_apply,h1,h2]

#print axioms TwistedVacuum.walk
#print axioms TwistedVacuum.dressed
#print axioms TwistedVacuum.mixed
#print axioms TwistedVacuum.mixed_A
#print axioms TwistedVacuum.mixed_P
#print axioms TwistedVacuum.walk_block

end TwistedVacuum
end
