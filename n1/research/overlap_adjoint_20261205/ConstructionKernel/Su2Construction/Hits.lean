import Su2Construction.Definitions
import XuGap.WardAxes
import XuGap.WardDensity
import XuGap.WardHaar
import XuGap.WardWilson

/-! Differentiate the exact ordered polynomial, moving every source row
and every matrix factor. Products with a zero entry are not cancelled. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open Measured


def productHit {ι 𝕜 : Type} [Fintype ι] [DecidableEq ι] [CommRing 𝕜]
    (f df : ι → 𝕜) : 𝕜 :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, f j) * df i

def wordHit {N k : ℕ} (A dA : Matrix (Fin N) (Fin N) ℂ) (f df : Fin k → Fin N → ℂ) : ℂ :=
  if hN : N = 0 then 0 else
  if k ≤ N ∧ (N-k)%2 = 0 then
    let r := (N-k)/2
    let iAt : ℕ → Fin N := fun i => ⟨i%N,Nat.mod_lt _ (Nat.pos_of_ne_zero hN)⟩
    let rows := fun (π : Equiv.Perm (Fin N)) (v : Fin k → Fin N → ℂ) (j : Fin k) =>
      v j (π (iAt j.val))
    let pairs := fun (π : Equiv.Perm (Fin N)) (B : Matrix (Fin N) (Fin N) ℂ) (j : Fin r) =>
      B (π (iAt (k+2*j.val))) (π (iAt (k+2*j.val+1)))
    (∑ π : Equiv.Perm (Fin N),
      (((Equiv.Perm.sign π : ℤ):ℂ) * productHit (rows π f) (rows π df) *
        (∏ j, pairs π A j) +
       ((Equiv.Perm.sign π : ℤ):ℂ) * (∏ j, rows π f j) *
        productHit (pairs π A) (pairs π dA))) /
        ((2:ℂ)^r * (Nat.factorial r:ℂ))
  else 0

variable {n : ℕ} [NeZero n] (R : LinkRotation n) (β m : ℝ)
    {k : ℕ} (f : Config n → Fin k → Slot n → ℂ) (c : Config n → ℂ)

def movingWord (U : Config n) : ℂ :=
  c U * (gaugeFactor β U * fieldWord U m k (f U))

def matrixHit (U : Config n) : Op n :=
  fun i j => velocity R.flow (fun V => majoranaMatrix V m i j) U

def rowHit (U : Config n) : Fin k → Slot n → ℂ :=
  fun i j => velocity R.flow (fun V => f V i j) U

def movingHit (U : Config n) : ℂ :=
  velocity R.flow c U * (gaugeFactor β U * fieldWord U m k (f U)) +
    c U * (velocity R.flow (gaugeFactor β) U * fieldWord U m k (f U) +
      gaugeFactor β U * wordHit (orderedMatrix (majoranaMatrix U m))
        (orderedMatrix (matrixHit R m U)) (orderRows (f U)) (orderRows (rowHit R f U)))

end XuGap.Su2Construction
end
