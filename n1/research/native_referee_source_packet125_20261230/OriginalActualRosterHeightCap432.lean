import OriginalActualPhysicalHeightCap432
import OriginalGroupedHistory851

namespace ActualU08RosterHeightCap432
open scoped BigOperators Matrix
open Matrix Equiv MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open Overlap.SeaMass.GroupedCharge U08Rect OriginalActualPairedGram432
noncomputable section

variable {Ω:Type*}[MeasurableSpace Ω] {n:ℕ}[NeZero n] {k r:ℕ} {σ:Type*}[DecidableEq σ]

/-- The actual retained original centered covariance, with its paired spectral
coordinates. This is the specialized finite-index source of the existing
original retained physical spectral read, not an arbitrary independent matrix. -/
structure ActualSpectralRead (R:OriginalHistoryRoster Ω n)(m:ℝ) where
  basis:Ω→Matrix (Slot n) (PIndex k) ℂ
  weight:Ω→Fin k→ℂ
  tag:Ω→Fin k→σ
  hCov:∀ ω,originalCenteredCov (R.gauge ω) m=
    basis ω*weightedPair (weight ω)*(basis ω)ᵀ

def pickedRawMatrix (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(ω:Ω)(t:PIndex r→ℕ):
    Matrix (Slot n) (PIndex r) ℂ:=fun x q=>
  match t q with
  | 0=>rows ω q 0 x
  | j+1=>rows ω q (j+1) x-rows ω q j x

def pickedSpectralMatrix (R:OriginalHistoryRoster Ω n)(m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(ω:Ω)(t:PIndex r→ℕ):Matrix (PIndex k) (PIndex r) ℂ:=
  (S.basis ω)ᵀ*pickedRawMatrix rows ω t

omit [DecidableEq σ] in
theorem actualPickedCovRead (R:OriginalHistoryRoster Ω n)(m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(ω:Ω)(t:PIndex r→ℕ):
    (pickedRawMatrix rows ω t)ᵀ*originalCenteredCov (R.gauge ω) m*pickedRawMatrix rows ω t=
      (pickedSpectralMatrix R m S rows ω t)ᵀ*weightedPair (S.weight ω)*pickedSpectralMatrix R m S rows ω t:=by
  unfold pickedSpectralMatrix
  rw [S.hCov,Matrix.transpose_mul,Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

omit [DecidableEq σ] in
/-- Whole-mode sum is exactly the normalized original picked covariance
Pfaffian; no surrogate determinant normalization. -/
theorem actualPickedPhysicalPfSum (R:OriginalHistoryRoster Ω n)(m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(ω:Ω)(t:PIndex r→ℕ):
    Paper.pfaffian (Equiv.refl (PIndex r))
        ((pickedRawMatrix rows ω t)ᵀ*originalCenteredCov (R.gauge ω) m*pickedRawMatrix rows ω t)/
      Paper.pfaffian (Equiv.refl (PIndex r)) (Paper.pairing (Equiv.refl (PIndex r)))=
      (actualKeys (ι:=Fin r) (κ:=Fin k)).sum (modeCoeff (S.weight ω) (pickedSpectralMatrix R m S rows ω t)):=by
  rw [actualPickedCovRead R m S rows ω t,actual_modeSum]

def actualPickedHeightDensity (R:OriginalHistoryRoster Ω n)(β m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(ω:Ω)(t:PIndex r→ℕ):ℝ:=
  gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re*
  ((actualKeys (ι:=Fin r) (κ:=Fin k)).image (pairedHeightKey (S.tag ω))).sum
       (fun α=>‖((actualKeys (ι:=Fin r) (κ:=Fin k)).filter (fun A=>pairedHeightKey (S.tag ω) A=α)).sum
          (modeCoeff (S.weight ω) (pickedSpectralMatrix R m S rows ω t))‖)

/-- Same gauge and physical vacuum exactly once, after taking the signed
rows in actual physical slots and using the one original covariance. -/
theorem actualPickedHeightCap (R:OriginalHistoryRoster Ω n)(β m:ℝ)
    (S:ActualSpectralRead (k:=k) (σ:=σ) R m)
    (rows:Ω→PIndex r→ℕ→Slot n→ℂ)(ω:Ω)(t:PIndex r→ℕ)(e:PIndex r≃Fin (r*2))
    (hVac:0 ≤ gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re):
    actualPickedHeightDensity R β m S rows ω t ≤
      (gaugeDensity β (R.gauge ω)*(vacuum (R.gauge ω) m).re) *
      (Real.sqrt ((r*2).factorial:ℝ)*
       ∑ L:Finset (Fin (r*2)),
         Real.sqrt (∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin k)).attach,
           actualPhysicalLabelD (actualScalePhysicalRows (physicalSpectralRows (pickedSpectralMatrix R m S rows ω t) e) (fun j=>‖S.weight ω j‖)) A L)*
         Real.sqrt (∑ A∈(actualKeys (ι:=Fin r) (κ:=Fin k)).attach,
           actualPhysicalLabelD (actualScalePhysicalRows (physicalSpectralRows (pickedSpectralMatrix R m S rows ω t) e) (fun j=>‖S.weight ω j‖)) A (Finset.univ\L))) :=by
  unfold actualPickedHeightDensity
  exact mul_le_mul_of_nonneg_left
    (actualPhysicalGroupedHeightCap (S.tag ω) (S.weight ω) (pickedSpectralMatrix R m S rows ω t) e) hVac

end
end ActualU08RosterHeightCap432
#print axioms ActualU08RosterHeightCap432.actualPickedCovRead
#print axioms ActualU08RosterHeightCap432.actualPickedHeightCap
#print axioms ActualU08RosterHeightCap432.actualPickedPhysicalPfSum
