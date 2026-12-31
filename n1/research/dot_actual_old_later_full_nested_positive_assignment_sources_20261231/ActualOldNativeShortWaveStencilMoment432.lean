import ActualOldPrincipalTwoOpenCover432
import ActualPaperWaveShortSpin432
import Mathlib.Tactic

/-! Exact original Wave section 3 nearest-neighbor correction on
the lifted actual spin-color particle/hole block. The eight labels
are never reduced modulo the physical torus, even at tied lifts.
The projected first moment is restored by the full fitted sum;
this file proves the literal finite stencil moments only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix
open scoped BigOperators
noncomputable section

abbrev ActualOldWaveStencilKey432:=Fin 4×Bool

def actualOldWaveStencilLift432 (q:ActualOldWaveStencilKey432):LiftVector:=
  fun i=>if i=q.1 then (if q.2 then 1 else -1) else 0

/-- Literal +/- stored nearest-neighbor color coefficient in the
actual minus-to-plus physical block. True forward is -gamma/4. -/
def actualOldWaveStencilCoefficient432
    (q:ActualOldWaveStencilKey432)(a b:Fin 2×Fin 3):ℂ:=
  if a.2=b.2 then
    (if q.2 then -(1/4:ℂ) else 1/4) *
      Paper.gamma q.1 (Fin.castAdd 2 a.1) (Fin.natAdd 2 b.1)
  else 0

/-- The constant actual free symbol vanishes exactly. -/
theorem actualOldWaveStencilZeroMoment432 (a b:Fin 2×Fin 3):
    (∑q:ActualOldWaveStencilKey432,actualOldWaveStencilCoefficient432 q a b)=0:=by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h:a.2=b.2 <;>
    simp [actualOldWaveStencilCoefficient432,h] <;> ring

/-- Exact signed first differentiated moment, including i from
the positive Fourier phase. This is -T_mu in the actual spin
color convention of Wave (3), not a finite mesh derivative. -/
theorem actualOldWaveStencilFirstMoment432 (μ:Fin 4)(a b:Fin 2×Fin 3):
    (∑q:ActualOldWaveStencilKey432,
      Complex.I*(actualOldWaveStencilLift432 q μ:ℂ)*
        actualOldWaveStencilCoefficient432 q a b)=
      -(Paper.actualWaveTColor432 μ a b):=by
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single μ]
  · by_cases h:a.2=b.2 <;>
      simp [actualOldWaveStencilLift432,actualOldWaveStencilCoefficient432,
        Paper.actualWaveTColor432,Paper.actualWaveT432,h] <;> ring
  · intro i _ hi
    simp [actualOldWaveStencilLift432,Ne.symm hi]
  · simp

/-- The full spin-color lift puts the exact old physical stencil
in the plus-output/minus-input block, zero elsewhere. -/
def actualOldWaveFullStencilCoefficient432
    (q:ActualOldWaveStencilKey432)(a b:ActualOldSpinColor432):ℂ:=
  if a.2=b.2 ∧ a.1.val<2 ∧ 2≤b.1.val then
    (if q.2 then -(1/4:ℂ) else 1/4) * Paper.gamma q.1 a.1 b.1
  else 0

theorem actualOldWaveFullStencilBlock432
    (q:ActualOldWaveStencilKey432)(a b:Fin 2×Fin 3):
    actualOldWaveFullStencilCoefficient432 q
      (Fin.castAdd 2 a.1,a.2) (Fin.natAdd 2 b.1,b.2)=
      actualOldWaveStencilCoefficient432 q a b:=by
  have ha:(Fin.castAdd 2 a.1).val<2:=a.1.isLt
  have hb:2≤(Fin.natAdd 2 b.1).val:=by simp
  simp [actualOldWaveFullStencilCoefficient432,actualOldWaveStencilCoefficient432,ha,hb]

/-- Complete finite lift coefficient; the unprojected correction
is a signed sum of these eight true labels. At zero the band
derivative terms vanish, since the whole stencil has zero sum. -/
def actualOldWaveFullStencilKernel432
    (z:LiftVector):Matrix ActualOldSpinColor432 ActualOldSpinColor432 ℂ:=
  fun a b=>∑q:ActualOldWaveStencilKey432,
    if actualOldWaveStencilLift432 q=z then actualOldWaveFullStencilCoefficient432 q a b
    else 0

end
end Step17Source.Occupied.Marked
